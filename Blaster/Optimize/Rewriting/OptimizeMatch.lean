import Lean
import Blaster.Optimize.OptimizeStack
import Blaster.Optimize.Rewriting.NormalizeMatch
import Blaster.Optimize.Rewriting.OptimizeITE
import Blaster.Optimize.Telescope

open Lean Meta Elab
namespace Blaster.Optimize

private partial def isCstMatchPropAux (stack : List Expr) : TranslateEnvT Bool := do
  match stack with
  | [] => return true
  | p :: xs =>
    if (← isNormConstructor p) then isCstMatchPropAux xs
    else
     match dite'? p with
     | some (_op, _sort, _cond, e1, e2) =>
          isCstMatchPropAux ((← extractDependentITEExpr e1) :: (← extractDependentITEExpr e2) :: xs)
     | none =>
         let (f, args) := getAppFnWithArgs p
         let some mInfo ← isMatcher? f | return false
         -- NOTE: we also need to cater for function as return type,
         -- i.e., match expression returns a function.
         if args.size > mInfo.arity then return false
         isCstMatchPropAux (updateStackWithMatchRhs mInfo args xs mInfo.getFirstAltPos)

  where
    updateStackWithMatchRhs
      (mInfo : MatchInfo) (args : Array Expr)
      (stack : List Expr) (idx : Nat) : List Expr :=
      if idx >= mInfo.arity then stack
      else updateStackWithMatchRhs mInfo args (getLambdaBody args[idx]! :: stack) (idx + 1)


/--  Return `true` only when
      isNormConstructor p ∨g
      ( p := Blaster.dite' c (fun h : c => e₁) (fun h : ¬ c => e₂) ∧ isCstMatchProp e₁ ∧ isCstMatchProp e₂ ) ∨
      ( p := match e₁, ..., eₙ with
              | p₍₁₎₍₁₎, ..., p₍₁₎₍ₙ₎ => t₁
              ...
              | p₍ₘ₎₍₁₎, ..., p₍ₘ₎₍ₙ₎ => tₘ
        ∧ ∀ i ∈ [1..m], isCstMatchProp t₁ )
-/
@[always_inline, inline]
def isCstMatchProp (p : Expr) : TranslateEnvT Bool := isCstMatchPropAux [p]

/-- Given `f x₁ ... xₙ` return `true` when the following conditions are satisfied:
     -  ∃ i ∈ [1..n], isExplicit xᵢ ∧
     -  ∀ i ∈ [1..n], isExplicit xᵢ → isCstProp xᵢ ∨ isPropFunType f xₓ
     with
       - isCstProp e := isCstMatchProp e IF funpropagaton
         isCstProp e := isNormConstructor e  Otherwise
       - isPropFunType e := isProp e.Type ∨ isFunType' e.Type
    NOTE: constructors may contain free variables.
-/
@[always_inline, inline]
partial def allExplicitParamsAreCtor (f : Expr) (args: Array Expr) (funPropagation := false) : TranslateEnvT Bool := do
  let pInfo ← getFunEnvInfo f
  let rec loop
    (i : Nat) (stop : Nat) (pInfoSize : Nat)
    (atLeastOneExplicitCstr : Bool := false) : TranslateEnvT Bool := do
    if i < stop then
      let e := args[i]!
      let p := pInfo.paramsInfo[i]!
      if i < pInfoSize then
        if p.isExplicit
        then
          let cstProp ← if funPropagation then isCstMatchProp e else isNormConstructor e
          if (← pure cstProp <||> isPropFunType p e)
          then loop (i+1) stop pInfoSize (atLeastOneExplicitCstr || cstProp)
          else return false
        else loop (i+1) stop pInfoSize atLeastOneExplicitCstr
      else return atLeastOneExplicitCstr
    else return atLeastOneExplicitCstr
  loop 0 args.size pInfo.paramsInfo.size

  where
    @[always_inline, inline]
    isFunExpr (e : Expr) : TranslateEnvT Bool := do
      match e with
      | Expr.lam .. => return true
      | Expr.fvar fv => return isFunType' (← fv.getType)
      | Expr.const n _ =>
           let cInfo ← getConstEnvInfo n
           return isFunType' cInfo.type
      | Expr.app .. =>
          let (f', args') := getAppFnWithArgs e
          let fInfo ← getFunEnvInfo f'
          return isFunType' (inferAppType fInfo.type args')
      | Expr.proj .. => return isFunType' (← inferTypeEnv e)
      | _ => return false

    @[always_inline, inline]
    isPropFunType (p : ParamInfo) (e : Expr) : TranslateEnvT Bool := do
     if p.isProp then return true
     isFunExpr e

def getNamedPatternExpr (p : Expr) : Expr :=
 match p with
 | Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``namedPattern _) _t) _pn) pe) _ph => getNamedPatternExpr pe
 | Expr.app f a => mkApp (getNamedPatternExpr f) (getNamedPatternExpr a)
 | _ => p

inductive MatchResult where
  | NoMatch : MatchResult -- result when cannot unify
  | UnifyMatch : MatchResult -- result unifies such that all mvars in pattern match have been assigned
  | PotentialMatch : MatchResult -- result unifies but not all mvars in pattern match have been assigned
deriving Repr


/-- Performs unification on lhs and rhs
     - Return `UnifyMatch` when both `lhs` and `rhs` can unify up to metavariable
     - Return `PotentialMatch` when `lhs` unifies with `rhs` before lhs reduces to a ground term (i.e., a unary constructor or a metavariable), e.g.,
         - `lhs := some (.Int.ofNat y)` and `rhs := some x`
     - Return `NoMatch` when `lhs` cannot be unified with `rhs`.
-/
partial def isPatternMatch (lhs : Expr) (rhs : Expr) : TranslateEnvT MatchResult := do
 if exprEq lhs rhs then return .UnifyMatch
 else
  match lhs, rhs with
  | Expr.mvar v, _ =>
      -- assign mvar with rhs
      v.assign rhs
      return .UnifyMatch

  | Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``namedPattern _) _t) pn) pe) _ph, _ =>
       -- assigning named pattern mvars
       pn.mvarId!.assign (getNamedPatternExpr pe)
       isPatternMatch pe rhs

  | Expr.lit l1, Expr.lit l2 => if l1 == l2 then return .UnifyMatch else return .NoMatch

  | Expr.lit (Literal.natVal n1), _ =>
       match rhs with
       | Expr.app (Expr.app (Expr.const ``Nat.add _) (Expr.lit (Literal.natVal n2))) _pn  =>
           if n1 < n2 then return .NoMatch
           else return .PotentialMatch
       | _ => return .PotentialMatch -- rhs is an expression

  | _, Expr.lit (Literal.natVal n2) =>
       match lhs with
       | Expr.app (Expr.app (Expr.const ``Nat.add _) (Expr.lit (Literal.natVal n1))) pn =>
           if n2 < n1 then return .NoMatch
           else isPatternMatch pn (mkRawNatLit (Nat.sub n2 n1))
       | _ => throwEnvError "isPatternMatch: Nat constructor expected but got {reprStr lhs}"

  | Expr.app (Expr.app p@(Expr.const ``Nat.add _) (Expr.lit (Literal.natVal n1))) pn,
    Expr.app (Expr.app (Expr.const ``Nat.add _) (Expr.lit (Literal.natVal n2))) e =>
      if n1 ≤ n2 then
        isPatternMatch pn (mkApp2 p (mkRawNatLit (Nat.sub n2 n1)) e)
      else return .NoMatch

  | Expr.app (Expr.const ``Int.ofNat _) _, Expr.app (Expr.const ``Int.neg _) (Expr.app (Expr.const ``Int.ofNat _) _)
  | Expr.app (Expr.const ``Int.neg _) (Expr.app (Expr.const ``Int.ofNat _) _), Expr.app (Expr.const ``Int.ofNat _) _ =>
      return .NoMatch

  | Expr.app (Expr.const ``Int.negSucc _) n1, Expr.app (Expr.const ``Int.neg _) (Expr.app (Expr.const ``Int.ofNat _) n2)
  | Expr.app (Expr.const ``Int.neg _) (Expr.app (Expr.const ``Int.ofNat _) n1), Expr.app (Expr.const ``Int.negSucc _) n2 =>
      isPatternMatch n1 n2

  | _, Expr.lit (Literal.strVal _) =>
       match lhs.getAppFn with
       | Expr.const ``String.mk _ => isPatternMatch lhs rhs.toCtorIfLit
       | _ => throwEnvError "isPatternMatch: String constructor expected but got {reprStr lhs}"

  | Expr.lit (Literal.strVal _), _ =>
        match rhs.getAppFn with
        | Expr.const ``String.mk _ => isPatternMatch lhs.toCtorIfLit rhs
        | _ => return .PotentialMatch -- case when rhs is an expression

  | Expr.fvar fv1, Expr.fvar fv2 =>
        -- NOTE: fvar in pattern match may correspond to polymorphic types
        if fv1 == fv2 then return .UnifyMatch else return .NoMatch

  | Expr.const n1 _, Expr.const n2 _ =>
      if n1 == n2 then return .UnifyMatch
      else if (← isCtorName n1) && !(← isCtorName n2) then return .PotentialMatch -- case when rhs is an expression
      else return .NoMatch

  | Expr.const .., _ =>
      match rhs.getAppFn with
      | Expr.const n2 _ =>
         if !(← isCtorName n2)
         then return .PotentialMatch -- case when rhs is an expression
         else return .NoMatch
      | _ => return .PotentialMatch -- case when rhs is an expression

  | Expr.app f1 a1, Expr.app f2 a2 =>
       match ← isPatternMatch f1 f2 with
       | p@.NoMatch => return p
       | _ => isPatternMatch a1 a2

  | Expr.app .., _ =>
      match rhs with
      | Expr.const n2 _ =>
           if !(← isCtorName n2)
           then return .PotentialMatch -- case when rhs is an expression
           else return .NoMatch
      | Expr.fvar _
      | Expr.mvar _ => return .PotentialMatch
      | _ => return .NoMatch

  | _, _ => return .NoMatch


@[always_inline, inline]
def isUnifyMatchResult (x : MatchResult) : Bool :=
  match x with
  | .UnifyMatch => true
  | _ => false

@[always_inline, inline]
def isPotentialMatchResult (x : MatchResult) : Bool :=
  match x with
  | .PotentialMatch => true
  | _ => false

/-- Given `m := f x₁ ... xₙ` with `f` corresponding to a match function
    and `mInfo` the corresponding matcher info, perform the following:
     - When `¬ allMatchDiscrsAreCtor x₁ ... xₙ minfo`:
          - return none
     - When `m := b` is already in the weak head cache
         - return `b`
     - Otherwise:
      - When .reduced e ← reduceMatcher? m
          - update cache with `m := some e`
          - return `some e`
      - Otherwise
          - update cache with `m := none`
          - return `none`
    Assume that `m` is a match expression.
-/
def reduceMatch? (f : Expr) (args : Array Expr) (mInfo : MatchInfo) : TranslateEnvT (Option Expr) := do
 let eqPatternMap := (← get).optEnv.hypothesisContext.eqPatternMap
 let (args, resolved) := resolveArgsWithEqPatternMap args mInfo.getFirstDiscrPos mInfo.getFirstAltPos eqPatternMap false
 if !(← allMatchDiscrsAreCtor args mInfo.getFirstDiscrPos mInfo.getFirstAltPos) then return none
 let m := mkAppN f args
 let useCache := !m.hasMVar && !resolved
 if useCache then
   match (← get).optEnv.whnfCache.get? m with
   | some b => return b
   | none => tryReduceAndCache m args useCache
 else tryReduceAndCache m args useCache

   where

    @[always_inline, inline]
    joinMatchResult (x : MatchResult) (y : MatchResult) : MatchResult :=
      match x, y with
      | p@.NoMatch, _
      | _, p@.NoMatch => p
      | p@.PotentialMatch, _
      | _, p@.PotentialMatch => p
      | _, _ => x

    @[always_inline, inline]
    tryReduction? (args : Array Expr) : TranslateEnvT (Option Expr) := do
      let alts ← getMatchAlts args mInfo
      let mut isPrevPotentialMatch := false
      for i in [mInfo.getFirstAltPos: mInfo.arity] do
        let altIdx := i - mInfo.getFirstAltPos
        let altsMeta ← forallMetaTelescopeEnv alts[altIdx]!
        let lhs := altsMeta.instExpr.getAppArgs
        let mut match_hit := .UnifyMatch
        for j in mInfo.getDiscrRange do
           let idxLhs := j - mInfo.getFirstDiscrPos
           let pattern := lhs[idxLhs]!
           let unifyRes ← isPatternMatch pattern args[j]!
           match_hit := joinMatchResult match_hit unifyRes
        if isUnifyMatchResult match_hit && !isPrevPotentialMatch then
          let r ← instantiateMVars $ betaLambda args[i]! altsMeta.mvarArgs
          -- check if match applied to extra arguments
          let extra_args := args.extract mInfo.arity args.size
          if extra_args.isEmpty
          then return r
          else return mkAppN r extra_args
        -- update prevPotentialMatch
        isPrevPotentialMatch := isPrevPotentialMatch || isPotentialMatchResult match_hit
       return none

    @[always_inline, inline]
    tryReduceAndCache (m : Expr) (args : Array Expr) (useCache : Bool) : TranslateEnvT (Option Expr) := do
       let res ← tryReduction? args
       unless !useCache do
         updateWhnfCache m res
       return res

    allMatchDiscrsAreCtor (args : Array Expr) (idx : Nat) (stop : Nat) : TranslateEnvT Bool := do
     if idx ≥ stop then return true
     else if !(← isNormConstructor args[idx]!) then return false
     else allMatchDiscrsAreCtor args (idx + 1) stop

    resolveArgsWithEqPatternMap
      (args : Array Expr) (idx : Nat)
      (stop : Nat) (eqPatternMap : EqPatternMap) (resolved : Bool) : (Array Expr) × Bool :=
     if idx ≥ stop then (args, resolved)
     else
       match eqPatternMap.get? args[idx]! with
       | some r => resolveArgsWithEqPatternMap (args.set! idx r) (idx + 1) stop eqPatternMap resolved
       | none => resolveArgsWithEqPatternMap args (idx + 1) stop eqPatternMap resolved

/-- Apply the following constant propagation rules on match expressions, such that:
    Given match₁ e₁, ..., eₙ with
           | p₍₁₎₍₁₎, ..., p₍₁₎₍ₙ₎ => t₁
           ...
           | p₍ₘ₎₍₁₎, ..., p₍ₘ₎₍ₙ₎ => tₘ

    - When ∀ i ∈ [1..n], isCstMatchProp eᵢ ∧
             ∃ j ∈ [1..n],
               `eⱼ := Blaster.dite' c (fun h : c => d₁) (fun h : ¬ c => d₂)` ∧
                (i ≠ j → gᵢ = eᵢ) ∧ (i = j → gᵢ = d₁) ∧
                (i ≠ j → hᵢ = eᵢ) ∧ (i = j → hᵢ = d₂)
      Return
         `Blaster.dite' c (fun h : c => match₁ g₁, ..., gₙ with ...) (fun h : ¬ c => match₁ h₁, ..., hₙ with ...)`

    - When ∀ i ∈ [1..n], isCstMatchProp eᵢ ∧
             ∃ j ∈ [1..n],
               eⱼ := match₂ f₁, ..., fₚ with
                    | fp₍₁₎₍₁₎, ..., fp₍₁₎₍ₚ₎ => t₁
                    ...
                    | fp₍ₘ₎₍₁₎, ..., fp₍ₘ₎₍ₚ₎ => tₘ ∧

               ∀ k ∈ [1..m],
                (i ≠ j → g₍ₖ₎₍ᵢ₎ = eᵢ) ∧ (i = j → g₍ₖ₎₍ᵢ₎ = tₖ)
       Return
         `match₂ f₁, ..., fₚ with
          | fp₍₁₎₍₁₎, ..., fp₍₁₎₍ₚ₎ =>
             match₁ g₍₁₎₍₁₎, ..., g₍₁₎₍ₙ₎ with ...
          ...
          | fp₍ₘ₎₍₁₎, ..., fp₍ₘ₎₍ₚ₎ =>
             match₁ g₍ₘ₎₍₁₎, ..., g₍ₘ₎₍ₙ₎ with ...`

-/
def constMatchPropagation?
  (cm : Expr) (cargs : Array Expr) (mInfo : MatchInfo) : TranslateEnvT (Option Expr) := do
  if !(← allDiscrsAreCstMatch mInfo.getFirstDiscrPos mInfo.getFirstAltPos)
  then return none
  else loop mInfo.getFirstDiscrPos mInfo.getFirstAltPos

  where
    loop (idx : Nat) (stop : Nat) : TranslateEnvT (Option Expr) := do
      if idx ≥ stop then return none
      else if let some r ← isDiteArg idx then return r
      else if let some r ← isMatchArg idx then return r
      else loop (idx + 1) stop

    allDiscrsAreCstMatch (idx : Nat) (stop : Nat) : TranslateEnvT Bool := do
      if idx ≥ stop then return true
      else if !(← isCstMatchProp cargs[idx]!) then return false
      else allDiscrsAreCstMatch (idx + 1) stop


    pushMatchInLambda (f : Expr) (args : Array Expr) (idxDiscr : Nat) (e : Expr) : TranslateEnvT Expr := do
       -- NOTE: we can safely telescope as allDiscrsAreCstMatch guarantees match/ite are not functions
       lambdaTelescope e fun fvars body => do
         mkLambdaFVars' fvars (mkAppN f (args.set! idxDiscr body))

    pushMatchInDIteExpr (f : Expr) (args : Array Expr) (idxDiscr : Nat) (e : Expr) : TranslateEnvT Expr := do
      match e with
      | Expr.lam n t body bi =>
           if body.hasLooseBVars
           then pushMatchInLambda f args idxDiscr e
           else return Expr.lam n t (mkAppN f (args.set! idxDiscr body)) bi

      | _ => throwEnvError "pushMatchInDIteExpr: lambda term expected !!!"

    @[always_inline, inline]
    isDiteArg (idx : Nat) : TranslateEnvT (Option Expr) := do
      if let some (dite_op, _psort, pcond, e1, e2) := dite'? cargs[idx]! then
        -- NOTE: we also need to cater for function as return type,
        -- i.e., match expression returns a function. Hence, extra arguments are now applied to dite.
        let margs := cargs.take mInfo.arity
        let extra_args := cargs.extract mInfo.arity cargs.size
        -- NOTE: we also need to set the sort type for the pulled dite to meet
        -- the return type of the embedded match
        let retType := getLambdaBody margs[mInfo.getFirstDiscrPos - 1]!
        let e1' ← pushMatchInDIteExpr cm margs idx e1
        let e2' ← pushMatchInDIteExpr cm margs idx e2
        let diteExpr := mkApp4 dite_op retType pcond e1' e2'
        if extra_args.isEmpty
        then return diteExpr
        else return mkAppN diteExpr extra_args
      else return none

    @[always_inline, inline]
    isMatchArg (idx : Nat) : TranslateEnvT (Option Expr) := do
      if let some argInfo ← isMatcher? cargs[idx]!.getAppFn then
        -- NOTE: we also need to cater for function as return type,
        -- i.e., match expression returns a function. Hence, extra arguments are now applied to pulled match.
        let margs := cargs.take mInfo.arity
        let extra_args := cargs.extract mInfo.arity cargs.size
        let mut pargs := cargs[idx]!.getAppArgs
        for i in [argInfo.getFirstAltPos : argInfo.arity] do
          pargs ← pargs.modifyM i (pushMatchInLambda cm margs idx)
        -- NOTE: we also need to set the return type for pulled over match
        -- to meet the return type of the embedded match.
        let idxType := argInfo.getFirstDiscrPos - 1
        let retType := getLambdaBody margs[mInfo.getFirstDiscrPos - 1]!
        pargs ← pargs.modifyM idxType (updateMatchReturnType retType)
        let pMatchExpr := mkAppN argInfo.nameExpr pargs
        if extra_args.isEmpty
        then return pMatchExpr
        else return mkAppN pMatchExpr extra_args
      else return none


/-- Given a match expression perform the following:
    - try reduceMatch?
    - try constMatchpropagation?.
    - try normMatchExpr? only when flag matchToIte is set
-/
@[always_inline, inline]
def matchReduction? (f : Expr) (args : Array Expr) (mInfo : MatchInfo) (matchToIte := false) : TranslateEnvT (Option Expr) :=
  withLocalContext $ do
    -- try match reduction first
    if let some r ← reduceMatch? f args mInfo then return r
    -- try to apply match constant propagation rules
    if let some r ← constMatchPropagation? f args mInfo then return r
    if matchToIte then normMatchExpr? args mInfo else return none

@[always_inline, inline]
private def addNotEqPatternInContext
  (h : MatchNotEqPatternMap) (discr : Expr) (pattern : Expr) : MatchNotEqPatternMap :=
  match h.get? discr with
  | none => h.insert discr (Std.HashSet.emptyWithCapacity.insert pattern)
  | some pset => h.insert discr (pset.insert pattern)


def isFVarPattern (e : Expr) : Bool :=
 match e with
 | Expr.fvar .. => true
 | Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``namedPattern _) _t) _n) pe) _h => isFVarPattern pe
 | _ => false


partial def addNamedPatternToEqualityMap
  (p : Expr) (equalityMap : EqualityMap) (eqPatternMap : EqPatternMap) : TranslateEnvT (EqualityMap × EqPatternMap) := do
  match p with
  | Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``namedPattern _) t) pn) pe) _ph =>
       let pe' := getNamedPatternExpr pe
       if t.isApp then
         -- NOTE: we can't replace discriminator with a ctor of a parametric inductive data type
         -- otherwise, lean will generate an error
         addNamedPatternToEqualityMap pe equalityMap (eqPatternMap.insert pn pe')
       else addNamedPatternToEqualityMap pe (equalityMap.insert pn ⟨pe', true⟩) eqPatternMap
  | Expr.app f a =>
       let (equalityMap, eqPatternMap) ← addNamedPatternToEqualityMap f equalityMap eqPatternMap
       addNamedPatternToEqualityMap a equalityMap eqPatternMap
  | _ => return (equalityMap, eqPatternMap)

structure UpdateEqMapResult where
  equalityMap : EqualityMap
  eqPatternMap : EqPatternMap
  unify : Bool

@[always_inline, inline]
partial def updateEqMap
  (lhs : Expr) (rhs : Expr) (equalityMap : EqualityMap) (eqPatternMap : EqPatternMap) : TranslateEnvT UpdateEqMapResult := do
  let rec visit
    (lhs : Expr) (rhs : Expr) (equalityMap : EqualityMap) (eqPatternMap : EqPatternMap) :
    TranslateEnvT UpdateEqMapResult := do
    match lhs, rhs with
    | Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``namedPattern _) t) pn) pe) _ph, _ =>
       let pe' := getNamedPatternExpr pe
       if pe'.isApp || pe'.isLit || !t.isApp
       then visit pe rhs (equalityMap.insert pn ⟨pe', true⟩) eqPatternMap
       else
         -- NOTE: we can't replace discriminator with a nullary ctor of a parametric inductive data type
         -- otherwise, lean will generate an error when parameter type is still polymorphic
         visit pe rhs equalityMap (eqPatternMap.insert pn pe')

    | Expr.lit _, Expr.lit _ =>
         if exprEq lhs rhs
         then return ⟨equalityMap, eqPatternMap, true⟩
         else return ⟨equalityMap, eqPatternMap, false⟩

    | Expr.fvar _, Expr.fvar _ =>
        let decl ← getFVarLocalDecl lhs
        if decl.type.isType then -- polymorphic type case
          return ⟨equalityMap, eqPatternMap, true⟩
        else return ⟨equalityMap.insert lhs ⟨rhs, false⟩, eqPatternMap, true⟩

    | Expr.fvar _, _ =>
        match rhs with
        | Expr.lit _
        | Expr.app (Expr.app (Expr.const ``Nat.add _) (Expr.lit (Literal.natVal _))) _ =>
              return ⟨equalityMap.insert lhs ⟨rhs, false⟩, eqPatternMap, true⟩
        | _ =>
          match rhs.getAppFn with
          | Expr.const n _ =>
              let decl ← getFVarLocalDecl lhs
              if ← isCtorName n then
                 if rhs.getAppNumArgs == 0 && decl.type.isApp then
                   -- NOTE: we can't replace discriminator with a nullary ctor of a parametric inductive data type
                   -- otherwise, lean will generate an error when parameter type is still polymorphic
                   return ⟨equalityMap, (eqPatternMap.insert lhs rhs), true⟩
                 else return ⟨equalityMap.insert lhs ⟨rhs, false⟩, eqPatternMap, true⟩
              else return ⟨equalityMap, eqPatternMap, true⟩
          | _ => return ⟨equalityMap, eqPatternMap, true⟩

    | _, Expr.fvar _ =>
        let lhs' := getNamedPatternExpr lhs
        let (equalityMap, eqPatternMap) ← addNamedPatternToEqualityMap lhs equalityMap eqPatternMap
        match lhs'.getAppFn with
        | Expr.const n _ =>
           let decl ← getFVarLocalDecl rhs
           if ← isCtorName n then
              if lhs'.getAppNumArgs == 0 && decl.type.isApp then
                -- NOTE: we can't replace discriminator with a nullary ctor of a parametric inductive data type
                -- otherwise, lean will generate an error when parameter type is still polymorphic
                return ⟨equalityMap, eqPatternMap.insert rhs lhs', true⟩
              else return ⟨equalityMap.insert rhs ⟨lhs', true⟩, eqPatternMap, true⟩
           else return ⟨equalityMap, eqPatternMap, true⟩
        | _ => return ⟨equalityMap.insert rhs ⟨lhs', true⟩, eqPatternMap, true⟩

    | Expr.lit (Literal.natVal n1), _ =>
       match rhs with
       | Expr.app (Expr.app (Expr.const ``Nat.add _) (Expr.lit (Literal.natVal n2))) pn =>
           if n1 < n2 then return ⟨equalityMap, eqPatternMap, false⟩
           else return ⟨equalityMap.insert pn ⟨← mkNatLitExpr (Nat.sub n1 n2), false⟩, eqPatternMap, true⟩
       | _ => return ⟨equalityMap.insert rhs ⟨lhs, false⟩, eqPatternMap, true⟩ -- case when rhs is an expression

    | _, Expr.lit (Literal.natVal n2) =>
       match lhs with
       | Expr.app (Expr.app (Expr.const ``Nat.add _) (Expr.lit (Literal.natVal n1))) pn =>
           if n2 < n1 then
             let (equalityMap, eqPatternMap) ← addNamedPatternToEqualityMap pn equalityMap eqPatternMap
             return ⟨equalityMap, eqPatternMap, false⟩
           else visit pn (← mkNatLitExpr (Nat.sub n2 n1)) equalityMap eqPatternMap
       | _ => throwEnvError "updateEqMap: Nat constructor expected but got {reprStr lhs}"

    | Expr.app (Expr.app op@(Expr.const ``Nat.add _) (Expr.lit (Literal.natVal n1))) pn,
      Expr.app (Expr.app (Expr.const ``Nat.add _) (Expr.lit (Literal.natVal n2))) e =>
        if n1 ≤ n2 then
          visit pn (← mkExpr $ mkApp2 op (← mkNatLitExpr (Nat.sub n2 n1)) e) equalityMap eqPatternMap
        else
          let (equalityMap, eqPatternMap) ← addNamedPatternToEqualityMap pn equalityMap eqPatternMap
          return ⟨equalityMap, eqPatternMap, false⟩

    | Expr.app (Expr.const ``Int.ofNat _) _, Expr.app (Expr.const ``Int.neg _) (Expr.app (Expr.const ``Int.ofNat _) _)
    | Expr.app (Expr.const ``Int.neg _) (Expr.app (Expr.const ``Int.ofNat _) _), Expr.app (Expr.const ``Int.ofNat _) _ =>
        return ⟨equalityMap, eqPatternMap, false⟩

    | Expr.app (Expr.const ``Int.negSucc _) n1, Expr.app (Expr.const ``Int.neg _) (Expr.app (Expr.const ``Int.ofNat _) n2)
    | Expr.app (Expr.const ``Int.neg _) (Expr.app (Expr.const ``Int.ofNat _) n1), Expr.app (Expr.const ``Int.negSucc _) n2 =>
         visit n1 n2 equalityMap eqPatternMap

    | _, Expr.lit (Literal.strVal _) =>
       match lhs.getAppFn with
       | Expr.const ``String.mk _ => visit lhs rhs.toCtorIfLit equalityMap eqPatternMap
       | _ => throwEnvError "updateEqMap: String constructor expected but got {reprStr lhs}"

    | Expr.lit (Literal.strVal _), _ =>
        match rhs.getAppFn with
        | Expr.const ``String.mk _ => visit lhs.toCtorIfLit rhs equalityMap eqPatternMap
        | _ => return ⟨equalityMap.insert rhs ⟨lhs, false⟩, eqPatternMap, true⟩ -- case when rhs is an expression

    | Expr.const n1 _, Expr.const n2 _ =>
         if exprEq lhs rhs then return ⟨equalityMap, eqPatternMap, true⟩
         else if (← isCtorName n1) && !(← isCtorName n2) then
           return ⟨equalityMap.insert rhs ⟨lhs, false⟩, eqPatternMap, true⟩ -- case when rhs is an expression
         else return ⟨equalityMap, eqPatternMap, false⟩

    | Expr.const .., _ =>
          match rhs.getAppFn with
          | Expr.const n2 _ =>
             if !(← isCtorName n2)
             then return ⟨equalityMap.insert rhs ⟨lhs, false⟩, eqPatternMap, true⟩ -- case when rhs is an expression
             else return ⟨equalityMap, eqPatternMap, false⟩
          | _ => return ⟨equalityMap.insert rhs ⟨lhs, false⟩, eqPatternMap, true⟩ -- case when rhs is an expression

    | Expr.app f1 a1, Expr.app f2 a2 =>
        match (getNamedPatternExpr f1).getAppFn, f2.getAppFn with
        | c1@(Expr.const n1 _), c2@(Expr.const n2 _) =>
            if exprEq c1 c2 then
              let ⟨equalityMap, eqPatternMap, unify⟩ ← visit f1 f2 equalityMap eqPatternMap
              if unify then
                visit a1 a2 equalityMap eqPatternMap
              else
                let (equalityMap, eqPatternMap) ← addNamedPatternToEqualityMap lhs equalityMap eqPatternMap
                return ⟨equalityMap, eqPatternMap, false⟩
            else
              let (equalityMap, eqPatternMap) ← addNamedPatternToEqualityMap lhs equalityMap eqPatternMap
              if (← isCtorName n1) && !(← isCtorName n2)
              then return ⟨equalityMap.insert rhs ⟨lhs, false⟩, eqPatternMap, true⟩ -- case when rhs is an expression
              else return ⟨equalityMap, eqPatternMap, false⟩
        | Expr.const .., _ =>
             return ⟨equalityMap.insert rhs ⟨getNamedPatternExpr lhs, false⟩, eqPatternMap, true⟩ -- case when rhs is an expression
        |_, _ => throwEnvError "updateEqMap: constr constructor expected for pattern got {reprStr lhs}"

    | Expr.app .., _ =>
        let lhs' := getNamedPatternExpr lhs
        let (equalityMap, eqPatternMap) ← addNamedPatternToEqualityMap lhs equalityMap eqPatternMap
        match rhs with
        | Expr.const n2 _ =>
            if !(← isCtorName n2)
            then return ⟨equalityMap.insert rhs ⟨lhs', true⟩, eqPatternMap, true⟩ -- case when rhs is an expression
            else return ⟨equalityMap, eqPatternMap, false⟩
        | Expr.fvar _ => return ⟨equalityMap.insert rhs ⟨lhs', true⟩, eqPatternMap, true⟩
        | _ => return ⟨equalityMap, eqPatternMap, false⟩

    | _, _ =>
        let (equalityMap, eqPatternMap) ← addNamedPatternToEqualityMap lhs equalityMap eqPatternMap
        return ⟨equalityMap, eqPatternMap, false⟩
  visit lhs rhs equalityMap eqPatternMap


/-- Given match info `mInfo` and `args` the arguments of a match expression of the form:
      match₁ e₁, ..., eₙ with
      | p₍₁₎₍₁₎, ..., p₍₁₎₍ₙ₎ => t₁
        ...
      | p₍ₘ₎₍₁₎, ..., p₍ₘ₎₍ₙ₎ => tₘ

    Given `rhs` the current match alternative to be optimized, i.e., `p₍ᵢ₎₍₁₎, ..., p₍₁₎₍ₙ₎ => tᵢ` and
    `altIdx` its index in `args`, perform the following actions:
      - let h := (← get).optEnv.options.matchInContext
      - let h1 := h ∪ [ eⱼ := pmᵢ ∪ p₍ᵢ₎₍ⱼ₎ := EqPattern (retrieveAltsArgs #[p₍ᵢ₎₍ⱼ₎]) | j ∈ [1..n] ∧ (h[eⱼ]? = some pmᵢ ∨ pmᵢ = []) ]
      - let h2 := h1 ∪ [ eⱼ := pmⱼ ∪ p₍ₖ₎₍ⱼ₎ := NotEqPattern |
                         k ∈ [1..i-1] ∧ ∃! j ∈ [1..n], (h1[eⱼ]? = some pmᵢ ∨ pmᵢ = []) ∧ ¬ isFVarPattern p₍ₖ₎₍ⱼ₎ ]
      - let se₁ ... seₚ := [eⱼ | j ∈ [1..n] ∧ isFVar p₍ᵢ₎₍ⱼ₎ ]
      - let sp₁ ... spₚ := [p₍ᵢ₎₍ⱼ₎ | j ∈ [1..n] ∧ isFVar p₍ᵢ₎₍ⱼ₎ ]
      - withMatchContext h2 $ optimizer tᵢ[sp₁/seᵢ] ... [spₚ/seₚ]
-/
@[always_inline, inline]
def optimizeMatchAlt
  (args : Array Expr) (mInfo : MatchInfo) (altIdx : Nat) (rhs : Expr)
  (stack : List OptimizeStack) : TranslateEnvT (List OptimizeStack) := withLocalContext $ do
 let currIdx := altIdx - mInfo.getFirstAltPos
 let alts ← getMatchAlts args mInfo
 let mcontext ← addNotEqPatternToContext args mInfo alts (← getMatchContext) 0 currIdx
 let ⟨hypothesisMap, equalityMap, eqPatternMap⟩ := (← get).optEnv.hypothesisContext
 let nbEquality := equalityMap.size
 let nbEqPatternMap := eqPatternMap.size
 forallTelescope alts[currIdx]! fun xs b => do
   let lhs := b.getAppArgs
   let body := betaLambda rhs xs
   let mut equalityMap := equalityMap
   let mut eqPatternMap := eqPatternMap
   for j in mInfo.getDiscrRange do
     let idxLhs := j - mInfo.getFirstDiscrPos
     let pattern := lhs[idxLhs]!
     ⟨equalityMap, eqPatternMap, _⟩ ← updateEqMap lhs[idxLhs]! args[j]! equalityMap eqPatternMap
   let hopt := if equalityMap.size != nbEquality || eqPatternMap.size != nbEqPatternMap
               then some ⟨hypothesisMap, equalityMap, eqPatternMap⟩ else none
   let matchCtx ← mkMatchStackContext mcontext hopt
   let lctx ← mkLocalDeclStackContext (← mkLocalContext)
   return .InitOptimizeExpr body :: .MatchAltWaitForExpr xs lctx matchCtx :: stack

  where

   onlyOnePattern (lhs : Array Expr) (idx : Nat) (onlyOne : Bool) : TranslateEnvT Bool := do
     if h : idx ≥ lhs.size then return onlyOne
     else if !isFVarPattern lhs[idx] then
          if !onlyOne then onlyOnePattern lhs (idx + 1) true
          else return false
     else onlyOnePattern lhs (idx + 1) onlyOne

   updateNotEqContext
     (h : MatchNotEqPatternMap) (idx : Nat) (start : Nat) (stop : Nat)
     (args : Array Expr) (lhs : Array Expr) (xs : Array Expr) : TranslateEnvT MatchNotEqPatternMap := do
     if idx ≥ stop then return h
     else
       let pattern := lhs[idx - start]!
       if !isFVarPattern pattern then
          -- add NotEqPattern in match context only when it's a constructor
         let patternExpr ← mkForallFVars xs (usedOnly := true) pattern
         updateNotEqContext (addNotEqPatternInContext h args[idx]! patternExpr) (idx + 1) start stop args lhs xs
       else updateNotEqContext h (idx + 1) start stop args lhs xs

   addNotEqPatternToContext
     (args : Array Expr) (mInfo : MatchInfo) (alts : Array Expr) (h : MatchNotEqPatternMap) (idx : Nat)
     (stopIdx : Nat) : TranslateEnvT MatchNotEqPatternMap := do
     if idx ≥ stopIdx then return h
     else
       let h ←
         forallTelescope alts[idx]! fun xs b => do
           let lhs := b.getAppArgs
           if ← onlyOnePattern lhs 0 false then
             -- add NotEqPattern when there is only one pattern that is a constructor
             updateNotEqContext h mInfo.getFirstDiscrPos mInfo.getFirstDiscrPos mInfo.getFirstAltPos args lhs xs
           else return h
       addNotEqPatternToContext args mInfo alts h (idx + 1) stopIdx

abbrev MatchElimResult := Sum Expr BetaLambdaResult

/--  Apply the following reduction rules, such that:
     Given match₁ e₁, ..., eₙ with
           | p₍₁₎₍₁₎, ..., p₍₁₎₍ₙ₎ => t₁
           ...
           | p₍ₘ₎₍₁₎, ..., p₍ₘ₎₍ₙ₎ => tₘ

     - When ∀ i ∈ [1..m], ¬ tᵢ.hasLooseBVars ∧ tᵢ = t₁
         - return `some t₁`

     - When ∀ j ∈ [1..n], isFVar p₍ₘ₎₍ⱼ₎ ∧
            ∀ k ∈ [1..m-1],
              ∃ h ∈ [1..n],
                  ( eₕ := pm ∈ matchInContext ∧ p₍ₖ₎₍ₕ₎ ∈ pm )
           - return `some tₘ`

     - Otherwise:
         - return none
-/
def elimMatch?
  (mInfo : MatchInfo) (args : Array Expr) : TranslateEnvT (Option MatchElimResult) := do
  if let some re ← commonRhs? mInfo args then return re
  lastPatternReduction? mInfo args

where

  @[always_inline, inline]
  commonRhs? (mInfo : MatchInfo) (args : Array Expr) : TranslateEnvT (Option MatchElimResult) := do
    let firstRhs := getLambdaBody args[mInfo.getFirstAltPos]!
    -- Rhs can't be a function with loose BVars.
    if firstRhs.hasLooseBVars then return none
    for i in [mInfo.getFirstAltPos + 1 : mInfo.arity] do
      -- NOTE: No need to check for looseBVars as we are expecting equality
      if !(exprEq (getLambdaBody args[i]!) firstRhs) then return none
    return some $ Sum.inl firstRhs

  @[always_inline, inline]
  allFVarsPatterns (alt : Expr) : TranslateEnvT Bool := do
    -- NOTE: we avoid performing forallTelescope at this stage
    let lhs := alt.getForallBody.getAppArgs
    for h : i in [:lhs.size] do
      if !lhs[i].isBVar then
        return false
     return true

  @[always_inline, inline]
  existsNotEqPattern
    (mInfo : MatchInfo) (args : Array Expr)
    (alt : Expr) (h : MatchNotEqPatternMap) : TranslateEnvT Bool := do
    forallTelescope alt fun xs b => do
      let lhs := b.getAppArgs
      for j in mInfo.getDiscrRange do
        let idxLhs := j - mInfo.getFirstDiscrPos
        let pattern := lhs[idxLhs]!
        if !isFVarPattern pattern then
          let patternExpr ← mkForallFVars xs (usedOnly := true) pattern
          if let some pm := h.get? args[j]! then
            if pm.contains patternExpr then return true
      return false

  @[always_inline, inline]
  lastPatternReduction? (mInfo : MatchInfo) (args : Array Expr) : TranslateEnvT (Option MatchElimResult) := do
     let h := (← get).optEnv.matchInContext
     let alts ← getMatchAlts args mInfo
     -- all last patterns are FVars
     if (← allFVarsPatterns alts[alts.size - 1]!) then
       for i in [:alts.size - 1] do
         if !(← existsNotEqPattern mInfo args alts[i]! h) then
           return none
       let discrs := args.extract mInfo.getFirstDiscrPos mInfo.getFirstAltPos
       setRestart
       return some $ Sum.inr (← betaLambdaEnv args[mInfo.arity - 1]! discrs)
     else return none


/-- Given a `match` application expression of the form
     `f.match_n #[p₁, ..., pₙ, rt, d₁, ..., dₖ, pa₍₁₎₍₁₎ → .. → pa₍₁₎₍ₖ₎ → rhs₁, ..., pa₍ₘ₎₍₁₎ → .. → pa₍ₘ₎₍ₖ₎ → rhsₘ]`,
    perform the following actions:
     - params ← getImplicitParameters f #[p₁, ..., pₙ]
     - let genFVars ← retrieveGenericFVars params
     - appType ← genericMatchType (λ (α₁ : Type₁) → λ (αₘ : Typeₘ) → mInfo.instApp p₁, ..., pₙ, rt),
             with `α₁ : Type₁, ..., αₘ : Typeₘ = genFVars`
     - return `g.match.n α₁ ..., αₘ, rt, d₁ ... dₖ pa₍₁₎₍₁₎ → .. → pa₍₁₎₍ₖ₎ → rhs₁ ... pa₍ₘ₎₍₁₎ → .. → pa₍ₘ₎₍ₖ₎ → rhsₘ`
       only when `appType := λ (α₁ : Type₁) → λ (αₘ : Typeₘ) → g.match.n q₁ ... qₕ` exists in match cache.
     - Otherwise, perform the following:
        - Add `appType := λ (α₁ : Type₁) → λ (αₘ : Typeₘ) → f.match.n p₁ ... pₙ` in match cache
        - return `f.match.n p₁, ..., pₙ, rt, d₁ ... dₖ pa₍₁₎₍₁₎ → .. → pa₍₁₎₍ₖ₎ → rhs₁ ... pa₍ₘ₎₍₁₎ → .. → pa₍ₘ₎₍ₖ₎ → rhsₘ`
    Where:
     - p₁, ..., pₙ: correspond to the arguments instantiating polymorphic params.
     - rt : correspond to the match expression's return type
     - d₁, ..., dₖ: correspond to the match expresson discriminators
     - pa₍₁₎₍₁₎ → .. → pa₍₁₎₍ₖ₎ → rhs₁, ..., pa₍ₘ₎₍₁₎ → .. → pa₍ₘ₎₍ₖ₎ → rhsₘ: correspond to the rhs for each pattern matching.
-/
def structEqMatch
  (f : Expr) (args : Array Expr) (mInfo : MatchInfo) : TranslateEnvT (Expr × Array Expr) := do
  if mInfo.isCasesOn then
     return (f, args)
  else
    let i_args := args.take mInfo.getFirstDiscrPos
    let params ← getImplicitParameters f i_args
    let genFVars ← retrieveGenericFVars params
    let auxAppType ← genericMatchType genFVars (betaLambda mInfo.instApp i_args)
    -- trace[Optimize.structEqMatch] "application type for {reprStr f} got {reprStr auxAppType}"
    match (← get).optEnv.matchCache.get? auxAppType with
    | some gmatch =>
        let altArgs := args.extract (mInfo.getFirstDiscrPos - 1) args.size
        let (f', extraArgs)  := getAppFnWithArgs (betaLambda gmatch genFVars)
        -- trace[Optimize.structEqMatch] "equivalence detected {reprStr f} ==> {reprStr f'}"
        return (f', extraArgs ++ altArgs)
    | none =>
        -- trace[Optimize.structEqMatch] "no equivalence for {reprStr f}"
        let auxApp ← mkLambdaFVars genFVars (mkAppN f (args.take (mInfo.getFirstDiscrPos - 1)))
        -- trace[Optimize.structEqMatch] "generic application for {reprStr f} got {reprStr auxApp}"
        updateMatchCache auxAppType auxApp
        return (f, args)

  where
    genericMatchType (genFVars : Array Expr) (e : Expr) : TranslateEnvT Expr := do
      lambdaTelescope e fun fvars _ => do
        mkForallFVars' (genFVars ++ fvars) (← mkPropType)

/-- Apply simplification and normalization rules on match expressions.
    Assumes that `f x₁ ... xₙ` is a match application
-/
@[always_inline, inline]
def optimizeMatch
  (f : Expr) (args : Array Expr) (mInfo : MatchInfo) (xs : List OptimizeStack) :
  TranslateEnvT OptimizeContinuity := withLocalContext $ do
 -- check for match elimination rules first
 if let some r ← elimMatch? mInfo args then
   match r with
   | Sum.inl e => return (← stackContinuity xs e)
   | Sum.inr betaRes =>
        return Sum.inl (.InitOptimizeExpr betaRes.betaReduced betaRes.prevMVarIdDecls :: xs)
 -- check for match equivalence afterwards
 let (f', args') ← structEqMatch f args mInfo
 return (← stackContinuity xs (← mkAppExpr f' args'))


initialize
  registerTraceClass `Optimize.structEqMatch
  registerTraceClass `Optimize.normMatch

end Blaster.Optimize
