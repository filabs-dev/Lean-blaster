import Lean
import Blaster.Optimize.Env.Types
import Blaster.Optimize.Opaque

open Lean Meta

namespace Blaster.Optimize

/-- Same as the default `getConstInfo` but cache result. -/
@[inline] def getConstEnvInfo (n : Name) : TranslateEnvT ConstantInfo := do
  match (← get).optEnv.memCache.getConstInfoCache.get? n with
  | some info => return info
  | none =>
      let info ← getConstInfo n
      updateConstInfoCache n info
      return info

/-- Return `true` if c corresponds to a constructor. -/
@[always_inline, inline]
def isCtorName (c : Name) : TranslateEnvT Bool :=
  return (← getConstEnvInfo c).isCtor

/-- Return `true` if e corresponds to a constructor expression. -/
@[always_inline, inline]
def isCtorExpr (e : Expr) : TranslateEnvT Bool := do
 match e with
 | Expr.const n _ => return (← getConstEnvInfo n).isCtor
 | _ => return false

/-- set optimize option `inPatternMatchin` to `h`. -/
def setInPatternMatching (h : Std.HashSet FVarId) : TranslateEnvT Unit := do
  modify (fun env => {env with smtEnv.options.inPatternMatching := h })

/-- Perform the following actions:
     - let s := (← get).smtEnv.options.inPatternMatching
     - set `inPatternMatching` to `s ∪ h`
     - execute `f`
     - set `inPatternMatching` to s
-/
@[always_inline, inline]
def withTranslatePattern (h : Std.HashSet FVarId) (f: TranslateEnvT α) : TranslateEnvT α := do
  let s := (← get).smtEnv.options.inPatternMatching
  setInPatternMatching (s.union h)
  let t ← f
  setInPatternMatching s
  return t


/-- Return `b` if `a := b` is already in the synthesize cache
    Otherwise, the following actions are performed:
      - execute `b ← f ()`
      - update cache with `a := b`
      - return `b`
-/
@[always_inline, inline]
def withSynthInstanceCache (a : Expr) (f: Unit → TranslateEnvT (Option Expr)) : TranslateEnvT (Option Expr) := do
  match (← get).optEnv.synthInstanceCache.get? a with
  | some b => return b
  | none =>
      let b ← f ()
      updateSynthCache a b
      return b

/-- Return `true` only when both hypothesisMap and matchInContext are empty and isRefHyp flag is not set -/
@[always_inline, inline]
def isGlobalContext (env : TranslateEnv) : Bool :=
  env.optEnv.hypothesisContext.hypothesisMap.size == 0 &&
  env.optEnv.matchInContext.size == 0 &&
  env.optEnv.hypothesisContext.equalityMap.size == 0

/-- Perform the following:
      - When isGlobal
         - Add entry `a := b` to `globalRewriteCache`
      - Otherwise
         - Add entry `a := b` to `localRewriteCache`
-/
@[always_inline, inline]
def updateOptimizeEnvCache (a : Expr) (b : Expr) (isGlobal : Bool) : TranslateEnvT Unit := do
  -- trace[Optimize.cacheExpr] "cacheExpr {← ppExpr a} ===> {← ppExpr b}"
  if isGlobal
  then updateGlobalRewriteCache a b
  else updateLocalRewriteCache a b

/-- Perform the following:
      - When isGlobal
         - When `a := b ∈ globalRewriteCache`
            - return `some b`
         - Otherwise `none`
      - Otherwise
         - When `a := b ∈ localRewriteCache`
            - return `some b`
         - Otherwise `none`
-/
@[always_inline, inline]
def isInOptimizeCache? (a : Expr) (isGlobal : Bool) (env : TranslateEnv) : Option Expr := do
 if isGlobal
 then findGlobalCache a env
 else findLocalCache a env


/-- Return `true` if `f` is already in the recursive function cache. -/
@[always_inline, inline] def isVisitedRecFun (f : Expr) : TranslateEnvT Bool :=
 return (← get).optEnv.recFunCache.contains f


/-- Return `true` if `f` corresponds to a theorem name. -/
@[always_inline, inline]
def isTheorem (f : Name) : TranslateEnvT Bool := do
  match (← getConstEnvInfo f) with
  | ConstantInfo.thmInfo _ => pure true
  | _ => pure false


/-- Return `d` if there is already a synthesize instance for `cstr` in the synthesize cache.
    Otherwise, the following actions are performed:
     - When `LOption.some d ← trySynthInstance cstr`
         - add `cstr := some d` to synthesize cache
         - return `some d`
    - When `trySynthInstance` does not return `LOption.some`:
         - add `cstr := none` to synthesize cache
         - return `none`
-/
def trySynthConstraintInstance? (cstr : Expr) : TranslateEnvT (Option Expr) := do
  withSynthInstanceCache cstr $ fun _ =>
    try
      match (← withConfig (λ c => {c with iota := false, proj := .no}) $ trySynthInstance cstr) with
      | LOption.some d => return (some d)
      | _ => return none
    catch _ =>
      -- catch typeCheck error due to unfolding
      return none

/-- Try to find an instance for `[Decidable e]`. -/
def trySynthDecidableInstance? (e : Expr) (cacheDecidableCst := true) : TranslateEnvT (Option Expr) := do
  let dCstr ← mkDecidableConstraint e cacheDecidableCst
  trySynthConstraintInstance? dCstr

/-- Same as `trySynthDecidableInstance` but throws an error when a decidable instance cannot be found. -/
def synthDecidableInstance! (e : Expr) : TranslateEnvT Expr := do
  let some d ← trySynthDecidableInstance? e
    | throwEnvError "synthesize instance for [Decidable {reprStr e}] cannot be found"
  return d

/-- Same as `trySynthDecidableInstance` but cache and return the queried decidable
    constraint when no decidable instance cannot be found.
    In fact, after definitions have been unfolded, it can sometimes be the case
    that Lean can't infer the proper Decidable instance. In this case, we return the queried decidable
    instance.
-/
def synthDecidableWithNotFound! (e : Expr) : TranslateEnvT Expr := do
  match (← trySynthDecidableInstance? e) with
  | none =>
      let cstr ← mkDecidableConstraint e
      updateSynthCache cstr cstr
      return cstr
  | some d => return d

/-- Return `true` only when an instance for `[Inhabited n]` can be found.
    Assume that `n` is a name expression for an inductive datatype.
-/
@[always_inline, inline]
def hasInhabitedInstance (n : Expr) : TranslateEnvT Bool := do
  let inhCstr ← mkExpr (mkApp (← mkInhabitedConst) n)
  return (← trySynthConstraintInstance? inhCstr).isSome


/-- Return `true` only when an instance for `[LawfulBEq t beqInst]` can be found. -/
@[always_inline, inline]
def hasLawfulBEqInstance (t : Expr) (beqInst : Expr) : TranslateEnvT Bool := do
  let lawfulCstr ← mkExpr (mkApp2 (← mkLawfulBEqConst) t beqInst)
  return (← trySynthConstraintInstance? lawfulCstr).isSome


/-- Given an expression `c` and a boolean value `b`, perform the following:
     let d ← synthDecidableWithNotFound! c
      - When b is `true`:
         - return `of_decide_eq_true c d (Eq.refl true)`
      - Otherwise:
         - return `of_decide_eq_false c d (Eq.refl true)`
-/
def mkOfDecideEqProof (c : Expr) (b : Bool) : TranslateEnvT Expr := do
 let eqReflInst ← mkExpr (mkApp2 (← mkEqRefl) (← mkBoolType) (← mkBoolLit b))
 let d ← synthDecidableWithNotFound! c
 if b
 then mkExpr (mkApp3 (← mkOfDecideEqTrue) c d eqReflInst)
 else mkExpr (mkApp3 (← mkOfDecideEqFalse) c d eqReflInst)

/-- Given `f x₁ ... xₙ`, return `true` only when one of the following conditions is satisfied:
     - `f := BEq.beq` with sort parameter that has a `LawfulBEq` instance
     - `f := LT.lt` with sort parameter in `relationalCompatibleTypes`
     - `f : LE.le` with sort parameter in `relationalCompatibleTypes`

In fact, we can't assume that `BEq.beq`, `LT.lt` and `LE.le` will properly be defined
for any user-defined types or parametric inductive types (e.g., List, Option, etc).
-/
def isOpaqueRelational (f : Name) (args : Array Expr) : TranslateEnvT Bool := do
  match f with
  | `BEq.beq =>
      if args.size < 2 then throwEnvError "isOpaqueRelational: implicit arguments expected"
      hasLawfulBEqInstance args[0]! args[1]!
  | `LT.lt
  | `LE.le =>
      if args.size < 2 then throwEnvError "isOpaqueRelational: implicit arguments expected"
      return (isCompatibleRelationalType args[0]!)
  | _ => return false


/-- Return `true` if function name `f` is tagged as an opaque definition. -/
def isOpaqueFun (f : Name) (args: Array Expr) : TranslateEnvT Bool :=
  return (opaqueFuns.contains f || (← isOpaqueRelational f args))

/-- Same as `isOpaqueFun` expect that `f` is an expression. -/
def isOpaqueFunExpr (f : Expr) (args: Array Expr) : TranslateEnvT Bool :=
  match f with
  | Expr.const n _ => isOpaqueFun n args
  | _ => return false


/-- Return `true` only when `f` is a class instance. -/
@[always_inline, inline]
def isInstanceClass (f : Name) : TranslateEnvT Bool := do
  match (← get).optEnv.memCache.isInstanceCache.get? f with
  | some b => return b
  | none =>
      let b ← isInstance f
      updateInstanceCache f b
      return b

/-- Return `true` when `f` is neither a theorem nor a class instance and
    is tagged as a well-founded recursive definition.
-/
@[always_inline, inline]
def isRecursiveFun (f : Name) : TranslateEnvT Bool := do
  match (← getConstEnvInfo f) with
  | .defnInfo _ =>
      if ← isInstanceClass f then return false
      else
        match (← get).optEnv.memCache.isRecFunCache.get? f with
        | some b => return b
        | none =>
            let b ← isRecursiveDefinition f
            updateIsRecFunCache f b
            return b
  | _ => return false

/-- Helper function for isClassConstraint -/
private partial def isClassConstraintAux (n : Name) : TranslateEnvT Bool := do
 if isClass (← getEnv) n then return true
 else
   match (← getConstEnvInfo n) with
   | ConstantInfo.defnInfo defnInfo =>
       match (getForallLambdaBody defnInfo.value).getAppFn' with
       | Expr.const c _ => isClassConstraintAux c
       | _ => return false
   | _ => return false

/-- Return `true` if `n` corresponds to a class or is transitively an abbrevation
    to a class definition (e.g., DecidableEq, DecidableLT, DecidableRel, etc).
-/
@[always_inline, inline]
def isClassConstraint (n : Name) : TranslateEnvT Bool := do
  match (← get).optEnv.memCache.isClassCache.get? n with
  | some b => return b
  | none =>
      let b ← isClassConstraintAux n
      updateIsClassCache n b
      return b

/-- Helper function for getMatcherRecInfo? -/
private def getMatcherRecInfoAux? (n : Name) (l : List Level) : TranslateEnvT (Option MatcherRecInfo) := do
 if let some r ← getMatcherInfo? n then return ({mInfo := r, isCasesOn := false} : MatcherRecInfo)
 else if !(isCasesOnRecursor (← getEnv) n) then return none
 else
   let indName := n.getPrefix
   if let ConstantInfo.inductInfo info ← getConstEnvInfo indName then
     let mInfo := { numParams := info.numParams,
                    numDiscrs := info.numIndices + 1,
                    altNumParams := ← updateAltNumParams info.ctors #[]
                    uElimPos? := if info.levelParams.length == l.length then none else some 0
                    discrInfos := Array.replicate (info.numIndices + 1) {}
                  }
     return some { mInfo, isCasesOn := true}
   else return none

 where
   updateAltNumParams (ctors : List Name) (altNumParams : Array Nat) : TranslateEnvT (Array Nat) := do
     match ctors with
     | [] => return altNumParams
     | ctor :: xs =>
         match (← getConstEnvInfo ctor) with
         | ConstantInfo.ctorInfo ctorInfo =>
             updateAltNumParams xs (altNumParams.push ctorInfo.numFields)
         | _ => throwEnvError "updateAltNumParams: ctor info expected for {reprStr ctor} !!!"

/-- Same as the default `getMatcherInfo` in the Lean library but also handles casesOn recursor application. -/
@[always_inline, inline]
def getMatcherRecInfo? (n : Name) (l : List Level) : TranslateEnvT (Option MatcherRecInfo) := do
 match (← get).optEnv.memCache.getMatcherCache.get? n with
 | some m => return m
 | none =>
     let m ← getMatcherRecInfoAux? n l
     updateMatcherCache n m
     return m

/-- Return `some mInfo` when `f := Expr.const n l` ∧ n := mInfo ∈ isMatcherCache.
    Otherwise `none`.
-/
@[always_inline, inline]
def isMatcher? (f : Expr) : TranslateEnvT (Option MatchInfo) := do
 match f with
 | Expr.const n _ => return (← get).optEnv.memCache.isMatcherCache.get? n
 | _ => return none

/-- Return `true` if `n` is a function tagged with the `partial` keyword. -/
private def isPartialDefAux (n : Name) : TranslateEnvT Bool := do
  match ← getConstEnvInfo n with
  | .opaqueInfo _ => return ((← getEnv).find? (Compiler.mkUnsafeRecName n)).isSome
  | _ => return false

/-- Determine if `n` corresponds to a partial definition and cache result. -/
@[always_inline, inline]
def isPartialDef (n : Name) : TranslateEnvT Bool := do
  match (← get).optEnv.memCache.isPartialCache.get? n with
  | some b => return b
  | none =>
      let b ← isPartialDefAux n
      updateIsPartialCache n b
      return b

/-- Same as the default inferType in the Lean codebase but caches the result. -/
@[always_inline, inline]
def inferTypeEnv (e : Expr) : TranslateEnvT Expr := do
  let useCache := !e.hasMVar
  if useCache then
    match (← get).optEnv.memCache.inferTypeCache.get? e with
    | some t => return t
    | none => inferTypeAndCache e useCache
  else inferTypeAndCache e useCache

  where
    @[always_inline, inline]
    inferTypeAndCache (e : Expr) (useCache : Bool) : TranslateEnvT Expr := do
       let t ← inferType e
       let t' ← if t.hasMVar then instantiateMVars t else pure t
       unless !useCache do
         updateInferTypeCache e t'
       return t'

/-- Return `true` if `e` corresponds to a class constraint expression
    (see function `isClassConstraint`).
-/
@[always_inline, inline]
def isClassConstraintExpr (e : Expr) : TranslateEnvT Bool := do
 match e.getAppFn' with
 | Expr.const n _ => isClassConstraint n
 | _ => return false


/-- Return `true` if `f` corresponds to an inductive type. -/
@[always_inline, inline]
def isInductiveType (f : Name) : TranslateEnvT Bool := return (← getConstEnvInfo f).isInductive

/-- Return `true` if `f` corresponds to an axiom/opaque definition. -/
@[always_inline, inline]
def isAxiomOrOpaque (f : Name) : TranslateEnvT Bool := do
  match (← getConstEnvInfo f) with
  | ConstantInfo.axiomInfo _
  | ConstantInfo.opaqueInfo _ => return true
  | _ => return false

/-- Return `true` if `e` corresponds to an inductive type or is an abbreviation to an inductive type. -/
@[always_inline, inline]
def isInductiveTypeExpr (e : Expr) : TranslateEnvT Bool := do
 match e.getAppFn with -- keeping mdata here is necessary
 | Expr.const n _ => isInductiveType n
 | _ => return false


structure MVarIdDecl where
  mvar : Expr
  value : Expr
deriving Inhabited

abbrev MVarIdDecls := Array MVarIdDecl

structure BetaLambdaResult where
  /-- beta reduced lambda expression with MVarId as applied arguments. -/
  betaReduced : Expr

  /-- previous meta variable assignment when beta lambda result is in cache. -/
  prevMVarIdDecls : Option MVarIdDecls


instance : HAppend (Option MVarIdDecls) (Option MVarIdDecls) (Option MVarIdDecls) where
  hAppend
   | none, none => none
   | none, x => x
   | x, none => x
   | some a, some b => some (a ++ b)


@[always_inline, inline]
def getMVarValue (mvar : Expr) : TranslateEnvT Expr := do
  match (← get).optEnv.mAssignments.get? mvar with
  | some v => return v
  | none =>
      match ← getExprMVarAssignment? mvar.mvarId! with
      | some v => return v
      | none => throwEnvError "getMVarValue: assignment expected for meta variable {reprStr mvar} !!!"


@[always_inline, inline]
unsafe def getMVarDeclsImp (mvars : Array Expr) : TranslateEnvT MVarIdDecls := do
  let rec loop (idx : USize) (stop : USize) (res : MVarIdDecls) : TranslateEnvT MVarIdDecls := do
      if idx ≥ stop then return res
      else
         let m := mvars.uget idx lcProof
         loop (idx + 1) stop (res.uset idx ⟨m, ← getMVarValue m⟩ lcProof)
  loop 0 mvars.usize (Array.replicate mvars.size default)

@[implemented_by getMVarDeclsImp]
def getMVarDecls (mvars : Array Expr) : TranslateEnvT MVarIdDecls :=
  mvars.mapM (λ m => do return ⟨m, ← getMVarValue m⟩)

/-- If `e` is a lambda expression, than "beta-reduce" it using assigned meta-variables w.r.t. `args` such that:
    - let types ← getLambdaBinderInstantiatedTypes e args
    - When `(e, types.size) := beta ∈ betaLambdaCache`:
         - Save previous declaration of all meta-variables in beta.mvarArgs, i.e.,
            - let decls ← beta.mvarArgs.mapM (λ m => return ⟨m.mvarId!, ← m.mvarId!.getDecl, ← getAssignment m.mvarId!⟩)
         - ∀ i ∈ [0..beta.mvarArgs.size - 1],
             - set type of meta-variable beta.mvarArgs[i] to types[i]
             - assign meta-variable beta.mvarArgs[i] to args[i]
         - return { betaReduced := beta.betaReduced, prevMVarIdDecls := some decls }
    - Otherwise:
        - Create new meta-variables for applied args, i.e.,:
            - let mvars ← types.mapM (λ t => mkFreshExprMVar (some t))
         - ∀ i ∈ [0..mvars.size - 1],
             - set type of meta-variable mvars[i] to types[i]
             - assign meta-variable mvars[i] to args[i]
         - beta reduced e with mvars, i.e.,
             - let betaExpr := betaLambda e mvars
         - Add `(e, types.size) := betaExpr` to betaLambdaCache
         - return { betaReduced := betaExpr, prevMVarIdDecls := none }
-/
@[always_inline, inline]
def betaLambdaEnv (lam : Expr) (args : Array Expr) (unifiedMVars := false) : TranslateEnvT BetaLambdaResult := do
  let nbParams := Expr.getNumHeadLambdas lam
  let (lam', types) := generalizeLambda lam args
  let betaRes ← getBetaReduce lam' types args
  if nbParams < args.size then
     return { betaRes with betaReduced := mkAppN betaRes.betaReduced (args.extract nbParams args.size) }
  else return betaRes

  where
    getBetaReduce (e : Expr) (types : Array Expr) (args : Array Expr) : TranslateEnvT BetaLambdaResult := do
      let unifyMVarArg (mvarArg : Expr) (mAssignments : MVarAssignments) : Expr :=
        if unifiedMVars then
          match mAssignments.get? mvarArg with
          | some v => v
          | none => mvarArg
        else mvarArg
      let rec updateAssignments
        (e : Expr) (mvars : Array Expr)
        (val : Array Expr) (mAssignments : MVarAssignments)
        (idx : Nat) (offset : Nat) : MVarAssignments :=
        if offset ≥ val.size then mAssignments
        else
          match e with
          | .lam _ _ b bi =>
               if bi.isExplicit then
                 let mAssignments := mAssignments.insert mvars[idx]! (unifyMVarArg val[offset]! mAssignments)
                 updateAssignments b mvars val mAssignments (idx + 1) (offset + 1)
               else updateAssignments b mvars val mAssignments idx (offset + 1)
          | _ => mAssignments
      let assignMVars' (mvars : Array Expr) (val : Array Expr) : TranslateEnvT Unit := do
        modifyOptEnv
          fun ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, mAssignments⟩ =>
            let mAssignments := updateAssignments lam mvars val mAssignments 0 0
            ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, mAssignments⟩

      let assignMVars (mvars : Array Expr) (val : Array Expr) : TranslateEnvT MVarIdDecls := do
        let decls ← getMVarDecls mvars
        assignMVars' mvars val
        return decls
      match (← get).optEnv.memCache.betaLambdaCache.get? (e, types.size) with
      | some b =>
          -- assign mvars with value
          let decls ← assignMVars b.mvarArgs args
          return {betaReduced := b.betaReduced, prevMVarIdDecls := decls}
      | none =>
          let mvars ← types.mapM (λ t => mkFreshExprMVar (some t))
          let betaExpr := betaLambda e mvars
          -- update cache
          let betaDecl := { betaReduced := betaExpr, mvarArgs := mvars }
          updateBetaLambdaCache e types.size betaDecl
          -- assign mvars with value
          assignMVars' mvars args
          return {betaReduced := betaExpr, prevMVarIdDecls := none }


inductive ResolveTypeStack where
 | InitExpr (t : Expr) : ResolveTypeStack
 | ArgsExpr (f : Expr) (args : Array Expr) (idx : Nat) (stop : Nat) : ResolveTypeStack


/-- Same as the default `isProp` but cache result. -/
@[inline]
def isPropEnv (e : Expr) : TranslateEnvT Bool := do
  let useCache := !e.hasMVar
  if useCache then
    match (← get).optEnv.memCache.isPropCache.get? e with
    | some b => return b
    | none => isPropAndCache e useCache
  else isPropAndCache e useCache

  where
    @[always_inline, inline]
    isPropAndCache (e : Expr) (useCache : Bool) : TranslateEnvT Bool := do
      match (← isPropQuick e) with
      | .true  => return true
      | .false => return false
      | .undef =>
          let isPropType (t : Expr) :=
             match t with
             | Expr.sort u => u.isAlwaysZero
             | _ => false
          let b := isPropType (← inferTypeEnv e)
          unless !useCache do
            updatePropCache e b
          return b


/-- Return `true` is `t` is a potential resolvable type -/
def isResolvableType (t : Expr) : TranslateEnvT Bool := do
  match t with
   | Expr.const n _ =>
        match ← getConstEnvInfo n with
        | cinfo@ (.defnInfo _) =>
             if (← isClassConstraint n) then return false
             let t ← if cinfo.type.hasMVar then instantiateMVars cinfo.type else pure cinfo.type
             match t with
             | Expr.sort u => return !u.isAlwaysZero
             | _ => return false
        | _ => return false
   | _ => return false

/-- Given `t x₀ .. xₙ` a type expression, this function resolves type
    abbreviation by performing the following:
    - When `t := Expr.const n us ∧ `defnInfo(n) := d α₀ ... αₙ`:
       - return `resolveTypeAbbrev $ d (resolveTypeAbbrev x₀) ... (resolveTypeAbbrev xₙ)`
    - Otherwise
       - return `t (resolveTypeAbbrev x₀) ... (resolveTypeAbbrev xₙ)`
-/
private partial def resolveTypeAbbrevAux (s : List ResolveTypeStack) : TranslateEnvT Expr := do
  match s with
  | .InitExpr t :: xs =>
      let (f, args) := getAppFnWithArgs t
      match f with
      | Expr.const n us =>
         match (← getConstEnvInfo n) with
         | cinfo@(ConstantInfo.defnInfo _) =>
            let auxApp ← instantiateValueLevelParams cinfo us
            resolveTypeAbbrevAux ( .InitExpr (Expr.beta auxApp args) :: xs)
         | _ => resolveTypeAbbrevAux ( .ArgsExpr f args 0 args.size :: xs)
      | _ =>
         match xs with
         | [] => return t
         | .ArgsExpr f args idx stop :: xs =>
              resolveTypeAbbrevAux ( .ArgsExpr f (args.set! idx t) (idx + 1) stop :: xs )
         | _ => throwEnvError "resolveTypeAbbrevAux: unreachable case !!!"
  | .ArgsExpr f args idx stop :: xs =>
       if idx ≥ stop then
         let t' := mkAppN f args
         match xs with
         | [] => return t'
         | .ArgsExpr f' args' idx' stop' :: ys' =>
               resolveTypeAbbrevAux ( .ArgsExpr f' (args'.set! idx' t') (idx' + 1) stop' :: ys' )
         | _ => throwEnvError "resolveTypeAbbrevAux: unreachable case !!!"
       else resolveTypeAbbrevAux (.InitExpr args[idx]! :: s)
  | _ => throwEnvError "resolveTypeAbbrevAux: unreachable case !!!"


@[inline, always_inline] def resolveTypeAbbrev (t : Expr) : TranslateEnvT Expr :=
  resolveTypeAbbrevAux [.InitExpr t]

/-- Return all fvar expressions in `e`. The return array preserved dependencies between fvars,
    i.e., child fvars appear first.
    TODO: change function to pure tail rec call using stack-based approach
-/
@[inline] partial def getFVarsInExpr (e : Expr) : TranslateEnvT (Array Expr) :=
 let rec @[specialize] visit (e : Expr) (acc : Array Expr) : TranslateEnvT (Array Expr) := do
  if !e.hasFVar then return acc else
    match e with
    | Expr.forallE _ d b _   => visit b (← visit d acc)
    | Expr.lam _ d b _       => visit d (← visit b acc)
    | Expr.mdata _ e         => visit e acc
    | Expr.letE _ t v b _    => visit t (← visit v (← visit b acc))
    | Expr.app f a           => visit a (← visit f acc) -- considering arguments in proper order
    | Expr.proj _ _ e        => visit e acc
    | Expr.fvar _            => return (← visit (← inferTypeEnv e) acc).push e
    | _                      => return acc
 visit e #[]

/-- Return `true` whenever `e` satisfies one of the following:
    - `e` is a sort type;
    - `e` is a const or variable of sort type;
    - `e` is an application that transitively has at least one argument of sort type.
-/
partial def isGenericParam (e : Expr) : TranslateEnvT Bool := do
 match e with
 | Expr.sort .zero -- prop type
 | Expr.lit ..
 | Expr.lam ..
 | Expr.proj ..
 | Expr.letE .. => return false
 | Expr.forallE _n t b _ => isGenericParam t <||> isGenericParam b
 | Expr.sort .. => return true
 | Expr.mdata _ e  => isGenericParam e
 | Expr.const n _ =>
     match (← getConstEnvInfo n) with
     | .defnInfo _ =>
          if (← isInstanceClass n <||> isClassConstraint n) then return false
          -- resolve type abbreviation (if any)
          let t ← resolveTypeAbbrev e
          if !(exprEq t e) then isGenericParam t
          else return false
     | .opaqueInfo _
     | .axiomInfo _ => isGenericParam (← inferTypeEnv e)
     | _ => return false
 | Expr.fvar _ => isGenericParam (← inferTypeEnv e)
 | Expr.app _ arg => isGenericParam arg
 | Expr.bvar _ => throwEnvError "isGenericParam: unexpected bound variable {reprStr e}"
 | Expr.mvar .. => throwEnvError "isGenericParam: unexpected meta variable {reprStr e}"

/-- Type to represent the parameters instantiating the implicit arguments for a given function.
    (see function `getImplicitParameters`)
-/
structure ImplicitInfo where
  /-- Corresponds to an effective parameter for a given function (implicit or not). -/
  effectiveArg : Expr

  /-- Flag set to `true` when the effective parameter instantiates an implicit parameter. -/
  isInstance : Bool

  /-- Flag set to `true` when the effective parameter instantiates an implicit parameter
      but is still polymorphic, i.e., predicate `isGenericParam` is satisfied.
  -/
  isGeneric : Bool

deriving Repr, Inhabited

abbrev ImplicitParameters := Array ImplicitInfo

/-- Helper function for `retrieveGenericFVars` and `retrieveGenericArgs` --/
def updateGenericArgs
  (e : Expr) (gargs : Array Expr)
  (pset : Std.HashSet Expr) : TranslateEnvT (Array Expr × Std.HashSet Expr) := do
 let fvars ← getFVarsInExpr e
 let mut gargs := gargs
 let mut pset := pset
 for h : i in [:fvars.size] do
   let p := fvars[i]
   if !(pset.contains p) then
     gargs := gargs.push p
     pset := pset.insert p
 return (gargs, pset)

/-- Given arguments `params` obtained from getImplicitParameters, perform the following:
      let V := #[α | i ∈ [0..n] ∧ α ∈ getFVarsInExpr params[i] ∧ params[i].isGeneric]
      return V
-/
def retrieveGenericFVars (params : ImplicitParameters) : TranslateEnvT (Array Expr) := do
  let mut genericArgs := #[]
  let mut knownGenParams := (.emptyWithCapacity : Std.HashSet Expr)
  for h : i in [:params.size] do
    let e := params[i]
    if e.isGeneric then
      (genericArgs, knownGenParams) ← updateGenericArgs e.effectiveArg genericArgs knownGenParams
  return genericArgs


/-- Given `params` an implicit parameters perform the following:
      let genArgs ← retrieveGenericFVars
      let P := #[ params[i].effectiveArgs | i ∈ [0..params.size-1] ∧ ¬ params[i].isInstance ]
      return `genArgs ++ P`
-/
@[inline] def getEffectiveParams (params : ImplicitParameters) : TranslateEnvT (Array Expr) := do
  let mut args ← retrieveGenericFVars params
  for h : i in [:params.size] do
    let e := params[i]
    if !e.isInstance then
      args := args.push e.effectiveArg
  return args

/-- Given a fun body `λ α₀ → ... λ αₙ → body` and `params` the implicit parameters info
    for the corresponding function, perform the following actions:
      - let A := [α₀, ..., αₙ]
      - let B := [ A[i] | i ∈ [0..n] ∧ ¬ params[i].isInstance ]
      - let S := [ A[i] | i ∈ [0..n] ∧ params[i].isInstance ]
      - let R := [ params[i].effectiveArg | i ∈ [0..n] ∧ params[i].isInstance ]
      - let β₀, .., βₘ = B
      - return `λ β₀ → ... λ βₘ → body [S[0]/R[0]] ... [S[k]/R[k]]` with k = S.size-1

    Assume that params.size ≤ n
    TODO: change function to pure tail rec call using stack-based approach
-/
partial def specializeLambda (fbody : Expr) (params : ImplicitParameters) : Expr :=
  let rec visit (idx : Nat) (stop : Nat) (e : Expr) (k : Expr → Expr) : Expr :=
    if idx ≥ stop then k e
    else
      match e with
      | Expr.lam n t b bi =>
         let p := params[idx]!
         if !p.isInstance then
           visit (idx + 1) stop b fun b' =>
             k (Expr.lam n t b' bi)
         else
           visit (idx + 1) stop (Expr.beta e #[p.effectiveArg]) k
      | _ => k e
  visit 0 (params.size) fbody (λ e => e)

/-- Given `f` a function name expression, `params` its implicit parameters info (see `getImplicitParameters`),
    and `fbody` corresponding the recursive definition for `f`, perform the following actions:
      - let fbody' be `fbody` in which the recurisve call is annotated with `_solver.recursivecall`
      - When ∀ i ∈ [0..params.size-1], ¬ params[i].isInstance:
          - return fbody'
      - Otherwise:
          - let genFVars ← retrieveGenericFVars params
          - return mkLambdaFVars genFVars (specializeLambda fbody' params) (usedOnly := true)
    An error is triggered when `f` is not a name expression.
-/
partial def generalizeRecCall (f : Expr) (params: ImplicitParameters) (fbody : Expr) : TranslateEnvT Expr := do
 match f with
 | Expr.const n _  =>
     let fbody' := fbody.replace (replacePred n)
     if !(params.any (λ p => p.isInstance)) then
       return fbody'
     else
       let genFVars ← retrieveGenericFVars params
       mkLambdaFVars genFVars (specializeLambda fbody' params) (usedOnly := true)
 | _ => throwEnvError "generalizeRecCall: name expression expected but got {reprStr f}"

where
  replacePred (n : Name) (e : Expr) : Option Expr := do
   match e.getAppFn with
   | Expr.const rn _ =>
      if rn == n
      then some (tagAsRecursiveCall e)
      else none
   | _ => none


/-- Return `fₙ` if `body[mkAnnotation `_solver.recursivecall _'/_recFun α₁ ... αₖ x₁ ... xₙ] := fₙ` is already
    in the recursive function map.
    Otherwise,
       - update recursive function map with `body[mkAnnotation `_solver.recursivecall _'/_recFun α₁ ... αₖ x₁ ... xₙ] := f`
       - return `f`.
     where:
       - α₁ ... αₖ` correspond to the implicit arguments of `f` that are still polymorphic (if any).
       - `x₁ ... xₙ` correspond to the effective parameters of the recursive call (excluding implicit arguments).
    NOTE:
      - `f` is also removed from the visiting cache.
      - The polymorphic instance cache is updated with `f := body[mkAnnotation `_solver.recursivecall _'/_recFun α₁ ... αₖ x₁ ... xₙ]`
        (if required) for all cases. This is essential to avoid performing structural equivalence check again on an
        already handled recursive function.
    Assumes that:
      - `f` is either a function name expression or a fully/partially instantiated polymorphic function (see `getInstApp`)
      - an entry exists for each opaque recursive function in `recFunMap` before optimization is performed
        (see function `cacheOpaqueRecFun`).
-/
partial def storeRecFunDef (f : Expr) (params : ImplicitParameters) (body : Expr) : TranslateEnvT Expr := do
  let body' := body.replace (replacePred (← mkExpr (mkConst internalRecFun)))
  -- update polymorphic instance cache
  updateRecFunInst f body'
  match (← get).optEnv.recFunMap.get? body' with
  | some fb => return fb
  | none =>
     updateRecFunMap body' f
     return f

where
  replacePred (recFun : Expr) (e : Expr) : Option Expr := do
   match toTaggedRecursiveCall? e with
   | some b =>
        let mut margs := b.getAppArgs
        -- replace any occurrence in args first
        for i in [:margs.size] do
           margs := margs.modify i (.replace (replacePred recFun))
        if params.isEmpty then
          -- case when function does not have any implicit parameters and is passed as argument (HOF)
          some (mkAppN recFun margs)
        else
          let mut effectiveArgs := #[]
          for h1 : i in [:margs.size] do
             if h2 : i < params.size
             then
               if params[i].isGeneric || !(params[i].isInstance)
               then effectiveArgs := effectiveArgs.push margs[i]
             else effectiveArgs := effectiveArgs.push margs[i] -- case when f is partially applied
          some (mkAppN recFun effectiveArgs)
   | _ => none

/-- Given `instApp` corresponding either to a function name expression or
    to a fully/partially instantiated polymorphic function (see function `getInstApp`),
    determine if `instApp` has already a mapping in `recFunInstCache`. If so then retrieve the corresponding
    function application in `recFunMap`. Otherwise return `none`.
    An error is triggered if no corresponding entry can be found in `recFunMap`.
-/
def hasRecFunInst? (instApp : Expr) : TranslateEnvT (Option Expr) := do
  let ⟨_, ⟨_, _, _, _, _,recFunInstCache,_,recFunMap, _, _, _, _, _, _, _⟩⟩ ← get
  match recFunInstCache.get? instApp with
  | some fbody =>
     -- retrieve function application from recFunMap
     match recFunMap.get? fbody with
     | none => throwEnvError "hasRecFunInst: expecting entry for {reprStr fbody} in recFunMap"
     | res => return res
  | none => return none

initialize
  registerTraceClass `Optimize.cacheExpr

end Blaster.Optimize
