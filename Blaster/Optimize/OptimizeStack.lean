import Lean
import Blaster.Optimize.Rewriting.OptimizeITE
import Blaster.Optimize.Rewriting.OptimizeProjection
import Blaster.Optimize.Telescope

open Lean Meta Elab

namespace Blaster.Optimize

structure HypsStackContext where
  oldHCtx : HypothesisContext -- old hypothesis context
  oldCache : RewriteCacheMap -- old local rewriting cache

structure MatchStackContext where
  oldMatchCtx : Option MatchNotEqPatternMap -- old match context
  oldEqualityMap : Option EqualityMap -- old equality map
  oldCache : Option RewriteCacheMap -- old local rewriting cache

structure LocalDeclStackContext where
  newCtx : LocalDeclContext -- new local decl context
  oldCtx : LocalDeclContext -- old local decl context

instance : Repr HypsStackContext where
  reprPrec _ _ := "<HypsStackContext>"

instance : Repr MatchStackContext where
  reprPrec _ _ := "<MatchStackContext>"

instance : Repr LocalDeclContext where
  reprPrec _ _ := "<LocalDeclContext>"

instance : Repr LocalContext where
  reprPrec _ _ := "<LocalContext>"

instance : Repr (Option MVarIdDecls) where
  reprPrec _ _ := "<MVarIdDecls>"

inductive OptimizeStack where
 | InitOptimizeExpr (e : Expr) (mvarDecls : Option MVarIdDecls := none)
 | InitOptimizeReturn (e : Expr) (isGlobal : Bool) (mvarDecls : Option MVarIdDecls)
 | InitOpaqueRecExpr (f : Expr) (args : Array Expr)
 | RecFunDefWaitForStorage (args : Array Expr) (instApp : Expr)
                           (subsInts : Expr) (params : ImplicitParameters)
 | RecFunDefStorage (args : Array Expr) (instApp : Expr)
                    (subsInts : Expr) (params : ImplicitParameters) (optBody : Expr)
 | ForallWaitForType (n : Name) (bi : BinderInfo) (body : Expr)
 | ForallWaitForBody (x : Expr) (t : Expr) (hctx : Option HypsStackContext) (lctx : LocalDeclContext) (isProp : Bool)
 | AppWaitForConst (args : Array Expr)
 | OptimizeMatchInfoWaitForInst (f : Expr) (args : Array Expr)
                                (startArgIdx : Nat) (pInfo : FunEnvInfo) (mInfo : MatcherRecInfo)
 | AppOptimizeImplicitArgs (f : Expr) (args : Array Expr) (idx : Nat)
                           (startArgIdx : Nat) (stopIdx : Nat) (pInfo : FunEnvInfo)
 | AppOptimizeExplicitArgs (f : Expr) (args : Array Expr) (idx : Nat)
                           (stopIdx : Nat) (pInfo : FunEnvInfo) (mInfo : Option MatchInfo)
 | InitNonFunOptimizeArgs (f : Expr) (args : Array Expr) (idx : Nat) (stopIdx : Nat)
 | NonFunOptimizeArgs (f : Expr) (args : Array Expr) (idx : Nat) (stopIdx : Nat)
 | DiteChoiceWaitForCond (f : Expr) (args : Array Expr) (pInfo : FunEnvInfo)
 | MatchChoiceOptimizeDiscrs (f : Expr) (args : Array Expr) (pInfo : FunEnvInfo)
                             (idx : Nat) (mInfo : MatchInfo)
 | LambdaWaitForType (n : Name) (bi : BinderInfo) (body : Expr) (inDite : Bool)
 | LambdaWaitForBody (x : Expr) (lctx : LocalDeclContext) (hctx : Option HypsStackContext)
 | MatchRhsLambdaWaitForType (n : Name) (bi : BinderInfo) (body : Expr)
 | MatchRhsLambdaNext (e : Expr)
 | MatchRhsLambdaWaitForBody (x : Expr) (lctx : LocalDeclContext)
 | MatchLhsSkipForallType (e : Expr)
 | MatchLhsForallWaitForBody (e : Expr) (lctx : LocalDeclContext)
 | MatchAltWaitForExpr (params : Array Expr) (lctx : LocalDeclContext) (mctx : MatchStackContext)
 | LetWaitForValue (body : Expr)
 | MDataRecCallWaitForExpr (data : MData)
 | ProjWaitForExpr (n : Name) (idx : Nat)
 deriving Repr

abbrev OptimizeContinuity := Sum (List OptimizeStack) Expr

@[always_inline, inline]
def mkHypStackContext
  (hypMapUpdated : Bool) (oldHCtx : HypothesisContext)
  (oldCache : RewriteCacheMap) : TranslateEnvT (Option HypsStackContext) := do
  if hypMapUpdated then
    modifyOptEnv fun ⟨o1, o2, _, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                     ⟨o1, o2, Std.HashMap.emptyWithCapacity 1024, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩
    return some ⟨oldHCtx, oldCache⟩
  else return none

@[always_inline, inline]
def resetHypContext (h : Option HypsStackContext) : TranslateEnvT Unit := do
  match h with
  | some ⟨oldHCtx, oldCache⟩ => updateHypothesis oldHCtx oldCache
  | none => return ()

@[always_inline, inline]
def mkMatchStackContext
  (oldMatchContext : Option MatchNotEqPatternMap) (oldEqualityMap : Option EqualityMap)
  (oldLocalCache : Option RewriteCacheMap) : TranslateEnvT MatchStackContext := do
  if oldMatchContext.isNone && oldEqualityMap.isNone && oldLocalCache.isNone then
    return ⟨oldMatchContext, oldEqualityMap, oldLocalCache⟩
  else
    modifyOptEnv fun ⟨o1, o2, _, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                     ⟨o1, o2, Std.HashMap.emptyWithCapacity 1024, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩
    return ⟨oldMatchContext, oldEqualityMap, oldLocalCache⟩

@[always_inline, inline]
def resetMatchContext (h : MatchStackContext) : TranslateEnvT Unit :=
  modifyOptEnv
    fun ⟨o1, o2, localCache, o4, o5, o6, o7, o8, ⟨hypothesisMap, equalityMap⟩, matchInContext, o11, o12, o13, o14, o15⟩ =>
      let localCache := h.oldCache.getD localCache
      let equalityMap := h.oldEqualityMap.getD equalityMap
      let matchInContext := h.oldMatchCtx.getD matchInContext
      ⟨o1, o2, localCache, o4, o5, o6, o7, o8, ⟨hypothesisMap, equalityMap⟩, matchInContext, o11, o12, o13, o14, o15⟩

@[always_inline, inline]
def mkLocalDeclStackContext (newCtx : LocalDeclContext) : TranslateEnvT LocalDeclContext := do
  let oldCtx := (← get).optEnv.ctx
  updateLocalContext newCtx
  return oldCtx

@[always_inline, inline]
def resetLocalDeclContext (oldCtx : LocalDeclContext) : TranslateEnvT Unit :=
  updateLocalContext oldCtx

def restoreMVarDecls (optDecls : Option MVarIdDecls) : TranslateEnvT Unit :=
  match optDecls with
  | none => pure ()
  | some mdecls =>
      let rec updateAssignments
        (idx : Nat) (stop : Nat) (mdecls : MVarIdDecls)
        (mAssignments : MVarAssignments) : MVarAssignments :=
        if idx ≥ stop then mAssignments
        else
          let d := mdecls[idx]!
          let mAssignments := mAssignments.insert d.mvar d.value
          updateAssignments (idx + 1) stop mdecls mAssignments
      modifyOptEnv
        fun ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, mAssignments⟩ =>
          let mAssignments := updateAssignments 0 mdecls.size mdecls mAssignments
          ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, mAssignments⟩

def isInEqualityMap (e : Expr) : TranslateEnvT Expr := do
  match (← get).optEnv.hypothesisContext.equalityMap.get? e with
  | none => return e
  | some b => return b

def stackContinuity (stack : List OptimizeStack) (optExpr : Expr) (skipCache := false) : TranslateEnvT OptimizeContinuity := do
  match stack with
  | [] => return Sum.inr optExpr

  | .InitOptimizeReturn e isGlobal mvarDecls :: xs =>
       let optExpr ← isInEqualityMap optExpr
       if !skipCache && !e.hasMVar then updateOptimizeEnvCache e optExpr isGlobal
       restoreMVarDecls mvarDecls
       match xs with
       | [] => return Sum.inr optExpr
       | _ => stackContinuity xs optExpr

  | .RecFunDefWaitForStorage args instApp subsInst params :: xs =>
       -- optExpr corresponds to optimized rec fun body
       -- continuity with normOpaqueAndRecFun
       return Sum.inl (.RecFunDefStorage args instApp subsInst params optExpr :: xs)

  | .ForallWaitForType n bi body :: xs =>
       -- optExpr corresponds to optimized forall binder type
       -- check forall reduction to avoid optimizing body
       let isProp ← withLocalContext $ isPropEnv (mkForall n bi optExpr body)
       if let some r ← forallReduction? optExpr body isProp then
         match r with
         | Expr.const ``True _ => stackContinuity xs r
         | _ => return Sum.inl ( .InitOptimizeExpr r :: xs)
       else
         -- continuity with optimizing forall body
         withLocalContext $ do
           withLocalDecl' n bi optExpr fun x => do
             let body' := instantiate1' body x
             let ⟨_, ⟨_, _, localRewriteCache, _, _, _, _, _, hypothesisContext, _, _, _, _, _, _⟩⟩ ← get
             let hypUpdated ← addHypotheses optExpr x (isPropBody := isProp)
             let hctx ← mkHypStackContext hypUpdated hypothesisContext localRewriteCache
             let lctx ← mkLocalDeclStackContext (← mkLocalContext)
             return Sum.inl ( .InitOptimizeExpr body' :: .ForallWaitForBody x optExpr hctx lctx isProp :: xs)

  | .ForallWaitForBody x t hctx lctx isProp :: xs =>
       -- optExpr corresponds to optimized forall body
       -- continiuity with applying forall normalization rules
       let ⟨_, ⟨_, _, _, _, _, _, _, _, ⟨hypothesisMap, _⟩, _, _, _, _, _, _⟩⟩ ← get
       resetHypContext hctx
       let e ← withLocalContext $ do optimizeForall x t hypothesisMap optExpr isProp
       resetLocalDeclContext lctx
       if ← isRestart then
         resetRestart
         return Sum.inl (.InitOptimizeExpr e :: xs)
       else -- continuity with optimizing next expression
         stackContinuity xs (← mkExpr e)

  | .AppWaitForConst args :: xs =>
       -- optExpr corresponds to optimized fun app
       -- reset inFunApp flag
       setInFunApp false
       -- check if optExpr is a lambda
       if optExpr.isLambda then
         -- perform beta reduction and apply optimization
         let betaRes ← withLocalContext $ do betaLambdaEnv optExpr args
         return Sum.inl (.InitOptimizeExpr betaRes.betaReduced betaRes.prevMVarIdDecls :: xs)
       else
         let (rf, extraArgs) := getAppFnWithArgs optExpr
         let args ← resolveMVarsArgs extraArgs args
         let is_match ← isMatchExpr rf
         if (← isNotFun rf <&&> pure !is_match) then
            return Sum.inl (.InitNonFunOptimizeArgs rf args extraArgs.size args.size :: xs)
         else
           let pInfo ← withLocalContext $ do getFunEnvInfo rf
           -- apply optimization on match generic instance (if necessary)
           match (← hasUnOptMatchInfo? rf) with
           | none =>
              -- continuity with optimization on implicit arguments
              return Sum.inl (.AppOptimizeImplicitArgs rf args extraArgs.size extraArgs.size args.size pInfo :: xs)
           | some (mInfo, instApp) =>
              -- continuity with optimizing match generic instance
              -- NOTE: instApp is expected to be a lambda term
              -- NOTE: we here only want to optimize the lambda params type, which mainly
              -- correspond to the match lhs.
              match instApp with
              | Expr.lam n t b bi =>
                    let mWait := .OptimizeMatchInfoWaitForInst rf args extraArgs.size pInfo mInfo :: xs
                    -- NOTE: we only optimize the lhs forall body and not the types.
                    return Sum.inl (.MatchLhsSkipForallType t :: .MatchRhsLambdaWaitForType n bi b :: mWait)
              | _ => throwEnvError "stackContinuity: lambda expected for match instance but got {reprStr instApp}"


  | .OptimizeMatchInfoWaitForInst f args startArgIdx pInfo mInfo :: xs =>
       -- optExpr corresponds to optimized match generic instance
       -- update cache isMatcherCache
       if let Expr.const n _ := f then
         let argInfo := ({ name := n, nameExpr := f, instApp := optExpr, recInfo := mInfo } : MatchInfo)
         updateIsMatcherCache n argInfo
         -- apply optimization only on implicit parameters to remove mdata annotation
         -- we don't consider explicit parameters at this stage to avoid performing
         -- optimization on unreachable arguments
         return Sum.inl (.AppOptimizeImplicitArgs f args startArgIdx startArgIdx args.size pInfo :: xs)
       else throwEnvError "stackContinuity: name expression for match application but got {reprStr f} !!!"

  | .NonFunOptimizeArgs f args idx stopIdx :: xs =>
       -- optExpr corresponds to the optimized non-fun argument referenced by idx.
       -- continuity with optimizing the next implicit argument.
       return Sum.inl (.NonFunOptimizeArgs f (args.set! idx optExpr) (idx + 1) stopIdx :: xs)

  | .AppOptimizeImplicitArgs f args idx startArgIdx stopIdx pInfo :: xs =>
       -- optExpr corresponds to the optimized implicit argument referenced by idx.
       -- continuity with optimizing the next implicit argument.
       return Sum.inl (.AppOptimizeImplicitArgs f (args.set! idx optExpr) (idx + 1) startArgIdx stopIdx pInfo :: xs)

  | .AppOptimizeExplicitArgs f args idx stopIdx pInfo mInfo :: xs =>
       -- optExpr corresponds to the optimized explicit argument referenced by idx.
       -- continuity with optimizing the next explicit argument.
       return Sum.inl (.AppOptimizeExplicitArgs f (args.set! idx optExpr) (idx + 1) stopIdx pInfo mInfo :: xs)

  | .DiteChoiceWaitForCond f args pInfo :: xs =>
       -- optExpr corresponds to the optimized Blaster.dite' conditional, i.e., referenced by index 1.
       -- When some r ← optimizeDiteChoice f (args.set! 1 optExpr)
       --  - continuity with optimizing `r`
       -- Otherwise
       --  - continuity with optimizing remaining explicit parameters before reduction
       if let some r ← optimizeDITEChoice f (args.set! 1 optExpr) then
           return Sum.inl (.InitOptimizeExpr r :: xs)
       else
          return Sum.inl (.AppOptimizeExplicitArgs f (args.set! 1 optExpr) 2 args.size pInfo none :: xs)

  | .MatchChoiceOptimizeDiscrs f args pInfo idx mInfo :: xs =>
       -- optExpr corresponds to the optimized match discriminator referenced by idx.
       -- continuity with optimizing the next discriminator
       return Sum.inl (.MatchChoiceOptimizeDiscrs f (args.set! idx optExpr) pInfo (idx + 1) mInfo :: xs)

  | .LambdaWaitForType n bi body inDite :: xs =>
       -- optExpr corresponds to optimized lambda type
       withLocalContext $ do
         withLocalDecl' n bi optExpr fun x => do
           let bodyOpt := .InitOptimizeExpr (instantiate1' body x)
           let lctx ← mkLocalDeclStackContext (← mkLocalContext)
           if inDite then
             let ⟨_, ⟨_, _, localRewriteCache, _, _, _, _, _, hypothesisContext, _, _, _, _, _, _⟩⟩ ← get
             let hypsUpdated ← addHypotheses optExpr x
             let hypsCtx ← mkHypStackContext hypsUpdated hypothesisContext localRewriteCache
             return Sum.inl (bodyOpt :: .LambdaWaitForBody x lctx hypsCtx :: xs)
           else return Sum.inl (bodyOpt :: .LambdaWaitForBody x lctx none :: xs)

  | .LambdaWaitForBody x lctx hctx :: xs =>
       -- optExpr corresponds to optimized lambda body
       -- continuity with optimizing next expression
       resetHypContext hctx
       let e ← withLocalContext $ do mkLambdaExpr x optExpr
       resetLocalDeclContext lctx
       stackContinuity xs e

  | .MatchRhsLambdaWaitForType n bi body :: xs =>
        -- optExpr corresponds to optimized lambda type
        -- continuity with optimizing body
        withLocalContext $ do
          withLocalDecl' n bi optExpr fun x => do
            let bodyOpt := .MatchRhsLambdaNext (instantiate1' body x)
            let lctx ← mkLocalDeclStackContext (← mkLocalContext)
            return Sum.inl (bodyOpt :: .MatchRhsLambdaWaitForBody x lctx :: xs)

  | .MatchRhsLambdaWaitForBody x lctx :: xs =>
        -- optExpr corresponds to optimized lambda body
        -- continuity with optimizing next expression
        -- NOTE: We can't catch optimize result here as match
        -- rhs has not been optimized yet.
        let e ← withLocalContext $ do mkLambdaFVar x optExpr
        resetLocalDeclContext lctx
        stackContinuity xs e

  | .MatchAltWaitForExpr params lctx mctx :: xs =>
       -- optExpr corresponds to the optimized match rhs
       -- continuity with optimizing next expression
       let e ← withLocalContext $ do mkExpr (← mkLambdaFVars' params optExpr)
       resetMatchContext mctx
       resetLocalDeclContext lctx
       stackContinuity xs e

  | .MatchLhsForallWaitForBody x lctx :: xs =>
       -- optExpr corresponds to the optimized lhs forall body
       -- continuity with optimizing next expression
       let e ← withLocalContext $ do mkForallExpr x optExpr
       resetLocalDeclContext lctx
       stackContinuity xs e

  | .LetWaitForValue body :: xs =>
       -- optExpr corresponds to the optimized let value
       -- continuity with optimizing body
       return Sum.inl (.InitOptimizeExpr (body.instantiate1 optExpr) :: xs)

  | .MDataRecCallWaitForExpr d :: xs =>
       -- optExpr corresponds to the annotated rec call that is optimized when `normalizeFunCall` is set to false
       -- continuity with optimizing next expression
       setNormalizeFunCall true
       stackContinuity xs (← mkExpr (Expr.mdata d optExpr))

  | .ProjWaitForExpr n idx :: xs =>
      -- optExpr corresponds to optimized projection structure
      if let some re ← optimizeProjection? n idx optExpr then
         return Sum.inl (.InitOptimizeExpr re :: xs)
      else
        -- continuity with optimizing next expression
        stackContinuity xs (← mkExpr $ mkProj n idx optExpr)

  | _ => throwEnvError "stackContinuity: unexpected optimize stack continuity {reprStr stack} !!!"

  where
    /-- Given a function `f := Expr const n l` perform the following:
         - When `n := mInfo ∈ isMatcherCache` (i.e., match info already optimized)
             - return `none`
         - When let some mInfo ← getMatcherRecInfo? n l (i.e., f's generic instance not optimized)
             - return `some $ Sum.inr (mInfo, matchFun)`
         - Otherwise `none`
    -/
    @[always_inline, inline]
    hasUnOptMatchInfo? (f : Expr) : TranslateEnvT (Option (MatcherRecInfo × Expr)) := do
      if (← isMatcher? f).isSome then return none -- already optimized
      else if let Expr.const n l := f then
        if let some mInfo ← getMatcherRecInfo? n l then
          let cInfo ← getConstEnvInfo n
          let matchFun ← instantiateValueLevelParams cInfo l
          return some (mInfo, matchFun)
        else return none
      else return none

    @[always_inline, inline]
    resolveMVarsArgs (extra_args : Array Expr) (args : Array Expr) : TranslateEnvT (Array Expr) :=
      let rec visit (idx : Nat) (stop : Nat) (args : Array Expr) : TranslateEnvT (Array Expr) := do
         if idx ≥ stop then return args
         else
           match args[idx]! with
           | e@(Expr.mvar _) => visit (idx + 1) stop (args.set! idx (← getMVarValue e))
           | _ => visit (idx + 1) stop args
      let rec visit'
          (idx : Nat) (offset : Nat) (stop : Nat)
          (extra_args : Array Expr) (args : Array Expr) (pargs : Array Expr) : TranslateEnvT (Array Expr) := do
         if idx ≥ stop then return pargs
         else
           let p := if idx < offset then extra_args[idx]! else args[idx - offset]!
           match p with
           | e@(Expr.mvar _) => visit' (idx + 1) offset stop extra_args args (pargs.push (← getMVarValue e))
           | _ => visit' (idx + 1) offset stop extra_args args (pargs.push p)
      let extra_size := extra_args.size
      if extra_size == 0 then
        visit 0 args.size args
      else
        let stop := extra_size + args.size
        visit' 0 extra_size stop extra_args args (Array.emptyWithCapacity stop)

@[always_inline, inline]
def mkOptimizeContinuity (e : Expr) (stack : List OptimizeStack) : TranslateEnvT OptimizeContinuity := do
  if ← isRestart then
    resetRestart
    return Sum.inl (.InitOptimizeExpr e :: stack)
  else stackContinuity stack (← mkExpr e)

/-- Apply simplification/normalization rules on Blaster.dite' expressions.
    Assume that f = Expr.const ``Blaster.dite'.
-/
@[always_inline, inline]
def optimizeIfThenElse? (f : Expr) (args : Array Expr) (stack : List OptimizeStack) :
  TranslateEnvT OptimizeContinuity := withLocalContext $ do
   mkOptimizeContinuity (← optimizeDITE f args) stack

@[always_inline, inline]
def isInOptimizeEnvCache (a : Expr) (stack : List OptimizeStack) (mvarDecls : Option MVarIdDecls) : TranslateEnvT (Sum (List OptimizeStack) OptimizeContinuity) := do
  let env ← get
  -- NOTE: Always consider global context when `a` does not contain any FVar/MVar.
  let isGlobal := !(hasVar a) || isGlobalContext env
  let useCache := !a.hasMVar
  if useCache then
    match isInOptimizeCache? a isGlobal env with
    | some b => Sum.inr <$> stackContinuity stack b
    | none =>
       return Sum.inl (.InitOptimizeReturn a isGlobal mvarDecls :: stack)
  else return Sum.inl (.InitOptimizeReturn a isGlobal mvarDecls :: stack)

  where
    hasVar (e : Expr) : Bool := e.hasFVar || e.hasMVar

end Blaster.Optimize
