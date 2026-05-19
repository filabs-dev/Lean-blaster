import Lean
import Blaster.Optimize.Rewriting.OptimizeApp

open Lean Meta Elab

namespace Blaster.Optimize

/-- Perform the following normalization on `l`
    - When `l := .mvar m`
       - When `some l := getLevelMVarAssignmentExp (← getMCtx) m`
          - return l
       - Otherwise
          - return ⊥
    - When `l := .succ l'`
        - return .succ (← normLevel l')
    - When `l := .max l1 l2`
        - return .max (← normLevel l1) (← normLevel l2)
    - When `l := .imax l1 l2`
        - return .imax (← normLevel l1) (← normLevel l2)
    - Otherwise
        - return `l`
-/
partial def normLevel (l : Level) : TranslateEnvT Level := do
 match l with
 | .mvar m =>
      let some l := getLevelMVarAssignmentExp (← getMCtx) m
        | throwEnvError "normLevel: level assignment expected for meta variables {reprStr m}"
      normLevel l
 | .succ l' => return .succ (← normLevel l')
 | .max l1 l2 => return .max (← normLevel l1) (← normLevel l2)
 | .imax l1 l2 => return .imax (← normLevel l1) (← normLevel l2)
 | _ => return l -- case for .param and .zero

/-- Given `e := Expr.const n l, apply the following normalization rule:
     - When `n := Nat.zero` return `Expr.lit (Literal.natVal 0)`

     - When `n := Nat.pred`
         - return `λ n => n - 1`

     - When `n := Nat.succ`
         - return `λ n => 1 + n`

     - When `n := Nat.le`
         - return `λ x y => ¬ (y < x)`

     - When `n := Nat.ble` ∧ (← isOptimizeRecCall):
         - return `λ x y => decide' (¬ y < x)`

     - When `n := Nat.beq` ∧ (← isOptimizeRecCall):
         - return `λ x y => x == y`

     - When `n := Int.negSucc ∧ ¬ (← isInFunApp)`
         - return `λ n => Int.neg (Int.ofNat (1 + n))`

     - When `n := Int.le`
         - return `λ x y => ¬ (y < x)`

     - When `n := ite`
         - return `λ (α : Sort u) (p : Prop) [h : Decidable p] (t e : α) =>
                     Blaster.dite' α p (fun _ => t) (fun _ => e)`

     - When `n := dite`
         - return `λ (α : Sort u) (p : Prop) [h : Decidable p] (t : p → α) (e : ¬ p → α) =>
                     Blaster.dite' α p t e`

     - When `n := Decidable.decide`
         - return `λ (p : Prop) [h : Decidable p] => Blaster.decide' p`

     - When `isCtorName n`
         - return `mkExpr e`

     - When `¬ (← isInFunApp):
         - When `¬ isNotFun e ∧ ¬ hasImplicitArgs e`:
             - When `isRecursiveFun n` (i.e., a recursive function passed as argument):
                 - return `(← normOpaqueAndRecFun e #[] )`
             - When `(← getFunBody e).isSome ∧ ¬ isRecursiveFun n ∧ ¬ isNotFoldable e`:
                 - return `optimizer (← getFunBody e)`

     - When `(← isInFunApp) ∧ ¬ isNotFun e ∧ ¬ isNotFoldable e ∧ ¬ hasImplicitArgs e ∧ (← getFunBody e).isSome`:
          - return `← getFunBody e`

     - Otherwise:
         - When `isResolvebleType e` :
             - return `mkExpr (← resolveTypeAbbrev e)`
         - Otherwise
             - return `mkExpr e`
-/
def normConst (e : Expr) (stack : List OptimizeStack) : TranslateEnvT OptimizeContinuity := do
  match e with
  | Expr.const n l =>
       withLocalContext $ do
         match n with
         | ``Nat.zero => stackContinuity stack (← mkNatLitExpr 0)
         | _ =>
           if (← isPartialDef n) then throwEnvError "normConst: partial function not supported {n} !!!"
           if (← isUnsafeDef n) then throwEnvError "normConst: unsafe definition not supported {n} !!!"
           if let some r ← isToNormOpaqueFun n then return r
           let e' ← normConstLevel n l
           if (← isCtorName n) then return ← stackContinuity stack (← mkExpr e')
           if let some r ← isHOF n e' then return r
           if (← isResolvableType e')
           then stackContinuity stack (← mkExpr (← resolveTypeAbbrev e'))
           else stackContinuity stack (← mkExpr e')

  | _ => throwEnvError "normConst: name expression expected but got {reprStr e}"

  where
    /-- Normalizing level in Expr.const due to normalization perform on sort (see normSort in Basic) -/
    @[always_inline, inline]
    normConstLevel (n : Name) (xs : List Level) : TranslateEnvT Expr := do
      return Expr.const n (← xs.mapM normLevel)

    /-- Apply the following normalization rules on opaque functions:
         - Nat.pred ==> λ n => n - 1
         - Nat.succ ==> λ n => 1 + n
         - Nat.le ==> λ x y => ¬ (y < x)
         - Nat.ble ==> λ x y => Blaster.decide' (¬ y < x) (if isOptimizeRecCall)
         - Nat.beq ==> λ x y => x == y (if isOptimizeRecCall)
         - Int.negSucc ==> λ n => Int.neg (Int.ofNat (1 + n)) (if ¬ isInFunApp)
         - Int.le ==> λ x y => ¬ (y < x)
         - ite ==> λ (α : Sort u) (p : Prop) [h : Decidable p] (t e : α) => Blaster.dite' α p (fun _ => t) (fun _ => e)
         - dite ==> λ (α : Sort u) (p : Prop) [h : Decidable p] (t : p → α) (e : ¬ p → α) => Blaster.dite' α p t e
         - Decidable.decide ==> λ (p : Prop) [h : Decidable p] => Blaster.decide' p
    -/
    @[always_inline, inline]
    isToNormOpaqueFun (n : Name) : TranslateEnvT (Option OptimizeContinuity) := do
     match n with
     | ``Nat.pred =>
           let body ← mkExpr $ mkApp2 (← mkNatSubOp) (mkBVar 0) (← mkNatLitExpr 1)
           let lam := mkLambda (← Term.mkFreshBinderName) BinderInfo.default (← mkNatType) body
           stackContinuity stack (← mkExpr lam)

     | ``Nat.succ =>
           let body ← mkExpr $ mkApp2 (← mkNatAddOp) (← mkNatLitExpr 1) (mkBVar 0)
           let lam := mkLambda (← Term.mkFreshBinderName) BinderInfo.default (← mkNatType) body
           stackContinuity stack (← mkExpr lam)

     | ``Nat.le =>
          let ltExpr ← mkExpr $ mkApp2 (← mkNatLtOp) (mkBVar 0) (mkBVar 1)
          let notExpr ← mkExpr $ (mkApp (← mkPropNotOp) ltExpr)
          let lam1 ← mkExpr (mkLambda `y BinderInfo.default (← mkNatType) notExpr)
          let lam2 ← mkExpr (mkLambda `x BinderInfo.default (← mkNatType) lam1)
          stackContinuity stack lam2

     | ``Nat.ble =>
           if (← isOptimizeRecCall) then
             let leExpr ← mkExpr $ mkApp (← mkPropNotOp) (← mkExpr (mkApp2 (← mkNatLtOp) (mkBVar 0) (mkBVar 1)))
             let body ← mkExpr $ mkApp (← mkBlasterDecideConst) leExpr
             let lam1 ← mkExpr $ mkLambda (← Term.mkFreshBinderName) BinderInfo.default (← mkNatType) body
             let lam2 := mkLambda (← Term.mkFreshBinderName) BinderInfo.default (← mkNatType) lam1
             stackContinuity stack (← mkExpr lam2)
           else stackContinuity stack (skipCache := true) e -- don't catch

     | ``Nat.beq =>
           if (← isOptimizeRecCall) then
             let body ← mkExpr $ mkApp2 (← mkNatBEqOp) (mkBVar 1) (mkBVar 0)
             let lam1 ← mkExpr $ mkLambda (← Term.mkFreshBinderName) BinderInfo.default (← mkNatType) body
             let lam2 := mkLambda (← Term.mkFreshBinderName) BinderInfo.default (← mkNatType) lam1
             stackContinuity stack (← mkExpr lam2)
           else stackContinuity stack (skipCache := true) e -- don't catch

     | ``Int.negSucc =>
             if !(← isInFunApp) then
               let addExpr ← mkExpr $ mkApp2 (← mkNatAddOp) (← mkNatLitExpr 1) (mkBVar 0)
               let intExpr ← mkExpr $ mkApp (← mkIntOfNat) addExpr
               let body ← mkExpr $ mkApp (← mkIntNegOp) intExpr
               let lam := mkLambda (← Term.mkFreshBinderName) BinderInfo.default (← mkNatType) body
               stackContinuity stack (skipCache := true) (← mkExpr lam) -- don't catch
             else stackContinuity stack (skipCache := true) (← mkIntNegSucc) -- don't catch

     | ``Int.le =>
          let ltExpr ← mkExpr $ mkApp2 (← mkIntLtOp) (mkBVar 0) (mkBVar 1)
          let notExpr ← mkExpr $ (mkApp (← mkPropNotOp) ltExpr)
          let lam1 ← mkExpr (mkLambda `y BinderInfo.default (← mkIntType) notExpr)
          let lam2 ← mkExpr (mkLambda `x BinderInfo.default (← mkIntType) lam1)
          stackContinuity stack lam2

     | ``ite =>
          let hName ← Term.mkFreshBinderName
          forallTelescope (← inferTypeEnv e) fun xs _ => do
            let thenExpr ← mkExpr $ mkLambda hName BinderInfo.default xs[1]! xs[3]!
            let notCond ← mkExpr $ mkApp (← mkPropNotOp) xs[1]!
            let elseExpr ← mkExpr $ mkLambda hName BinderInfo.default notCond xs[4]!
            let appExpr ← mkExpr $ mkApp4 (← mkBlasterDIteOp) xs[0]! xs[1]! thenExpr elseExpr
            let lam ← mkLambdaFVars xs appExpr
            stackContinuity stack (← mkExpr lam)

     | ``dite =>
         forallTelescope (← inferTypeEnv e) fun xs _ => do
           let appExpr ← mkExpr $ mkApp4 (← mkBlasterDIteOp) xs[0]! xs[1]! xs[3]! xs[4]!
           let lam ← mkLambdaFVars xs appExpr
           stackContinuity stack (← mkExpr lam)

     | ``Decidable.decide =>
          forallTelescope (← inferTypeEnv e) fun xs _ => do
            let appExpr ← mkExpr $ mkApp (← mkBlasterDecideConst) xs[0]!
            let lam ← mkLambdaFVars xs appExpr
            stackContinuity stack (← mkExpr lam)

     | _ => return none

    @[always_inline, inline]
    isHOF (f : Name) (e : Expr) : TranslateEnvT (Option OptimizeContinuity) := do
      if (← isNotFun e) then return none
      if (← hasImplicitArgs e) then return none
      if (← isInFunApp) then
        if (← isNotFoldable e #[]) then return none
        if let some fbody ← getFunBody e then
          -- don't catch as we don't want to apply optimization on lambda
          stackContinuity stack (skipCache := true) fbody
        else return none
      else
        if (← isRecursiveFun f) then
          return (some $ Sum.inl $ .InitOpaqueRecExpr e #[] :: stack)
        if (← isNotFoldable e #[]) then return none
        -- non recursive function case
        if let some fbody ← getFunBody e then
          return (some $ Sum.inl $ .InitOptimizeExpr fbody :: stack)
        else return none

/-- Given a ctor application `C x₁ ... xₙ`,
     - When numParams(C) + numFields(C) ≤ n (i.e., fully applied Ctor)
          - return none
     - Otherwise:
         - When numParams(C) == n (i.e., only implicit arguments provided)
            - return none
         - Otherwise:
             - return `etaExpand (mkAppN f args)`
-/
def normPartialCtorApp? (f : Expr) (args : Array Expr) : TranslateEnvT (Option Expr) := do
  let Expr.const n _ := f | return none
  let ConstantInfo.ctorInfo info ← getConstEnvInfo n | return none
  if info.numParams + info.numFields ≤ args.size then return none
  if info.numParams == args.size then return none -- only implicit arguments provided
  etaExpand (mkAppN f args)

/-- Given a ctor application `C x₁ ... xₙ`,
      - try to normalize partially applied Ctor and add result on continuation stack
      - try to push ctor application within ite/match via funPropagation rule and add result on continuation stack
      - try to apply ctor normalization
         - When restart flag is set:
             - add optimized application on continuation stack
         - Otherwise:
             - proceed with stack continuity
-/
def optimizeConstApp (f : Expr) (args : Array Expr) (stack : List OptimizeStack) : TranslateEnvT OptimizeContinuity :=
  withLocalContext $ do
    if let some r ← normPartialCtorApp? f args then return Sum.inl (.InitOptimizeExpr r :: stack)
    if let some r ← funPropagation? f args then return Sum.inl (r :: stack)
    let e ← applyConstAppRules f args
    if ← isRestart then
      resetRestart
      return Sum.inl (.InitOptimizeExpr e :: stack)
    else stackContinuity stack (← mkExpr e)

  where
    applyConstAppRules (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
      match f with
      | Expr.const ``Int.negSucc _ => optimizeIntNegSucc f args
      | Expr.const ``String.mk _ => normStringValue f args
      | _ => return mkAppN f args

end Blaster.Optimize
