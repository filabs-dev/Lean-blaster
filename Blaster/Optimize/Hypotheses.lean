import Lean
import Blaster.Optimize.Lemmas
import Blaster.Optimize.Rewriting.OptimizePropNot

open Lean Meta

namespace Blaster.Optimize

-- flag Bool is set to true only when the context has been updated.

/-- Return `true` only when one of the following conditions is satisfied:
      - e := N ∧ N ≠ 0
      - 0 < e := _ ∈ hypothesisContext.hypothesisMap
-/
@[always_inline, inline]
def gtZeroNatInHyps (e : Expr) : TranslateEnvT Bool := do
 match isNatValue? e with
 | .some 0 => return false
 | .some _ => return true
 | .none   =>
     let hyps := (← get).optEnv.hypothesisContext.hypothesisMap
     let zero_nat ← mkNatLitExpr 0
     let zero_lt ← mkNatLtExpr zero_nat e
     return hyps.contains zero_lt

/-- Return `true` only when one of the following conditions is satisfied:
      - e := 0
      - 0 = e := _ ∈ hypothesisContext.hypothesisMap
-/
@[always_inline, inline]
def eqZeroNatInHyps (e : Expr) : TranslateEnvT Bool := do
 match isNatValue? e with
 | .some 0 => return true
 | .some _ => return false
 | .none   =>
     let hyps := (← get).optEnv.hypothesisContext.hypothesisMap
     let zero_nat ← mkNatLitExpr 0
     let zero_eq ← mkNatEqExpr zero_nat e
     return hyps.contains zero_eq

/-- Return `true` only when one of the following conditions is satisfied:
      - e := N ∧ N ≠ 0
      - 0 < e := _ ∈ hypothesisContext.hypothesisMap; or
      - ¬ (0 = e) := _ ∈ hypothesisContext.hypothesisMap
-/
@[always_inline, inline]
def nonZeroNatInHyps (e : Expr) : TranslateEnvT Bool := do
 match isNatValue? e with
 | .some 0 => return false
 | .some _ => return true
 | .none   =>
     let hyps := (← get).optEnv.hypothesisContext.hypothesisMap
     let zero_nat ← mkNatLitExpr 0
     let zero_lt ← mkNatLtExpr zero_nat e
     if hyps.contains zero_lt then return true
     let zero_eq ← mkNatEqExpr zero_nat e
     let not_eq_zero ← mkAppExpr (← mkPropNotOp) zero_eq
     return hyps.contains not_eq_zero

/-- Return `true` only when one of the following conditions is satisfied:
      - e := N ∧ N < 0
      - e < 0 := _ ∈ hypothesisContext.hypothesisMap
-/
@[always_inline, inline]
def ltZeroIntInHyps (e : Expr) : TranslateEnvT Bool := do
 match isIntValue? e with
 | .some (.negSucc _) => return true
 | .some _            => return false
 | .none =>
     let hyps := (← get).optEnv.hypothesisContext.hypothesisMap
     let zero_int ← mkIntLitExpr (Int.ofNat 0)
     let lt_zero ← mkIntLtExpr e zero_int
     return hyps.contains lt_zero

/-- Return `true` only when one of the following conditions is satisfied:
      - e := N ∧ N > 0
      - 0 < e := _ ∈ hypothesisContext.hypothesisMap
-/
@[always_inline, inline]
def gtZeroIntInHyps (e : Expr) : TranslateEnvT Bool := do
 match isIntValue? e with
 | .some (.ofNat 0) => return false
 | .some (.ofNat _) => return true
 | .some _          => return false
 | .none =>
     let hyps := (← get).optEnv.hypothesisContext.hypothesisMap
     let zero_int ← mkIntLitExpr (Int.ofNat 0)
     let zero_lt ← mkIntLtExpr zero_int e
     return hyps.contains zero_lt

/-- Return `true` only when one of the following conditions is satisfied:
      - e := N ∧ N ≠ 0
      - 0 < e := _ ∈ hypothesisContext.hypothesisMap; or
      - e < 0 := _ ∈ hypothesisContext.hypothesisMap; or
      - ¬ (0 = e) := _ ∈ hypothesisContext.hypothesisMap
-/
@[always_inline, inline]
def nonZeroIntInHyps (e : Expr) : TranslateEnvT Bool := do
 match isIntValue? e with
 | .some (.ofNat 0) => return false
 | .some _          => return true
 | .none =>
     let hyps := (← get).optEnv.hypothesisContext.hypothesisMap
     let zero_int ← mkIntLitExpr (Int.ofNat 0)
     let zero_lt ← mkIntLtExpr zero_int e
     if hyps.contains zero_lt then return true
     let lt_zero ← mkIntLtExpr e zero_int
     if hyps.contains lt_zero then return true
     let zero_eq ← mkIntEqExpr zero_int e
     return hyps.contains (← mkAppExpr (← mkPropNotOp) zero_eq)

/-- Return `true` only when one of the following conditions is satisfied:
      - e := N ∧ N ≥ 0
      - 0 < e := _ ∈ hypothesisContext.hypothesisMap; or
      - 0 = e := _ ∈ hypothesisContext.hypothesisMap; or
      - ¬ (e < 0) := _ ∈ hypothesisContext.hypothesisMap
-/
@[always_inline, inline]
def geqZeroIntInHyps (e : Expr) : TranslateEnvT Bool := do
 match isIntValue? e with
 | .some (.ofNat _) => return true
 | .some _          => return false
 | .none =>
     let hyps := (← get).optEnv.hypothesisContext.hypothesisMap
     let zero_int ← mkIntLitExpr (Int.ofNat 0)
     let zero_lt ← mkIntLtExpr zero_int e
     if hyps.contains zero_lt then return true
     let zero_eq ← mkIntEqExpr zero_int e
     if hyps.contains zero_eq then return true
     let lt_zero ← mkIntLtExpr e zero_int
     return hyps.contains (← mkAppExpr (← mkPropNotOp) lt_zero)

/-- Return `true` only when one of the following conditions is satisfied:
      - e := N ∧ N ≤ 0
      - e < 0 := _ ∈ hypothesisContext.hypothesisMap; or
      - 0 = e := _ ∈ hypothesisContext.hypothesisMap; or
      - ¬ (0 < e) := _ ∈ hypothesisContext.hypothesisMap
-/
@[always_inline, inline]
def leqZeroIntInHyps (e : Expr) : TranslateEnvT Bool := do
 match isIntValue? e with
 | .some (.ofNat 0) => return true
 | .some (.ofNat _) => return false
 | .some _          => return true
 | .none =>
     let hyps := (← get).optEnv.hypothesisContext.hypothesisMap
     let zero_int ← mkIntLitExpr (Int.ofNat 0)
     let lt_zero ← mkIntLtExpr e zero_int
     if hyps.contains lt_zero then return true
     let zero_eq ← mkIntEqExpr zero_int e
     if hyps.contains zero_eq then return true
     let zero_lt ← mkIntLtExpr zero_int e
     return hyps.contains (← mkAppExpr (← mkPropNotOp) zero_lt)

/-- Given `ne` the operand for `Not` expression referenced by hypothesis `h`, perform the following:
     - When `ne := false = e`
        - return `some (true = e, Blaster.true_eq_of_not_false_eq e h)`
     - When `ne := true = e`
        - return `some (false = e, Blaster.false_eq_of_not_true_eq e h)`
     - Otherwise:
        - return `none`.
-/
@[always_inline, inline]
def notBoolEq? (ne : Expr) (h : Expr) : TranslateEnvT (Option (Expr × Expr)) := do
  if let some (r, op2, boolLit) ← notEqSimp? ne then
     let proofOp ← if boolLit then mkBlasterFalseEqNotTrueEq else mkBlasterTrueEqNotFalseEq
     let proof ← mkApp2Expr proofOp op2 h
     return (r, proof)
  else return none

/-- Perform the following actions:
     Let hyps := (← get).optEnv.options.hypothesisContext
     Let hMap := hyps.hypothesisMap
      - When Type(e) = Prop:
         - let hMap' := hMap ∪ [ e := h | ¬ ∃ e := h' ∈ hMap ] ∪
                               [ e₁ := And.left e₁ e₂ h | e := e₁ ∧ e₂, ¬ ∃ e₁ := h' ∈ hMap ] ∪
                               [ e₂ := And.right e₁ e₂ h | e := e₁ ∧ e₂, ¬ ∃ e₂ := h' ∈ hMap ]

         - return (hMap' ≠ hMap, {hypothesisMap := hMap', equalityMap := default})
     Otherwise:
       - return (false, hyps)
    Note: flag isPropBody is used only for forall case
    TODO: UPDATE SPEC
-/
partial def addHypotheses
  (e : Expr) (h : Expr) (isPropBody := true) : TranslateEnvT Bool := do
  if (← isPropEnv e) && isPropBody then
    updateHypMap e h
    visit [(e, h)]
    return true
  else return false

  where
    @[always_inline, inline]
    updateHypMap (e : Expr) (fv : Expr) : TranslateEnvT Unit := do
      modifyOptEnv
       fun ⟨o1, o2, o3, o4, o5, o6, o7, o8, ⟨hypothesisMap, equalityMap⟩, o10, o11, o12, o13, o14, o15⟩ =>
           ⟨o1, o2, o3, o4, o5, o6, o7, o8, ⟨hypothesisMap.insert e fv, equalityMap⟩, o10, o11, o12, o13, o14, o15⟩

    @[always_inline, inline]
    addEqRewriteInMap (a : Expr) (b : Expr) : TranslateEnvT Unit := do
      match a, b with
      | Expr.fvar _, Expr.fvar _ => pure ()
      | Expr.lit _, _ => updateEqualityMap b a
      | _, Expr.lit _ => updateEqualityMap a b
      | Expr.fvar _, _ => updateEqualityMap a b
      | _, Expr.fvar _ => updateEqualityMap b a
      | _, _ =>
         if (← isCtorExpr a.getAppFn) then updateEqualityMap b a
         else if (← isCtorExpr b.getAppFn) then updateEqualityMap a b
         else pure ()

    @[always_inline, inline]
    addFacts (e : Expr) (fv : Expr) : TranslateEnvT Unit := do
      if let some ne := propNot? e then
       if let some (r, proof) ← notBoolEq? ne fv then
         updateHypMap r proof
      if let some (_psort, a, b) := eq? e then
        if !(isBoolCtor a) then
          addEqRewriteInMap a b

    visit (es : List (Expr × Expr)) : TranslateEnvT Unit := do
      match es with
      | [] => return ()
      | (e, fv) :: xs =>
        if let some (a, b) := e.and? then
            let proof1 ← mkApp3Expr (← mkAndLeft) a b fv
            let proof2 ← mkApp3Expr (← mkAndRight) a b fv
            updateHypMap a proof1
            updateHypMap b proof2
            visit ((a, proof1) :: (b, proof2) :: xs)
        else
          addFacts e fv
          visit xs


/-- Given `e` and hypothesis map `h` perform the following:
      - When `e := p ∈ h`:
          - return `some p`

      - When `e := ¬ (a = b) ∧ Type(a) = Int ∧ a < b := p ∈ h
          - return `some Blaster.int_not_eq_of_lt_left a b p`

      - When `e := ¬ (a = b) ∧ Type(a) = Int ∧ b < a := p ∈ h
          - return `some Blaster.int_not_eq_of_lt_right a b p`

      - When `e := ¬ (0 = a) ∧ Type(a) = Int ∧ a < 0 := p ∈ h
          - return `some Blaster.int_not_zero_eq_of_lt_zero a p`

      - When `e := ¬ (0 = a) ∧ Type(a) = Int ∧ 0 < a := p ∈ h
          - return `some Blaster.int_not_zero_eq_of_zero_lt a p`

      - When `e := ¬ (a = b) ∧ Type(a) = Nat ∧ a < b := p ∈ h
          - return `some Blaster.nat_not_eq_of_lt_left a b p`

      - When `e := ¬ (a = b) ∧ Type(a) = Nat ∧ b < a := p ∈ h
          - return `some Blaster.nat_not_eq_of_lt_right a b p`

      - When `e := ¬ (0 = a) ∧ Type(a) = Nat ∧ 0 < a := p ∈ h
          - return `some Blaster.nat_not_zero_eq_of_zero_lt a p`

      - When `e := ¬ (a < b) ∧ Type(a) = Int ∧ a = b := p ∈ h
          - return `some Blaster.int_not_lt_left_of_eq a b p`

      - When `e := ¬ (a < b) ∧ Type(a) = Int ∧ b = a := p ∈ h
          - return `some Blaster.int_not_lt_right_of_eq b a p`

      - When `e := ¬ (a < b) ∧ Type(a) = Int ∧ b < a := p ∈ h
          - return `some Blaster.int_not_lt_of_lt b a p`

      - When `e := ¬ (a < b) ∧ Type(a) = Nat ∧ a = b := p ∈ h
          - return `some Blaster.nat_not_lt_left_of_eq a b p`

      - When `e := ¬ (a < b) ∧ Type(a) = Nat ∧ b = a := p ∈ h
          - return `some Blaster.nat_not_lt_right_of_eq b a p`

      - When `e := ¬ (a < b) ∧ Type(a) = Nat ∧ b < a := p ∈ h
          - return `some Blaster.nat_not_lt_of_lt b a p`

     - When `e := 0 < a ∧ Type(a) = Nat ∧ ¬ 0 = a := p ∈ h
          - return `some Blaster.nat_zero_lt_of_not_zero_eq a p`

      - Otherwise:
          - return `none`

    Note that:
     - `a ≤ b` is normalized to `¬ (b < a)` when `Type(a) ∈ [Int, Nat]`
     - `0 = -a` is normalized to `0 = a when `Type(a) = Int`
-/
@[always_inline, inline]
def inHypMap (e : Expr) (h : HypothesisMap) : TranslateEnvT (Option Expr) := do
  if let some m := h.get? e then return some m
  if let some m ← notEqInHyp? e then return some m
  if let some m ← zeroNatLtInHyp? e then return some m
  notLtInHyp? e

  where

   /-- Perform the following:
         - When `e := 0 < a ∧ Type(a) = Nat ∧ ¬ 0 = a := p ∈ h
             - return `some Blaster.nat_zero_lt_of_not_zero_eq a p`
         - Otherwise:
             - return `none`
   -/
   @[always_inline, inline]
   zeroNatLtInHyp? (e : Expr) : TranslateEnvT (Option Expr) := do
     let some (Expr.const ``Nat _, _inst, op1, op2) := lt? e | return none
     match isNatValue? op1 with
     | some 0 =>
          if let some p := h.get? (← mkAppExpr (← mkPropNotOp) (← mkNatEqExpr op1 op2))
          then mkApp2Expr (← mkNat_zero_lt_of_not_zero_eq) op2 p
          else return none
     | _ => return none

   /-- Perform the following:
        - When `e := ¬ (a = b) ∧ Type(a) = Int ∧ a < b := p ∈ h
           - return `some Blaster.int_not_eq_of_lt_left a b p`

        - When `e := ¬ (a = b) ∧ Type(a) = Int ∧ b < a := p ∈ h
            - return `some Blaster.int_not_eq_of_lt_right a b p`

       - When `e := ¬ (0 = a) ∧ Type(a) = Int ∧ a < 0 := p ∈ h
           - return `some Blaster.int_not_zero_eq_of_lt_zero a p`

       - When `e := ¬ (0 = a) ∧ Type(a) = Int ∧ 0 < a := p ∈ h
           - return `some Blaster.int_not_zero_eq_of_zero_lt a p`

        - When `e := ¬ (a = b) ∧ Type(a) = Nat ∧ a < b := p ∈ h
           - return `some Blaster.nat_not_eq_of_lt_left a b p`

        - When `e := ¬ (a = b) ∧ Type(a) = Nat ∧ b < a := p ∈ h
           - return `some Blaster.nat_not_eq_of_lt_right a b p`

        - When `e := ¬ (0 = a) ∧ Type(a) = Nat ∧ 0 < a := p ∈ h
           - return `some Blaster.nat_not_zero_eq_of_zero_lt a p`


        - Otherwise:
            - return `none`
   -/
   @[always_inline, inline]
   notEqInHyp? (e : Expr) : TranslateEnvT (Option Expr) := do
    let some ne := propNot? e | return none
    let some (sort, op1, op2) := eq? ne | return none
    match sort with
    | Expr.const ``Nat _ =>
        if let some p := h.get? (← mkNatLtExpr op1 op2)
        then mkApp3Expr (← mkNat_not_eq_of_lt_left) op1 op2 p
        else if let some p := h.get? (← mkNatLtExpr op2 op1)
        then mkApp3Expr (← mkNat_not_eq_of_lt_right) op1 op2 p
        else match isNatValue? op1 with
             | some 0 =>
                if let some p := h.get? (← mkNatLtExpr op1 op2)
                then mkApp2Expr (← mkNat_not_zero_eq_of_zero_lt) op2 p
                else return none
             | _ => return none

    | Expr.const ``Int _ =>
        if let some p := h.get? (← mkIntLtExpr op1 op2)
        then mkApp3Expr (← mkInt_not_eq_of_lt_left) op1 op2 p
        else if let some p := h.get? (← mkIntLtExpr op2 op1)
        then mkApp3Expr (← mkInt_not_eq_of_lt_right) op1 op2 p
        else match isIntValue? op1 with
             | some 0 =>
                if let some p := h.get? (← mkIntLtExpr op2 op1)
                then mkApp2Expr (← mkInt_not_zero_eq_of_lt_zero) op2 p
                else if let some p := h.get? (← mkIntLtExpr op1 op2)
                then mkApp2Expr (← mkInt_not_zero_eq_of_zero_lt) op2 p
                else return none
             | _ => return none
    | _ => return none

   /-- Perform the following:
        - When `e := ¬ (a < b) ∧ Type(a) = Int ∧ a = b := p ∈ h
            - return `some Blaster.int_not_lt_left_of_eq a b p`

        - When `e := ¬ (a < b) ∧ Type(a) = Int ∧ b = a := p ∈ h
            - return `some Blaster.int_not_lt_right_of_eq b a p`

        - When `e := ¬ (a < b) ∧ Type(a) = Int ∧ b < a := p ∈ h
            - return `some Blaster.int_not_lt_of_lt b a p`

        - When `e := ¬ (a < b) ∧ Type(a) = Nat ∧ a = b := p ∈ h
            - return `some Blaster.nat_not_lt_left_of_eq a b p`

        - When `e := ¬ (a < b) ∧ Type(a) = Nat ∧ b = a := p ∈ h
            - return `some Blaster.nat_not_lt_right_of_eq b a p`

        - When `e := ¬ (a < b) ∧ Type(a) = Nat ∧ b < a := p ∈ h
            - return `some Blaster.nat_not_lt_of_lt b a p`

        - Otherwise:
            - return `none`
   -/
   notLtInHyp? (e : Expr) : TranslateEnvT (Option Expr) := do
     let some ne := propNot? e | return none
     let some (sort, _inst, op1, op2) := lt? ne | return none
     match sort with
     | Expr.const ``Nat _ =>
          let (op1', op2') ← reorderEq #[op1, op2]
          if let some p := h.get? (← mkNatEqExpr op1' op2') then
            if exprEq op1 op1'
            then mkApp3Expr (← mkNat_not_lt_left_of_eq) op1 op2 p
            else mkApp3Expr (← mkNat_not_lt_right_of_eq) op2 op1 p
          else if let some p := h.get? (← mkNatLtExpr op2 op1)
          then mkApp3Expr (← mkNat_not_lt_of_lt) op2 op1 p
          else return none

     | Expr.const ``Int _ =>
          let (op1', op2') ← reorderEq #[op1, op2]
          if let some p := h.get? (← mkIntEqExpr op1' op2') then
            if exprEq op1 op1'
            then mkApp3Expr (← mkInt_not_lt_left_of_eq) op1 op2 p
            else mkApp3Expr (← mkInt_not_lt_right_of_eq) op2 op1 p
          else if let some p := h.get? (← mkIntLtExpr op2 op1)
          then mkApp3Expr (← mkInt_not_lt_of_lt) op2 op1 p
          else return none
     | _ => return none

/-- Given `e` and hypothesis map `h` perform the following:
     - When `some p := inHypMap (← optimizeNot (¬ e)) h`
       - return `some p`
-/
@[always_inline, inline]
def notInHypMap (e : Expr) (h : HypothesisMap) : TranslateEnvT (Option Expr) := do
  let not_e ← optimizeNot (← mkPropNotOp) (cacheResult := false) #[e]
  inHypMap not_e h

end Blaster.Optimize
