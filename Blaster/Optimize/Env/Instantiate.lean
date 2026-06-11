import Lean
import Blaster.Optimize.Env.HashConsing

open Lean Meta Blaster.Data.HashMap

namespace Blaster.Optimize

abbrev InstantiateEnvT := StateRefT (HashMap (PtrExpr × USize) Expr) TranslateEnvT

inductive InstantiateStack where
  | WaitAppFun (e a : Expr) (offset : USize)
  | WaitAppArg (e f : Expr) (offset : USize)
  | WaitForallType (e b : Expr) (offset : USize)
  | WaitForallBody (e t : Expr) (offset : USize)
  | WaitLambdaType (e b : Expr) (offset : USize)
  | WaitLambdaBody (e t : Expr) (offset : USize)
  | WaitLetType (e v b : Expr) (offset : USize)
  | WaitLetValue (e t b : Expr) (offset : USize)
  | WaitLetBody (e t v : Expr) (offset : USize)
  | WaitMData (e : Expr) (offset : USize)
  | WaitProjExpr (e : Expr) (offset : USize)
deriving Repr

@[always_inline, inline]
def saveInstantiate (key : PtrExpr × USize) (r : Expr) : InstantiateEnvT Expr := do
  modify fun cache => cache.insert key r
  return r

private unsafe def instantiateSharedRevRangeAux (e : Expr) (offset s n : USize) (subst : Array Expr) : InstantiateEnvT Expr := do
 let rec go (entry : Sum Expr Expr) (offset : USize) (stk : Array InstantiateStack) : InstantiateEnvT Expr := do
  match entry with
  | Sum.inr r =>
      if stk.usize > 0 then
        let topIdx := stk.usize - 1
        let next := stk.uget topIdx lcProof
        match next with
        | .WaitAppFun e a offset' =>
             let stk := stk.uset topIdx (.WaitAppArg e r offset') lcProof
             go (Sum.inl a) offset' stk
        | .WaitAppArg e f offset' =>
             let r' ← saveInstantiate ⟨e, offset'⟩ (← e.updateAppExpr! f r)
             go (Sum.inr r') offset stk.pop
        | .WaitForallType e b offset' =>
             let stk := stk.uset topIdx (.WaitForallBody e r offset') lcProof
             go (Sum.inl b) (offset' + 1) stk
        | .WaitForallBody e t offset' =>
             let r' ← saveInstantiate ⟨e, offset'⟩ (← e.updateForallExpr! t r)
             go (Sum.inr r') offset stk.pop
        | .WaitLambdaType e b offset' =>
             let stk := stk.uset topIdx (.WaitLambdaBody e r offset') lcProof
             go (Sum.inl b) (offset' + 1) stk
        | .WaitLambdaBody e t offset' =>
             let r' ← saveInstantiate ⟨e, offset'⟩ (← e.updateLambdaExpr! t r)
             go (Sum.inr r') offset stk.pop
        | .WaitLetType e v b offset' =>
             let stk := stk.uset topIdx (.WaitLetValue e r b offset') lcProof
             go (Sum.inl v) offset' stk
        | .WaitLetValue e t b offset' =>
             let stk := stk.uset topIdx (.WaitLetBody e t r offset') lcProof
             go (Sum.inl b) (offset' + 1) stk
        | .WaitLetBody e t v offset' =>
             let r' ← saveInstantiate ⟨e, offset'⟩ (← e.updateLetExpr! t v r)
             go (Sum.inr r') offset stk.pop
        | .WaitMData e offset' =>
             let r' ← saveInstantiate ⟨e, offset'⟩ (← e.updateMDataExpr! r)
             go (Sum.inr r') offset stk.pop
        | .WaitProjExpr e offset' =>
             let r' ← saveInstantiate ⟨e, offset'⟩ (← e.updateProjExpr! r)
             go (Sum.inr r') offset stk.pop
      else return r
  | Sum.inl e =>
      let s' := s + offset
      if s'.toNat >= e.looseBVarRange
      then go (Sum.inr e) offset stk
      else
        let key := ⟨e, offset⟩
        match (← get).get? key with
        | some r => go (Sum.inr r) offset stk
        | none =>
           match e with
           | .bvar idx =>
               let idx' := idx.toUSize
               if idx' >= s' then
                 if idx' < offset + n then
                    let r' := subst.uget (n - (idx' - offset) - 1) lcProof
                    go (Sum.inr (← saveInstantiate key r')) offset stk
                 else
                   let r' ← mkBVarExpr (idx - n.toNat)
                   go (Sum.inr (← saveInstantiate key r')) offset stk
               else go (Sum.inr (← saveInstantiate key e)) offset stk
           | .app f a =>
                let stk := stk.push (.WaitAppFun e a offset)
                go (Sum.inl f) offset stk
           | .letE _ t v b _ =>
                let stk := stk.push (.WaitLetType e v b offset)
                go (Sum.inl t) offset stk
           | .forallE _ t b _ =>
                let stk := stk.push (.WaitForallType e b offset)
                go (Sum.inl t) offset stk
           | .lam _ t b _ =>
                let stk := stk.push (.WaitLambdaType e b offset)
                go (Sum.inl t) offset stk
           | .mdata _ b =>
                let stk := stk.push (.WaitMData e offset)
                go (Sum.inl b) offset stk
           | .proj _ _ b =>
                let stk := stk.push (.WaitProjExpr e offset)
                go (Sum.inl b) offset stk
           | _ => unreachable! -- const/fvar/mvar/sort/lit are unreachable
 go (Sum.inl e) offset (Array.emptyWithCapacity e.approxDepth.toNat)

/--
Similar to `Lean.Expr.instantiateRevRange` but assume the input is maximally shared and ensure
that the result is also maximally shared.
Assume `beginIdx ≤ endIdx` and `endIdx ≤ subst.size`
-/
def instantiateSharedRevRange (e : Expr) (beginIdx endIdx : Nat) (subst : Array Expr) : TranslateEnvT Expr :=
  if _ : beginIdx > endIdx then unreachable! else
  if _ : endIdx > subst.size then unreachable! else
  let s := beginIdx.toUSize
  let n := endIdx.toUSize - s
  unsafe instantiateSharedRevRangeAux e 0 s n subst |>.run' (HashMap.emptyWithCapacity e.approxDepth.toNat)


@[always_inline, inline]
def instantiateShared1 (e : Expr) (subst : Expr) : TranslateEnvT Expr := do
  if e.hasLooseBVars then instantiateSharedRevRange e 0 1 #[subst] else return e


/-- Given a fun body `λ α₀ → ... λ αₙ → body` and `params` the implicit parameters info
    for the corresponding function, perform the following actions:
      - let A := [α₀, ..., αₙ]
      - let B := [ A[i] | i ∈ [0..n] ∧ ¬ params[i].isInstance ]
      - let S := [ A[i] | i ∈ [0..n] ∧ params[i].isInstance ]
      - let R := [ params[i].effectiveArg | i ∈ [0..n] ∧ params[i].isInstance ]
      - let β₀, .., βₘ = B
      - return `λ β₀ → ... λ βₘ → body [S[0]/R[0]] ... [S[k]/R[k]]` with k = S.size-1

    Assume that params.size ≤ n
    Assume that inputs are maximally shared and ensure that the result is also maximally shared.
    TODO: change function to pure tail rec call using stack-based approach
-/
partial def specializeLambda (fbody : Expr) (params : ImplicitParameters) : TranslateEnvT Expr :=
  let rec visit (idx : Nat) (stop : Nat) (e : Expr) : TranslateEnvT Expr := do
    if idx ≥ stop then return e
    else
      match e with
      | Expr.lam _ t b _ =>
         let p := params[idx]!
         if !p.isInstance
         then e.updateLambdaExpr! t (← visit (idx + 1) stop b)
         else visit (idx + 1) stop (← instantiateShared1 b p.effectiveArg)
      | _ => return e
  visit 0 params.size fbody

/-- Given `e` of the form `∀ (a₁ : A₁) ... (aₙ : Aₙ), B[a₁, ..., aₙ]`
    and `p₁ : A₁, ... pₘ : Aₙ`, return `B[p₁, ..., pₘ]`.
    Assume that inputs are maximally shared
    Guarantee that result is also maximally shared

-/
partial def betaForAll (e : Expr) (args : Array Expr) : TranslateEnvT Expr :=
  let finish (e : Expr) (i : Nat) : TranslateEnvT Expr :=
    if !e.hasLooseBVars then return e
    else instantiateSharedRevRange e 0 i args
  let rec visit (i : Nat) (e : Expr) : TranslateEnvT Expr := do
    if i < args.size then
       match e with
       | Expr.forallE _ _ b _ => visit (i + 1) b
       | _ => finish e i
    else finish e i
  visit 0 e


@[always_inline, inline]
def betaLambdaSharedRange (e : Expr) (beginIdx : Nat) (endIdx : Nat) (args : Array Expr) : TranslateEnvT Expr :=
  let finish (e : Expr) (i : Nat) : TranslateEnvT Expr :=
    if !e.hasLooseBVars then return e
    else instantiateSharedRevRange e 0 i args
  let rec visit (e : Expr) (i : Nat) : TranslateEnvT Expr := do
    if i < endIdx then
      match e with
      | .lam _ _ b _ => visit b (i + 1)
      | _ => mkAppRangeExpr (← finish e i) i endIdx args
    else finish e i
  if args.isEmpty then return e
  else visit e beginIdx

@[always_inline, inline]
def betaLambdaShared (e : Expr) (args : Array Expr) : TranslateEnvT Expr :=
  betaLambdaSharedRange e 0 args.size args

/-- `(fun x => e) a` ==> `e[x/a]`. -/
def headBetaShared (e : Expr) : TranslateEnvT Expr :=
  let f := e.getAppFn'
  if f.isLambda then betaLambdaShared f e.getAppArgs else return e

partial def generalizeLambda (e : Expr) (args : Array Expr) : TranslateEnvT (Expr × Array Expr) := do
  let types : IO.Ref (Array Expr) := ← IO.mkRef (Array.emptyWithCapacity e.approxDepth.toNat)
  let rec visit (idx : Nat) (stop : Nat) (e : Expr) : TranslateEnvT Expr := do
    if idx ≥ stop then return e
    else
      match e with
      | Expr.lam _n t b bi =>
         if bi.isExplicit then
           types.modify (fun acc => acc.push t)
           -- let (b', types) ← visit (idx + 1) stop b
           e.updateLambdaExpr! t (← visit (idx + 1) stop b)
         else visit (idx + 1) stop (← instantiateShared1 b args[idx]!)
      | _ => return e
  let e ← visit 0 args.size e
  return (e, ← types.get)

end Blaster.Optimize
