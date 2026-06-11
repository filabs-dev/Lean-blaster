import Lean
import Blaster.Optimize.Env.HashConsing

open Lean Meta Blaster.Data.HashMap

namespace Blaster.Optimize


abbrev InitMVarsEnvT := StateRefT (HashMap PtrExpr Expr) TranslateEnvT

@[always_inline, inline]
def saveInitMVar (a : PtrExpr) (b : Expr) : InitMVarsEnvT Expr := do
  modify fun cache => cache.insert a b|>.insert b b
  return b

private unsafe def instantiateSharedMVarsAux (entry : Sum Expr Expr) (stk : Array HashConsStack) : InitMVarsEnvT Expr := do
  match entry with
  | Sum.inr r =>
      if stk.usize > 0 then
        let topIdx := stk.usize - 1
        let next := stk.uget topIdx lcProof
        match next with
        | .WaitAppFun e a =>
             let stk := stk.uset topIdx (.WaitAppArg e r) lcProof
             instantiateSharedMVarsAux (Sum.inl a) stk
        | .WaitAppArg e f => instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e (← e.updateAppExpr! f r))) stk.pop
        | .WaitForallType e b =>
             let stk := stk.uset topIdx (.WaitForallBody e r) lcProof
             instantiateSharedMVarsAux (Sum.inl b) stk
        | .WaitForallBody e t => instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e (← e.updateForallExpr! t r))) stk.pop
        | .WaitLambdaType e b =>
             let stk := stk.uset topIdx (.WaitLambdaBody e r) lcProof
             instantiateSharedMVarsAux (Sum.inl b) stk
        | .WaitLambdaBody e t => instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e (← e.updateLambdaExpr! t r))) stk.pop
        | .WaitLetType e v b =>
             let stk := stk.uset topIdx (.WaitLetValue e r b) lcProof
             instantiateSharedMVarsAux (Sum.inl v) stk
        | .WaitLetValue e t b =>
             let stk := stk.uset topIdx (.WaitLetBody e t r) lcProof
             instantiateSharedMVarsAux (Sum.inl b) stk
        | .WaitLetBody e t v => instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e (← e.updateLetExpr! t v r))) stk.pop
        | .WaitMData e => instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e (← e.updateMDataExpr! r))) stk.pop
        | .WaitProjExpr e => instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e (← e.updateProjExpr! r))) stk.pop
      else return r
  | Sum.inl e =>
      match (← get).get? e with
      | some r => instantiateSharedMVarsAux (Sum.inr r) stk
      | none =>
          if e.hasExprMVar then
           match e with
           | .mvar _ =>
                let r ← getMVarValue e
                if r.hasMVar
                then instantiateSharedMVarsAux (Sum.inl r) stk
                else instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e r)) stk
           | .bvar .. | .const .. | .fvar .. | .sort .. | .lit .. =>
                instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e e)) stk
           | .app f a =>
                let stk := stk.push (.WaitAppFun e a)
                instantiateSharedMVarsAux (Sum.inl f) stk
           | .letE _ t v b _ =>
                let stk := stk.push (.WaitLetType e v b)
                instantiateSharedMVarsAux (Sum.inl t) stk
           | .forallE _ t b _ =>
                let stk := stk.push (.WaitForallType e b)
                instantiateSharedMVarsAux (Sum.inl t) stk
           | .lam _ t b _ =>
                let stk := stk.push (.WaitLambdaType e b)
                instantiateSharedMVarsAux (Sum.inl t) stk
           | .mdata _ b =>
                let stk := stk.push (.WaitMData e)
                instantiateSharedMVarsAux (Sum.inl b) stk
           | .proj _ _ b =>
                let stk := stk.push (.WaitProjExpr e)
                instantiateSharedMVarsAux (Sum.inl b) stk
          else instantiateSharedMVarsAux (Sum.inr (← saveInitMVar e e)) stk


/-- Instantiate MVars will guaranteeing maximum sharing.
    Assume that inputs are maximally shared.
-/
@[always_inline, inline]
def instantiateSharedMVars (e : Expr) : TranslateEnvT Expr :=
  unsafe instantiateSharedMVarsAux (Sum.inl e) (Array.emptyWithCapacity e.approxDepth.toNat) |>.run'
         (HashMap.emptyWithCapacity e.approxDepth.toNat)

end Blaster.Optimize
