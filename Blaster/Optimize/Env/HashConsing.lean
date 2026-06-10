import Lean
import Blaster.Optimize.Env.ExprBuilder

open Lean Meta Blaster.Data.HashSet

namespace Blaster.Optimize


inductive HashConsStack where
  | WaitAppFun (e a : Expr)
  | WaitAppArg (e f : Expr)
  | WaitForallType (e b : Expr)
  | WaitForallBody (e t : Expr)
  | WaitLambdaType (e b : Expr)
  | WaitLambdaBody (e t : Expr)
  | WaitLetType (e v b : Expr)
  | WaitLetValue (e t b : Expr)
  | WaitLetBody (e t v : Expr)
  | WaitMData (e : Expr)
  | WaitProjExpr (e : Expr)
deriving Repr

@[always_inline, inline]
def saveHashCons (old : Expr) (new : Expr) : TranslateEnvT Expr := do
  if exprEq old new then
    updateHashConsCache old
    return old
  else return new


private unsafe def hashconsAux (entry : Sum Expr Expr) (stk : Array HashConsStack) : TranslateEnvT Expr := do
  match entry with
  | Sum.inr r =>
      if stk.usize > 0 then
        let topIdx := stk.usize - 1
        let next := stk.uget topIdx lcProof
        match next with
        | .WaitAppFun e a =>
             let stk := stk.uset topIdx (.WaitAppArg e r) lcProof
             hashconsAux (Sum.inl a) stk
        | .WaitAppArg e f =>
             let r' ← saveHashCons e (← e.updateAppExpr! f r)
             hashconsAux (Sum.inr r') stk.pop
        | .WaitForallType e b =>
             let stk := stk.uset topIdx (.WaitForallBody e r) lcProof
             hashconsAux (Sum.inl b) stk
        | .WaitForallBody e t =>
             let r' ← saveHashCons e (← e.updateForallExpr! t r)
             hashconsAux (Sum.inr r') stk.pop
        | .WaitLambdaType e b =>
             let stk := stk.uset topIdx (.WaitLambdaBody e r) lcProof
             hashconsAux (Sum.inl b) stk
        | .WaitLambdaBody e t =>
             let r' ← saveHashCons e (← e.updateLambdaExpr! t r)
             hashconsAux (Sum.inr r') stk.pop
        | .WaitLetType e v b =>
             let stk := stk.uset topIdx (.WaitLetValue e r b) lcProof
             hashconsAux (Sum.inl v) stk
        | .WaitLetValue e t b =>
             let stk := stk.uset topIdx (.WaitLetBody e t r) lcProof
             hashconsAux (Sum.inl b) stk
        | .WaitLetBody e t v =>
             let r' ← saveHashCons e (← e.updateLetExpr! t v r)
             hashconsAux (Sum.inr r') stk.pop
        | .WaitMData e =>
             let r' ← saveHashCons e (← e.updateMDataExpr! r)
             hashconsAux (Sum.inr r') stk.pop
        | .WaitProjExpr e =>
             let r' ← saveHashCons e (← e.updateProjExpr! r)
             hashconsAux (Sum.inr r') stk.pop
      else return r
  | Sum.inl e =>
       match (← get).optEnv.hashConsCache.get? e with
       | some r => hashconsAux (Sum.inr r.expr) stk
       | none =>
          match e with
          | .bvar .. | .mvar .. | .const .. | .fvar .. | .sort .. | .lit .. =>
              updateHashConsCache e
              hashconsAux (Sum.inr e) stk
          | .app f a =>
               let stk := stk.push (.WaitAppFun e a)
               hashconsAux (Sum.inl f) stk
          | .letE _ t v b _ =>
               let stk := stk.push (.WaitLetType e v b)
               hashconsAux (Sum.inl t) stk
          | .forallE _ t b _ =>
               let stk := stk.push (.WaitForallType e b)
               hashconsAux (Sum.inl t) stk
          | .lam _ t b _ =>
               let stk := stk.push (.WaitLambdaType e b)
               hashconsAux (Sum.inl t) stk
          | .mdata _ b =>
               let stk := stk.push (.WaitMData e)
               hashconsAux (Sum.inl b) stk
          | .proj _ _ b =>
               let stk := stk.push (.WaitProjExpr e)
               hashconsAux (Sum.inl b) stk

/-- Apply hashconsing on an expression. -/
@[always_inline, inline]
def hashcons (e : Expr) : TranslateEnvT Expr :=
  unsafe hashconsAux (Sum.inl e) (Array.emptyWithCapacity e.approxDepth.toNat)

/-- Same as the default inferType in the Lean codebase but perform hashconsing and cache the result. -/
@[always_inline, inline]
def inferTypeEnv (e : Expr) : TranslateEnvT Expr := do
  match (← get).optEnv.memCache.inferTypeCache.get? e with
  | some t => return t
  | none =>
       let t ← withLocalContext $ do
           let t ← inferType e
           if t.hasMVar then instantiateMVars t else pure t
       let t ← hashcons t
       updateInferTypeCache e t
       return t

@[always_inline, inline]
def getMVarAssignment! (mvar : Expr) : TranslateEnvT Expr := do
 match ← getExprMVarAssignment? mvar.mvarId! with
 | some v => hashcons v
 | none => throwEnvError "getMVarAssignment!: assignment expected for meta variable {reprStr mvar} !!!"

@[always_inline, inline]
def getMVarValue (mvar : Expr) : TranslateEnvT Expr := do
  match (← get).optEnv.mAssignments.get? mvar with
  | some v => return v -- expr in mAssignments already hashcons
  | none => getMVarAssignment! mvar

@[always_inline, inline]
def getEnvMVarValue! (mvar : Expr) (mAssignments : MVarAssignments) : Expr :=
  match mAssignments.get? mvar with
  | some v => v -- expr in mAssignments already hashcons
  | none => panic! "getEnvMVarValue!: assignment expected for meta variable {reprStr mvar} !!!"

@[always_inline, inline]
def getEnvMVarValue' (mvar : Expr) (mAssignments : MVarAssignments) : Expr :=
  match mAssignments.get? mvar with
  | some v => v -- expr in mAssignments already hashcons
  | none => mvar

end Blaster.Optimize
