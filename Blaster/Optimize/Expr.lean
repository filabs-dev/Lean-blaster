import Lean
import Blaster.Optimize.Decidable

open Lean Meta Declaration

namespace Blaster.Optimize


/-- Physically equivalence for Expr. -/
@[inline] def exprEq (op1 : Expr) (op2 : Expr) : Bool :=
  unsafe ptrEq op1 op2

structure PtrExpr where
 expr : Lean.Expr
deriving Repr

abbrev hashPtrExpr (e : PtrExpr) : UInt64 :=
  unsafe (ptrAddrUnsafe e.expr >>> 3).toUInt64

instance : BEq PtrExpr where
  beq e1 e2 := exprEq e1.expr e2.expr

instance : Hashable PtrExpr where
  hash e := hashPtrExpr e

instance : Coe Expr PtrExpr where
 coe e := ⟨e⟩

structure SharedExpr where
  expr : Expr

private def hashChild (e : Expr) : UInt64 :=
  match e with
  | .bvar .. | .mvar .. | .const .. | .fvar .. | .sort .. | .lit .. =>
    hash e
  | .app .. | .letE .. | .forallE .. | .lam .. | .mdata .. | .proj .. =>
    hashPtrExpr e

private def sharedHash (e : Expr) : UInt64 :=
  match e with
  | .bvar .. | .mvar .. | .const .. | .fvar .. | .sort .. | .lit .. =>
    hash e
  | .app f a => mixHash (hashChild f) (hashChild a)
  | .letE _ _ v b _ => mixHash (hashChild v) (hashChild b)
  | .forallE _ d b _ | .lam _ d b _ => mixHash (hashChild d) (hashChild b)
  | .mdata _ b => mixHash 13 (hashChild b)
  | .proj n i b => mixHash (mixHash (hash n) (hash i)) (hashChild b)

private def sharedEq (e1 e2 : Expr) : Bool :=
  if exprEq e1 e2 then true
  else
    match e1 with
    | .bvar .. | .mvar .. | .const .. | .fvar .. | .sort .. | .lit .. => e1 == e2
    | .app f1 a1 =>
         if let .app f2 a2 := e2
         then exprEq f1 f2 && exprEq a1 a2
         else false
    | .letE _ _ v1 b1 _ =>
         if let .letE _ _ v2 b2 _ := e2
         then exprEq v1 v2 && exprEq b1 b2
         else false
    | .forallE _ d1 b1 _ =>
         if let .forallE _ d2 b2 _ := e2
         then exprEq d1 d2 && exprEq b1 b2
         else false
    | .lam _ d1 b1 _ =>
         if let .lam _ d2 b2 _ := e2
         then exprEq d1 d2 && exprEq b1 b2
         else false
    | .mdata d1 b1 =>
         if let .mdata d2 b2 := e2
         then exprEq b1 b2 && d1 == d2
         else false
    | .proj n1 i1 b1 =>
         if let .proj n2 i2 b2 := e2
         then n1 == n2 && i1 == i2 && exprEq b1 b2
         else false

instance : Hashable SharedExpr where
  hash e := sharedHash e.expr

instance : BEq SharedExpr where
  beq e1 e2 := sharedEq e1.expr e2.expr

instance : Coe Expr SharedExpr where
 coe e := ⟨e⟩

/-- Physically equivalence for Name. -/
@[inline] def nameEq (n1 : Name) (n2 : Name) : Bool :=
  unsafe ptrEq n1 n2


def getAppFnWithArgsAux : Expr → Array Expr → Nat → (Expr × Array Expr)
  | Expr.app f a, as, i => getAppFnWithArgsAux f (as.set! i a) (i-1)
  | f,       as, _ => (f, as)

/-- Return a function and its arguments -/
@[always_inline, inline] def getAppFnWithArgs (e : Expr) : (Expr × Array Expr) :=
  let dummy := mkSort levelZero
  let nargs := e.getAppNumArgs
  getAppFnWithArgsAux e (Array.replicate nargs dummy) (nargs-1)

/--
`mkAppNWithSetAt f #[a₀, ..., aₙ] i e` constructs the application `f a₀ a₁ aᵢ₋₁ e ... aₙ`.
-/
@[always_inline, inline]
def mkAppNWithSetAt (f : Expr) (args : Array Expr) (idx : Nat) (e : Expr) : Expr :=
  (args.foldl (λ (acc, i) a => if i == idx then (mkApp acc e, (i + 1)) else (mkApp acc a, (i + 1))) (f, 0)).1

@[always_inline, inline]
def instantiate1' (e : Expr) (subst : Expr) : Expr :=
  if e.hasLooseBVars then e.instantiate1 subst else e


/-- Return `true` if e contains free / bounded variables. -/
@[always_inline, inline]
def hasVars (e : Expr) : Bool := e.hasFVar || e.hasLooseBVars

structure stkEntry where
  prev : Expr
  next : Expr
 deriving Inhabited

/-- Return true iff `e` contains a free variable `v`. -/
@[always_inline, inline] unsafe def containsFVarImp (e : Expr) (v : FVarId) : Bool :=
  let rec visit (e : Expr) (stk : Array stkEntry) (cache : Std.HashSet Expr) :=
    let skipToNext (xs : Array stkEntry) (cache : Std.HashSet Expr) : Bool :=
      if xs.usize > 0 then
        let topIdx := xs.usize - 1
        let res := xs.uget topIdx lcProof
        let xs := xs.pop
        let cache := cache.insert res.prev
        visit res.next xs cache
      else false
    let continuity (xs : Array stkEntry) (cache : Std.HashSet Expr) : Bool :=
      if xs.usize > 0 then
        let topIdx := xs.usize - 1
        let res := xs.uget topIdx lcProof
        let xs := xs.pop
        if ptrEq res.prev res.next then
          skipToNext xs cache
        else
          let cache := cache.insert res.prev
          visit res.next xs cache
      else false
    if cache.contains e then
      continuity stk cache
    else
      if !e.hasFVar then
        continuity stk cache
      else
        match e with
        | Expr.forallE _ d b _
        | Expr.lam _ d b _
        | Expr.app d b =>
            let stk := stk.push ⟨d, b⟩
            let stk := stk.push ⟨e, e⟩
            visit d stk cache
        | Expr.letE _ t v b _ =>
            let stk := stk.push ⟨v, b⟩
            let stk := stk.push ⟨t, v⟩
            let stk := stk.push ⟨e, e⟩
            visit t stk cache
        | Expr.mdata _ n
        | Expr.proj _ _ n =>
            let stk := stk.push ⟨e, e⟩
            visit n stk cache
        | Expr.fvar fvarId =>
            if fvarId == v then true
            else continuity stk cache
        | _ => continuity stk cache
  visit e (Array.emptyWithCapacity e.approxDepth.toNat) (Std.HashSet.emptyWithCapacity)

@[implemented_by containsFVarImp]
def containsFVar (e : Expr) (v : FVarId) : Bool := e.containsFVar v

/-- Return `true` if `v` occurs at least once in `e`. -/
@[always_inline, inline]
def fVarInExpr (v : FVarId) (e : Expr) : Bool :=
 if e.hasFVar
 then containsFVar e v
 else false


/-- Return `true` only when the given expression is a `.sort u` such that `u ≠ .zero`. -/
def isTypeUniverse : Expr → Bool
| Expr.sort u => u != .zero
| _ => false

/-- Return the body in a sequence of forall / lambda. -/
def getForallLambdaBody (e : Expr) : Expr :=
 match e with
 | Expr.lam _ _ b _ => getForallLambdaBody b
 | Expr.forallE _ _ b .. => getForallLambdaBody b
 | _ => e

/-- If the `e` is a sequence of lambda `fun x₁ => fun x₂ => ... fun xₙ => b`,
    return `b`. Otherwise return `e`.
-/
def getLambdaBody (e : Expr) : Expr :=
 match e with
 | Expr.lam _ _ b _ => getLambdaBody b
 | _ => e

/-- Determine if `e` is a boolean `not` expression and return its corresponding argument.
    Otherwise return `none`.
-/
@[always_inline, inline] def boolNot? (e: Expr) : Option Expr :=
  match e with
  | Expr.app (Expr.const ``not _) n => some n
  | _ => none

/-- Determine if `e` is a boolean `and` expression and return its corresponding argument.
    Otherwise return `none`.
-/
@[always_inline, inline] def boolAnd? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``and _) op1) op2 => some (op1, op2)
  | _ => none

/-- Determine if `e` is a boolean `or` expression and return its corresponding argument.
    Otherwise return `none`.
-/
@[always_inline, inline] def boolOr? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``or _) op1) op2 => some (op1, op2)
  | _ => none


/-- Determine if `e` is a `Bool` literal expression b and return `some b`.
    Otherwise `none`
-/
@[always_inline, inline]
def isBoolValue? (e : Expr) : Option Bool :=
 match e with
 | Expr.const ``true _ => some true
 | Expr.const ``false _ => some false
 | _ => none

/-- Return `true` only when `e` is a `Bool` literal`.
    Otherwise `false`
-/
def isBoolCtor (e : Expr) : Bool :=
 match e with
 | Expr.const ``true _
 | Expr.const ``false _ => true
 | _ => false

/-- Determine if `e` is an boolean `==` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def beq? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``BEq.beq _) psort) pdecide) e1) e2 =>
      some (psort, pdecide, e1, e2)
  | _ => none


/-- Determine if `e` is an `Eq` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def eq? (e : Expr) : Option (Expr × Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.app (Expr.const ``Eq _) psort) e1) e2 =>
      some (psort, e1, e2)
  | _ => none


/-- Determine if `e` is an `LE.le` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def le? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``LE.le _) psort) pinst) e1) e2 =>
      some (psort, pinst, e1, e2)
  | _ => none

/-- Determine if `e` is an `LT.lt` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def lt? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``LT.lt _) psort) pinst) e1) e2 =>
      some (psort, pinst, e1, e2)
  | _ => none


/-- Determine if `e` is an `Not` expression and return its corresponding argument.
    Otherwise return `none`.
-/
@[always_inline, inline] def propNot? (e : Expr) : Option Expr :=
  match e with
  | Expr.app (Expr.const ``Not _) n => some n
  | _ => none


/-- Determine if `e` is an `And` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def propAnd? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``And _) op1) op2 => some (op1, op2)
  | _ => none

/-- Determine if `e` is an `Or` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def propOr? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Or _) op1) op2 => some (op1, op2)
  | _ => none

/-- Return `true` when `e1 := ¬ ne ∧ ne =ₚₜᵣ e2`. Otherwise `false`.
-/
def isNotExprOf (e1 : Expr) (e2 : Expr) : Bool :=
  match propNot? e1 with
  | some op => exprEq e2 op
  | _ => false

/-- Return `true` when `e1 := not ne ∧ ne =ₚₜᵣ e2`. Otherwise `false`.
-/
def isBoolNotExprOf (e1: Expr) (e2 : Expr) : Bool :=
  match boolNot? e1 with
  | some op => exprEq e2 op
  | _ => false

/-- Return `true` when `e1 := false = c ∧ e2 := true = c`. -/
def isNegBoolEqOf (e1: Expr) (e2: Expr) : Bool :=
 match eq? e1, eq? e2 with
 | some (_, e1_op1, e1_op2), some (_, e2_op1, e2_op2) =>
     match e1_op1, e2_op1 with
      | Expr.const ``false _, Expr.const ``true _ => exprEq e1_op2 e2_op2
      | _, _ => false
 | _, _ => false

/-- Return `true` if the given expression is of the form `const ``Bool`. -/
def isBoolType (e : Expr) : Bool :=
  match e with
  | Expr.const ``Bool _ => true
  | _ => false

/-- Return `true` if the given expression is of the form `const ``Nat`. -/
def isNatType (e : Expr) : Bool :=
  match e with
  | Expr.const ``Nat _ => true
  | _ => false

/-- Return `true` if the given expression is of the form `const ``Int`. -/
def isIntType (e : Expr) : Bool :=
  match e with
  | Expr.const ``Int _ => true
  | _ => false

/-- Return `true` if the given expression is of the form `const ``String`. -/
def isStringType (e : Expr) : Bool :=
  match e with
  | Expr.const ``String _ => true
  | _ => false

/-- Determine if `e` is an `autoParam` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def autoParam? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``autoParam _) t) tac => some (t, tac)
  | _ => none

/-- Return `true` only when `e` is a `Nat` literal expression `Expr.lit (Literal.natVal n)`
-/
@[always_inline, inline]
def isNatValue (e : Expr) : Bool :=
  match e with
  | Expr.lit (Literal.natVal _) => true
  | _ => false

/-- Determine if `e` is a `Nat` literal expression `Expr.lit (Literal.natVal n)`
    and return `some n` as result. Otherwise return `none`
    NOTE: This function is to be used only when it is guaranteed that
    `Nat.zero` has been normalized to `Expr.lit (Literal.natVal 0)`.
-/
@[always_inline, inline]
def isNatValue? (e : Expr) : Option Nat :=
  match e with
  | Expr.lit (Literal.natVal n) => some n
  | _ => none

/-- Determine if `e` is a `String` literal expression `Expr.lit (Literal.strVal s)`
    and return `some s` as result. Otherwise return `none`.
-/
def isStrValue? (e : Expr) : Option String :=
  match e with
  | Expr.lit (Literal.strVal s) => some s
  | _ => none

/-- Determine if `e` is a `UInt32` literal expression `UInt32.mk (Fin.mk UInt32.size n isLt)`
    and return `some n` only when n < UInt32.size.
    Otherwise return `none`
-/
def isUInt32Value? (e : Expr) : Option Nat :=
  match e with
  | Expr.app (Expr.const ``UInt32.ofBitVec _) fn1 =>
     match fn1 with
     | Expr.app (Expr.app (Expr.const ``BitVec.ofFin _) _) fn2 =>
        match fn2 with
        | Expr.app (Expr.app (Expr.app (Expr.const ``Fin.mk _)
            (Expr.lit (Literal.natVal s))) (Expr.lit (Literal.natVal n))) _ =>
            if s != UInt32.size || Nat.ble UInt32.size n
            then none
            else some n
        | _ => none
     | _ => none
  | _ => none


/-- Determine if `e` is a `Char` literal expression `Char.mk (UInt32.mk (Fin.mk UInt32.size n isLt)`
    and return `some Char.ofNat n)` only when `Nat.isValidChar n`.
    Otherwise return `none`
-/
@[always_inline, inline]
def isCharValue? (e : Expr) : Option Char :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Char.mk _) ui) _ =>
      match isUInt32Value? ui with
      | some n => if Nat.isValidChar n then some (Char.ofNat n) else none
      | _ => none
  | _ => none


/-- Return `true` if `e := Nat.add e1 e2`. Otherwise return `false`.
    Note that `true` is returned only when e is a fully applied `Nat.add expression.
-/
def isNatAddExpr (e : Expr) : Bool :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Nat.add _) _) _ => true
  | _ => false


/-- Return `true` if `e := Nat.sub e1 e2`. Otherwise return `false`.
    Note that `true` is returned only when e is a fully applied `Nat.sub expression.
-/
def isNatSubExpr (e: Expr) : Bool :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Nat.sub _) _) _ => true
  | _ => false


/-- Return `true` if `e := Nat.pow e1 e2`. Otherwise return `false`.
    Note that `true` is returned only when e is a fully applied `Nat.pow expression.
-/
def isNatPowExpr (e : Expr) : Bool :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Nat.pow _) _) _ => true
  | _ => false

/-- Determine if `e` is a `Nat.mul` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def natMul? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Nat.mul _) op1) op2 => some (op1, op2)
  | _ => none

/-- Determine if `e` is a `Nat.add` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def natAdd? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Nat.add _) op1) op2 => some (op1, op2)
  | _ => none


/-- Determine if `e` is a `Nat.sub` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def natSub? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Nat.sub _) op1) op2 => some (op1, op2)
  | _ => none


/-- Determine if `e` is a `Nat.pow` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def natPow? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Nat.pow _) op1) op2 => some (op1, op2)
  | _ => none


/-- Return `some (f, op1, op2)` when `e` is a binary operator. Otherwise `none`. -/
@[always_inline, inline] def binOp? (e : Expr) : Option (Expr × Expr × Expr) :=
  match e with
  | Expr.app (Expr.app f op1) op2 =>
       if f.isApp then none
       else some (f, op1, op2)
  | _ => none

/-- Determine if `e` is an Int.neg expression and return its corresponding argument.
    Otherwise return `none`.
-/
@[always_inline, inline] def intNeg? (e : Expr) : Option Expr :=
  match e with
  | Expr.app (Expr.const ``Int.neg _) n => some n
  | _ => none

/-- Determine if `e` is a `Int.add` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def intAdd? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Int.add _) op1) op2 => some (op1, op2)
  | _ => none

/-- Determine if `e` is a `Int.mul` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def intMul? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Int.mul _) op1) op2 => some (op1, op2)
  | _ => none


/-- Determine if `e` is a `Int.tdiv` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def intTDiv? (e: Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.const ``Int.tdiv _) op1) op2 => some (op1, op2)
  | _ => none

/-- Return `true` when `e1 := -ne ∧ ne =ₚₜᵣ e2`. Otherwise `false`.
 -/
@[always_inline, inline]
def isIntNegExprOf (e1: Expr) (e2 : Expr) : Bool :=
  match intNeg? e1 with
  | some op => exprEq e2 op
  | _ => false

/-- Determine if `e` is a `Blaster.decide'` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def decide'? (e : Expr) : Option Expr :=
  match e with
  | Expr.app (Expr.const ``Blaster.decide' _) op => some op
  | _ => none


/-- Determine if `e` is an `Blaster.ite'` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def ite'? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.app (Expr.app p@(Expr.const ``Blaster.ite' _) psort) pcond) e1) e2 =>
      some (p, psort, pcond, e1, e2)
  | _ => none


/-- Determine if `e` is an `Blaster.dite'` expression and return its corresponding arguments.
    Otherwise return `none`.
-/
@[always_inline, inline] def dite'? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  match e with
  | Expr.app (Expr.app (Expr.app (Expr.app p@(Expr.const ``Blaster.dite' _) psort) pcond) e1) e2 =>
      some (p, psort, pcond, e1, e2)
  | _ => none

/-- Return `true` only when `e := Expr.const ``Blaster.dite' _`
    Otherwise `false`.
-/
@[always_inline, inline]
def isBlasterDiteConst (e : Expr) : Bool :=
  match e with
  | Expr.const ``Blaster.dite' _ => true
  | _ => false

/-- Return `true` only when `e` is a `Int` expression corresponding to one of the following:
     - `Int.ofNat (Expr.lit (Literal.natVal n))`
     - `Int.negSucc (Expr.lit (Literal.natVal n))`
-/
@[always_inline, inline]
def isIntValue (e : Expr) : Bool :=
  match e with
  | Expr.app f a =>
    if isNatValue a then
      match f with
      | Expr.const ``Int.ofNat _
      | Expr.const ``Int.negSucc _ => true
      | _ => false
    else false
  | _ => false

/-- Determine if `e` is a `Int` expression corresponding to one of the following:
     - `Int.ofNat (Expr.lit (Literal.natVal n))`
     - `Int.negSucc (Expr.lit (Literal.natVal n))`
    Return either `some (Int.ofNat n)` or `some (Int.negSucc n)` as result.
    Otherwise return `none`
    NOTE: This function is to be used only when it is guaranteed that
    `Nat.zero` has been normalized to `Expr.lit (Literal.natVal 0)`.
-/
@[always_inline, inline]
def isIntValue? (e : Expr) : Option Int :=
  match e with
  | Expr.app f a =>
    match isNatValue? a with
    | some n =>
        match f with
        | Expr.const ``Int.ofNat _ => Int.ofNat n
        | Expr.const ``Int.negSucc _ => Int.negSucc n
        | _ => none
    | none => none
  | _ => none


/-- Given `e` of the form `∀ (a₁ : A₁) ... (aₙ : Aₙ), B[a₁, ..., aₙ]`
    and `p₁ : A₁, ... pₘ : Aₙ`, return `B[p₁, ..., pₘ]`.
-/
partial def betaForAll (e : Expr) (args : Array Expr) : Expr :=
  let rec visit (i : Nat) (e : Expr) : Expr :=
    if h : i < args.size then
       match e with
       | Expr.forallE _ _ b _ => visit (i + 1) (instantiate1' b args[i])
       | _ => e
    else e
  visit 0 e

@[always_inline, inline] def betaLambda (e : Expr) (args : Array Expr) : Expr :=
  let finish (e : Expr) (i : Nat) :=
    if !e.hasLooseBVars then e
    else e.instantiateRevRange 0 i args
  let rec visit (e : Expr) (i : Nat) :=
    if i < args.size then
      match e with
      | .lam _ _ b _ => visit b (i + 1)
      | _ => mkAppN (finish e i) (args.extract i args.size)
    else finish e i
  if args.isEmpty then e
  else visit e 0

/-- Given a lambda-expression `(a₁ : α₁) → ... → (aₙ : αₙ) → _` to be "beta-reduced" with `args`, return:
       #[ tᵢ | i ∈ [1..n],
              isFVar args[i] → τᵢ = Type args[i] ∧
              ¬ isFVar args[i] → τᵢ = args[i] ∧
              isExplicit aᵢ → tᵢ = instantiateRevRange αᵢ 0 (i - 1) #[t₁,.., tᵢ₋₁] ∧
              ¬ isExplicit aᵢ → tᵢ = instantiateRevRange τᵢ 0 (i - 1) #[t₁,.., tᵢ₋₁] ]
-/
@[always_inline, inline]
def getLambdaBinderInstantiatedTypes (e : Expr) (args : Array Expr) : Array Expr :=
  let rec loop (e : Expr) (types : Array Expr) (i : Nat) (stop : Nat) : Array Expr :=
    if i < stop then
      match e with
      | .lam _ t b bi =>
           if !bi.isExplicit then
             loop b (types.push args[i]!) (i + 1) stop
           else
             let t := t.instantiateRevRange 0 types.size types
             loop b (types.push t) (i + 1) stop
      | _ => types
    else types
  loop e (Array.emptyWithCapacity args.size) 0 args.size

partial def generalizeLambda (e : Expr) (args : Array Expr) : (Expr × Array Expr) :=
  let rec visit (idx : Nat) (stop : Nat) (e : Expr) (types : Array Expr) : (Expr × Array Expr) :=
    if idx ≥ stop then (e, types)
    else
      match e with
      | Expr.lam _n t b bi =>
         if bi.isExplicit then
           let types := types.push t
           let (b', types) := visit (idx + 1) stop b types
           (Expr.updateLambda! e bi t b', types)
         else visit (idx + 1) stop (instantiate1' b args[idx]!) types
      | _ => (e, types)
  visit 0 args.size e (Array.emptyWithCapacity args.size)

/-- `(fun x => e) a` ==> `e[x/a]`. -/
def headBeta' (e : Expr) : Expr :=
  let f := e.getAppFn'
  if f.isLambda then betaLambda f e.getAppArgs else e

/-- Return `true` only when e is a FVar of type `∀ α₀ → ... → αₙ`. -/
@[always_inline, inline]
def isQuantifiedFun (e : Expr) : MetaM Bool :=
  match e with
  | Expr.fvar v => return (← v.getType).isForall
  | _ => return false

/-- Remove `outParam` application if encountered. -/
def removeOutParam : Expr → Expr
 | Expr.app (Expr.const ``outParam _) e => e
 | e => e


/-- Returns all axioms only defined in current module. -/
def findLocalAxioms : MetaM (List Expr) := do
 let env ← getEnv
 (Environment.constants env).toList.filterMapM
    (λ c : Name × ConstantInfo => do
      if !Environment.isImportedConst env c.1
      then
        match c.2 with
        | .axiomInfo info =>
            if wasOriginallyTheorem env c.1 then return none
            if ← isProp (info.type) then
              return some info.type
            else return none
        | _ => return none
      else return none
    )

end Blaster.Optimize
