import Lean
import Blaster.Optimize.Expr
import Blaster.Optimize.MatchInfo
import Blaster.Optimize.Opaque
import Blaster.Smt.Term
import Blaster.Command.Options

open Lean Meta Blaster.Smt Blaster.Options

namespace Blaster.Optimize

/-- Type to cache inductive datatype instances and quantified functions
    that have already been translated.
-/
structure IndTypeDeclaration where
 /-- Unique name generated for datatype instance/quantified functions.
       - E.g., Given datatype instances `List T1` and `List T2`,
         names `List_<id1>` and `List_<id2>` will respectively be generated,

       - E.g., Given two quantified functions f1 : Int → Bool and f2 : Nat -> Bool,
         names `Fun_<id1>` and `Fun_<id2>` will respectively be generated.
     where `<idX>` is a Nat literal.

     This unique name is mainly used when generating the corresponding
     smt predicate qualifier for the datatype instance/quantified functions,
     that is required to specify the expected domain values for quantified variables.

     NOTE: Two (or more) polymorphic instances for an inductive datatype will generate
     the same name (see function `getIndInst` in `Translate.Qualifier`).
      - E.g., `List α` and `List β` will both have the same predicate qualifier name.

     NOTE: Two (or more) polymorphic quantified function will generate the same
     name (see function `getFunInstDecl` in `Translate.Qualifier`).
      - E.g., `f1 : α → Nat` and `f2 : β → Nat` will both have the same
        predicate qualifier name.

     NOTE: Polymorphic instances are detected transitively,
      - E.g., `List (Option α)` and `List (Option β)`
        will both generate the same predicate qualifier name.
      - E.g., `f1 : Term (List α) → Nat` and `f2 : Term (List β) → Nat`
        will both generate the same predicate qualifier name.
 -/
 instName : SmtSymbol
 /-- Corresponding Smt instantiated sort for the inductive datatype instance,
     E.g., `(List Int)` for instance List Int.
 -/
 instSort : SortExpr

 /-- unique @Instance_<UUID> sort generated for type universe. -/
 instInstanceSort : Option SortExpr

 /-- unique @apply function generated for each HOF/quantified function or lambda term. -/
 applyInstName : Option SmtSymbol

deriving Inhabited

instance : Repr IndTypeDeclaration where
  reprPrec _ _ := "<IndTypeDeclaration>"

structure OptimizeOptions where
  /-- Flag to activate function normalization, e.g., `Nat.beq x y` to `BEq.beq Nat instBEqNat x y`.
      This flag is set to `false` when optimizing the recursive function body.
  -/
  normalizeFunCall : Bool := true

  /-- Flag set to `true` only when optimizing function name `f` in expression `f x₁ ... xₙ`.
      This is to avoid applying optimization twice on the body of non-recursive functions.
  -/
  inFunApp : Bool := false

  /-- Keep track of the analysis Step reached for bmc and k-induction. -/
  mcDepth : Nat

  /-- Options passed to the #solve command. -/
  solverOptions : BlasterOptions


instance : Inhabited OptimizeOptions where
  default := { normalizeFunCall := true, inFunApp := false, mcDepth := 0, solverOptions := default }

structure BetaLambda where
  /-- beta reduced lambda expression with MVarId as applied arguments. -/
  betaReduced : Expr
  /-- MVarId expressions used as applied arguments -/
  mvarArgs : Array Expr

structure ForallMeta where
  /-- Given `e` of the form `forall xs, A`, `instExpr` corresponds to and
      instantiation of A with metavariables created for each `x` ∈ xs.
  -/
  instExpr : Expr
  /-- MVarId expressions used to instantiate the forall body -/
  mvarArgs : Array Expr

instance instBeqEnvExpr : BEq Expr where
  beq x y :=
    if exprEq x y then true
    else Expr.eqv x y

instance instBeqEnvName : BEq Name where
  beq x y :=
    if nameEq x y then true
    else Name.beq x y

abbrev HypothesisMap := Std.HashMap Lean.Expr Lean.Expr
abbrev RewriteCacheMap := Std.HashMap Lean.Expr Lean.Expr
abbrev NotEqPatterns := Std.HashSet Lean.Expr -- an element corresponding to a match pattern
abbrev MatchNotEqPatternMap := Std.HashMap Lean.Expr NotEqPatterns  -- with key corresponding to a match discriminator
abbrev EqualityMap := Std.HashMap PtrExpr Lean.Expr -- with key corresponding to expression to be replaced.
abbrev BetaLambdaMap := Std.HashMap (Lean.Expr × Nat) BetaLambda -- with Nat corresponding to number of args applied to lambda expression.
abbrev ForallMetaMap := Std.HashMap Lean.Expr ForallMeta
abbrev MVarAssignments := Std.HashMap Lean.Expr Lean.Expr

/-- Type to keep hypothesis context -/
structure HypothesisContext where
  /-- Map keeping track of hypotheses introduced by implications/ite.
      Given an implication of the form `h : a → b`, the following entries are introduced in this map:
       - `a := h` ∈ hypothesisMap
       - When `a := e₁ ∧ e₂`
          - e₁ := Blaster.and_left e₁ e₂ h ∈ hypothesisMap
          - e₂ := Blaster.and_right e₁ e₂ h ∈ hypothesisMap
      The Map is populated only when Type(a) = Prop.
      The updated Map is considered only when optimizing `b`, which may also be an implication.
      (see `addHypotheses` function and `optimizeForall` rule).
  -/
  hypothesisMap : HypothesisMap
  /-- Map keeping track of equality introduced by implications/ite/match.
      An entry in this map is expected to be one of the following forms:
        - fv := Expr
        - Expr := C
        - Expr := C x₁ ... xₙ
      Any occurrence of the key for a given context is replaced by the rhs value.
  -/
  equalityMap : EqualityMap

deriving Repr

instance : Inhabited HypothesisContext where
  default := { hypothesisMap := Std.HashMap.emptyWithCapacity 1024,
               equalityMap := Std.HashMap.emptyWithCapacity 1024
             }

/-- Type to keep parameter info for a given function -/
structure ParamInfo where
  /-- The binder annotation for the parameter. -/
  binderInfo : BinderInfo
  /-- Flag set to true when parameter type is a Prop -/
  isProp : Bool
deriving Inhabited, Repr

structure FunEnvInfo where
  /-- Parameters Info for current function -/
  paramsInfo : Array ParamInfo
  /-- Generic Function Type -/
  type : Expr
deriving Inhabited, Repr


structure SharedExpr where
  beq : Expr
  blasterDite : Expr
  blasterDecide : Expr
  boolType : Expr
  boolTrue : Expr
  boolFalse : Expr
  boolNot : Expr
  boolOr : Expr
  boolAnd : Expr
  eq : Expr
  inhabited : Expr
  intType : Expr
  intAdd : Expr
  intEDiv : Expr
  intEMod : Expr
  intFDiv : Expr
  intFMod : Expr
  intLe : Expr
  intLt : Expr
  intMul : Expr
  intNeg : Expr
  intOfNat : Expr
  intPow : Expr
  intSub : Expr
  intTDiv : Expr
  intTMod : Expr
  intToNat : Expr
  le : Expr
  lt : Expr
  ltCstr : Expr
  lawfulBEq : Expr
  natAdd : Expr
  natBeq : Expr
  natBEqInst : Expr
  natBle : Expr
  natBlt : Expr
  natDiv : Expr
  natLt : Expr
  natLe : Expr
  natMod : Expr
  natMul : Expr
  natPow : Expr
  natSub : Expr
  natType : Expr
  notFalse : Expr
  propAnd : Expr
  propFalse : Expr
  propNot : Expr
  propOr : Expr
  propTrue : Expr
  propType : Expr
  trueIntro : Expr


/-- Type defining the memoization cache for internally demanding functions. -/
structure MemoizeEnv where
  /-- Cache memoizing the isRecursiveFun result -/
  isRecFunCache : Std.HashMap Lean.Name Bool

  /-- Cache memoizing the isInstance result -/
  isInstanceCache : Std.HashMap Lean.Name Bool

  /-- Cache memoizing the isClassConstraint result -/
  isClassCache : Std.HashMap Lean.Name Bool

  /-- Cache memoizing the getMatcherRecInfo? result -/
  getMatcherCache : Std.HashMap Lean.Name (Option MatcherRecInfo)

  /-- Cache memoizing the getConstInfo result -/
  getConstInfoCache : Std.HashMap Lean.Name ConstantInfo

  /-- Cache memoizing the inferType result -/
  inferTypeCache : Std.HashMap Lean.Expr Lean.Expr

  /-- Cache memoizing MatchInfo -/
  isMatcherCache : Std.HashMap Lean.Name MatchInfo

  /-- Cache memoizing isPartialDef -/
  isPartialCache : Std.HashMap Lean.Name Bool

  /-- Cache memoizing getFunEnvInfo result -/
  getFunEnvInfoCache : Std.HashMap Lean.Expr FunEnvInfo

  /-- Cache memoizing getFunBody result -/
  getFunBodyCache : Std.HashMap Lean.Expr (Option Lean.Expr)

  /-- Cache memoizing isProp result -/
  isPropCache : Std.HashMap Lean.Expr Bool

  /-- Cache memoizing match to ite normalization -/
  isMatchToIte : Std.HashMap Lean.Name Bool

  /-- Cache memoizing isNotFun result -/
  isNotFunCache : Std.HashMap Lean.Expr Bool

  /-- Cache memoizing getMatchAlts result -/
  matchAltsCache : Std.HashMap Expr (Array Expr)

  /-- Cache memoizing betaLambda. -/
  betaLambdaCache : BetaLambdaMap

  /-- Cache memoizing forall meta telescope. -/
  forallMetaCache : ForallMetaMap

  /-- Commonly used expression -/
  sharedExpr : SharedExpr

private def mkSharedExpr : SharedExpr :=
  let le := mkConst ``LE.le [levelZero]
  let lt := mkConst ``LT.lt [levelZero]
  let intType := mkConst ``Int
  let instBEqOfDecEq := mkConst ``instBEqOfDecidableEq [levelZero]
  let instDecEqNat := mkConst ``instDecidableEqNat
  let beq := mkConst ``BEq.beq [levelZero]
  let natType := mkConst ``Nat
  { beq
  , blasterDite := mkConst ``Blaster.dite' [levelOne]
  , blasterDecide := mkConst ``Blaster.decide'
  , boolType := mkConst ``Bool
  , boolTrue := mkConst ``true
  , boolFalse := mkConst ``false
  , boolNot := mkConst ``not
  , boolOr := mkConst ``or
  , boolAnd := mkConst ``and
  , eq := mkConst ``Eq [levelOne]
  , inhabited := mkConst ``Inhabited [levelOne]
  , intType
  , intAdd := mkConst ``Int.add
  , intEDiv := mkConst ``Int.ediv
  , intEMod := mkConst ``Int.emod
  , intFDiv := mkConst ``Int.fdiv
  , intFMod := mkConst ``Int.fmod
  , intLe :=  mkApp2 le intType (mkConst ``Int.instLEInt)
  , intLt := mkApp2 lt intType (mkConst ``Int.instLTInt)
  , intMul := mkConst ``Int.mul
  , intNeg := mkConst ``Int.neg
  , intOfNat := mkConst ``Int.ofNat
  , intPow := mkConst ``Int.pow
  , intSub := mkConst ``Int.sub
  , intTDiv := mkConst ``Int.tdiv
  , intTMod := mkConst ``Int.tmod
  , intToNat := mkConst ``Int.toNat
  , le
  , lt
  , ltCstr := mkConst ``LT [levelZero]
  , lawfulBEq := mkConst ``LawfulBEq [levelZero]
  , natAdd := mkConst ``Nat.add
  , natBeq := mkConst ``Nat.beq
  , natBEqInst := mkApp2 beq natType (mkApp2 instBEqOfDecEq natType instDecEqNat)
  , natBle := mkConst ``Nat.ble
  , natBlt := mkConst ``Nat.blt
  , natDiv := mkConst ``Nat.div
  , natLt := mkApp2 lt natType (mkConst ``instLTNat)
  , natLe := mkApp2 le natType (mkConst ``instLENat)
  , natMod := mkConst ``Nat.mod
  , natMul := mkConst ``Nat.mul
  , natPow := mkConst ``Nat.pow
  , natSub := mkConst ``Nat.sub
  , natType
  , notFalse := mkConst ``not_false
  , propAnd := mkConst ``And
  , propFalse := mkConst ``False
  , propNot := mkConst ``Not
  , propOr := mkConst ``Or
  , propTrue := mkConst ``True
  , propType := mkSort levelZero
  , trueIntro := mkConst ``True.intro
  }

instance : Inhabited MemoizeEnv where
  default :=
  { isRecFunCache := Std.HashMap.emptyWithCapacity 1024,
    isInstanceCache := Std.HashMap.emptyWithCapacity 1024,
    isClassCache := Std.HashMap.emptyWithCapacity 1024,
    getMatcherCache := Std.HashMap.emptyWithCapacity 123,
    getConstInfoCache := Std.HashMap.emptyWithCapacity 1024,
    inferTypeCache := Std.HashMap.emptyWithCapacity 1024,
    isMatcherCache := Std.HashMap.emptyWithCapacity 1024,
    isPartialCache := Std.HashMap.emptyWithCapacity 1024,
    getFunEnvInfoCache := Std.HashMap.emptyWithCapacity 1024,
    getFunBodyCache := Std.HashMap.emptyWithCapacity 1024,
    isPropCache := Std.HashMap.emptyWithCapacity 1024,
    isMatchToIte := Std.HashMap.emptyWithCapacity 123,
    isNotFunCache := Std.HashMap.emptyWithCapacity 1024,
    matchAltsCache := Std.HashMap.emptyWithCapacity,
    betaLambdaCache := Std.HashMap.emptyWithCapacity 1024
    forallMetaCache := Std.HashMap.emptyWithCapacity 1024
    sharedExpr := mkSharedExpr
  }

structure LocalDeclContext where
  /-- local lean context updated when optimizing lambda and forall expression -/
  ctx : LocalContext

  /-- local instances  updated when optimizing lambda and forall expression -/
  localInsts : LocalInstances
deriving Inhabited

/-- Type defining the environment used when optimizing a lean theorem. -/
structure OptimizeEnv where
  /-- Cache memoizing the normalization and rewriting performed on the lean theorem according
      to a given context.
  -/
  globalRewriteCache : RewriteCacheMap

  /- Same cache as globalRewriteCache but is used only within a specific hypothesis context.
     (see functions `withOptimizeEnvCache` and `withHypothesis`).
  -/
  localRewriteCache : RewriteCacheMap

  /-- Cache memoizing synthesized instances for Inhabited/LawfulBEq constraint. -/
  synthInstanceCache : Std.HashMap Lean.Expr (Option Lean.Expr)

  /-- Cache memoizing the match reduction result. -/
  whnfCache : Std.HashMap Lean.Expr (Option Lean.Expr)

  /-- Cache memoizing type for a match application of the form
       `f.match.n [p₁, ..., pₙ, d₁, ..., dₖ,, pa₍₁₎₍₁₎ → .. → pa₍₁₎₍ₖ₎ → rhs₁, ..., pa₍ₘ₎₍₁₎ → .. → pa₍ₘ₎₍ₖ₎ → rhsₘ]`, s.t.:
      An entry in this map is expected to be of the form `Type(f.match.n [p₁, ..., pₙ])` := fun.match.n p₁ ... pₙ`
      where, `p₁, ..., pₙ` correspond to the arguments instantiating polymorphic params.
      This is used to determine equivalence between match functions (see function `structEqMatch?`).
  -/
  matchCache: Std.HashMap Lean.Expr Lean.Expr

  /-- Cache memoizing instances of recursive functions.
      An entry in this map is expected to be of the form `f x₁ ... xₙ := fdef`,
      where:
        - `x₁ .. xₙ`: correspond to the arguments instantiating the polymorphic parameters of `f` (if any).
        - fdef: correspond to the recursive function body.
      TODO: UPDATE SPEC
  -/
  recFunInstCache : Std.HashMap Lean.Expr Lean.Expr

  /-- Cache keeping track of visited recursive function.
      Note that we here keep track of each instantiated polymorphic function.
  -/
  recFunCache: Std.HashSet Lean.Expr

  /-- Map to keep the normalized definition for each recursive function,
      which is also used to determine structural equivalence between functions
      (see function `storeRecFunDef`).
  -/
  recFunMap: Std.HashMap Lean.Expr Lean.Expr

  /-- Hypothesis context that is populated whether an implication or ite is encountered.
      The context is used only when optimization the implication's body or the then/else term of an ite.
  -/
  hypothesisContext : HypothesisContext

  /-- Map keeping track of non pattern match for a discriminator when processing a match rhs.
      (see `optimizeMatchAlt` function).

      NOTE: The updated Map context is considered only when optimizing each `tᵢ`.
  -/
  matchInContext : MatchNotEqPatternMap

  /-- Memoization maps (see not on MemoizeEnv) -/
  memCache : MemoizeEnv

  /-- Optimization options (see note on OptimizeOptions) -/
  options : OptimizeOptions

  /-- Flag to be set to `true` when there is a need to apply optimization
      again on a given expression.
  -/
  restart : Bool

  /-- local declaration context -/
  ctx : LocalDeclContext

  /-- MVar assignment map using only during beta-reduction and unification. -/
  mAssignments : MVarAssignments

initialize contextId : IO.Ref UInt64 ← IO.mkRef (0 : UInt64)


instance : Inhabited OptimizeEnv where
  default :=
   let memCache := default
   let globalRewriteCache :=
     List.foldr (fun c s => s.insert c c) (Std.HashMap.emptyWithCapacity 2048)
     [ memCache.sharedExpr.beq
     , memCache.sharedExpr.blasterDite
     , memCache.sharedExpr.blasterDecide
     , memCache.sharedExpr.boolType
     , memCache.sharedExpr.boolTrue
     , memCache.sharedExpr.boolFalse
     , memCache.sharedExpr.boolNot
     , memCache.sharedExpr.boolOr
     , memCache.sharedExpr.boolAnd
     , memCache.sharedExpr.eq
     , memCache.sharedExpr.inhabited
     , memCache.sharedExpr.intType
     , memCache.sharedExpr.intAdd
     , memCache.sharedExpr.intEDiv
     , memCache.sharedExpr.intEMod
     , memCache.sharedExpr.intFDiv
     , memCache.sharedExpr.intFMod
     , memCache.sharedExpr.intLe
     , memCache.sharedExpr.intLt
     , memCache.sharedExpr.intMul
     , memCache.sharedExpr.intNeg
     , memCache.sharedExpr.intOfNat
     , memCache.sharedExpr.intPow
     , memCache.sharedExpr.intSub
     , memCache.sharedExpr.intTDiv
     , memCache.sharedExpr.intTMod
     , memCache.sharedExpr.intToNat
     , memCache.sharedExpr.le
     , memCache.sharedExpr.lt
     , memCache.sharedExpr.ltCstr
     , memCache.sharedExpr.lawfulBEq
     , memCache.sharedExpr.natAdd
     , memCache.sharedExpr.natBeq
     , memCache.sharedExpr.natBEqInst
     , memCache.sharedExpr.natBle
     , memCache.sharedExpr.natBlt
     , memCache.sharedExpr.natDiv
     , memCache.sharedExpr.natLt
     , memCache.sharedExpr.natLe
     , memCache.sharedExpr.natMod
     , memCache.sharedExpr.natMul
     , memCache.sharedExpr.natPow
     , memCache.sharedExpr.natSub
     , memCache.sharedExpr.natType
     , memCache.sharedExpr.notFalse
     , memCache.sharedExpr.propAnd
     , memCache.sharedExpr.propFalse
     , memCache.sharedExpr.propNot
     , memCache.sharedExpr.propOr
     , memCache.sharedExpr.propTrue
     , memCache.sharedExpr.propType
     , memCache.sharedExpr.trueIntro
     ]
   { globalRewriteCache,
     localRewriteCache := Std.HashMap.emptyWithCapacity,
     synthInstanceCache := Std.HashMap.emptyWithCapacity,
     whnfCache := Std.HashMap.emptyWithCapacity,
     matchCache := Std.HashMap.emptyWithCapacity,
     recFunInstCache := Std.HashMap.emptyWithCapacity,
     recFunCache := Std.HashSet.emptyWithCapacity,
     recFunMap := Std.HashMap.emptyWithCapacity,
     hypothesisContext := default,
     matchInContext := Std.HashMap.emptyWithCapacity,
     memCache,
     options := default,
     restart := false,
     ctx := default,
     mAssignments := Std.HashMap.emptyWithCapacity 1024
   }


structure TranslateOptions where
  /-- Cache keeping track of ArrowTN already declared in Smt instance,
      with `N` corresponding to the function arity.
  -/
  arrowTypeArities : Std.HashMap Nat SmtSymbol

  /-- Set keeping track of all variables in matched terms, including named patterns.
      This set is provided only when translating matched terms and match rhs.
  -/
  inPatternMatching : Std.HashSet FVarId

  /-- Map keeping track of axioms not of type Prop or opaque variables, encountered during translation.
      This set is used mainly to avoid multiple global declaration in the Smt instance.
  -/
  axiomMap : Std.HashMap Name SmtSymbol

instance : Inhabited TranslateOptions where
  default := {arrowTypeArities := .emptyWithCapacity,
              inPatternMatching := .emptyWithCapacity,
              axiomMap := .emptyWithCapacity
             }

abbrev TopLevelVars := Array (List (SmtSymbol × Lean.Name))

abbrev ConversionFunCache := Std.HashMap (SortExpr × SortExpr) SmtSymbol
abbrev AbstractTypeCache := Std.HashMap Expr SmtSymbol

/-- Type defining the environment used when translating to Smt-Lib. -/
structure SmtEnv where
  /-- Cache memoizing the translation to Smt-Lib term. -/
  translateCache : Std.HashMap Lean.Expr SmtTerm

  /-- Smt-Lib commands emitted to the backend solver. -/
  smtCommands : Array SmtCommand

  /-- Backend solver process. -/
  smtProc : Option (IO.Process.Child ⟨.piped, .piped, .piped⟩)

  /-- Cache keeping track of visited inductive datatype during translation. -/
  indTypeVisited : Std.HashSet Lean.Name

  /-- Map to keep inductive datatype instances and quantified functions
      that has already been translated.
      An entry in this map may correspond to one of the following:
       - Given `d` the name of an inductive data type and `x₀ ... xₙ` its corresponding arguments (if any):
           - When `∀ i ∈ [0..n], ¬ isGenericParam xᵢ`,
              `d x₁ ... xₙ := {instName := n, instSort := (sd sx₀ .. sxₙ)}` ∈ indTypeInstCache
           - when `∃ i ∈ [0..n], isGenericParam xᵢ`,
              `λ b₀ → .. → bₘ → t x₀ ... xₙ` := {instName := n, instSort := (sd sx₀ .. sxₙ)}` ∈ indTypeInstCache
             with
               - `b₀ .. bₘ` corresponding to the polymorphic arguments (see `getIndInst`).

       - Given `f : α₀ → α₁ ... → αₙ` a quantified function:
           - When `∀ i ∈ [0..n], ¬ isGenericParam αᵢ`,
              `α₀ → α₁ ... → αₙ := {instName := n, instSort := (Array sα₀ sα₁ ... sαₙ)}` ∈ indTypeInstCache
           - When `∃ i ∈ [0..n], isGenericParam αᵢ`,
              `λ b₀ → .. → bₘ → α₀ → ... → α` := {instName := n, instSort := (Array sα₀ ... sαₙ)} ∈ indTypeInstCache
             with
               - `b₀ .. bₘ` corresponding to the polymorphic arguments (see `getFunInstDecl`).
       - Given a type universe t such that t.isProp:
            t := {instName := @isProp, instSort := Prop} ∈ indTypeInstCache
       - Given a type universe t such that ¬ t.isProp:
            t := {instName := @is{n}, instSort := n} ∈ indTypeInstCache
           with n corresponding to a unique smt symbol name.
     See note on `IndTypeDeclaration`.
  -/
  indTypeInstCache : Std.HashMap Lean.Expr IndTypeDeclaration

  /-- Cache keeping track of opaque functions, recursive function instances as well as undefined class functions
      that have already been translated.
      An entry in this map is expected to be of the form `f x₁ ... xₙ := n`,
      where:
       - `x₁ .. xₙ`: correspond to the arguments instantiating the polymorphic
          parameters of `f` (if any).
       - `n` corresponds an smt qualified identifier that is expected to be unique
          for each recursive function or undefined class function instances.
      TODO: UPDATE SPEC
  -/
  funInstCache : Std.HashMap Lean.Expr SmtQualifiedIdent

  /-- Hash keeping track of all translated fvars. (see function fvarIdToSmtSymbol)  -/
  fvarsCache : Std.HashMap FVarId Nat

  /-- Hash keeping track of quantified fvars. This is essential
      to detect globally declared variables.
      The bool flag is set to `true` for globally declared variables or
      for top level forall quantifiers.
  -/
  quantifiedFVars : Std.HashMap FVarId Bool

  /-- Array list keeping track of globally declared variables and the ones in
      the top level forall quantifier.
      This list is used exclusively when retrieving counterexample after a `sat` result
      is obtained from the backend smt solver.
      The Array index indicates the analysis step at which the variables where introduced.
  -/
  topLevelVars : TopLevelVars

  /-- Cache memoizing the string representation for an Smt Symbol -/
  symbolStrCache : Std.HashMap SmtSymbol String

  /-- Hash Map keeping the FunEnvInfo for functions defined as Ctor arguments
      An entry in this Map will correspond to
        `{ctor}.{idx} := f ∈ funCtorCache`
      Where ctor is the name of the ctor and idx the index label generated at the smt level.
      Example, Given
        structure Ratio where
          numerator : Int
          denominator : Int
      The corresponding smt datatype declaration will be:
       - (declare-datatype @Tests.Uplc.Onchain.Ratio
           ( (Tests.Uplc.Onchain.Ratio.mk
              (Tests.Uplc.Onchain.Ratio.mk.1 Int)
              (Tests.Uplc.Onchain.Ratio.mk.2 Int)) ) )
      where
        - {ctor} = Tests.Uplc.Onchain.Ratio.mk
        - {idx} ∈ [1, 2]
  -/
  funCtorCache : Std.HashMap Name FunEnvInfo

  /-- Hash Map keeping track of declared smt conversion functions
      from polymorphic to concrete datatype instances and vice-versa.
  -/
  coerceCache : ConversionFunCache

  /-- Set keeping track of Lean4 datatypes for which a corresponding abstract smt datatype has been defined -/
  abstractTypeCache : AbstractTypeCache

  /-- Translation options (see note on TranslateOptions) -/
  options: TranslateOptions

instance : Inhabited SmtEnv where
  default :=
   { translateCache := Std.HashMap.emptyWithCapacity,
     smtCommands := Array.mkEmpty 1023,
     smtProc := default,
     indTypeVisited := Std.HashSet.emptyWithCapacity,
     indTypeInstCache := Std.HashMap.emptyWithCapacity,
     funInstCache := Std.HashMap.emptyWithCapacity,
     fvarsCache := Std.HashMap.emptyWithCapacity,
     quantifiedFVars := Std.HashMap.emptyWithCapacity,
     topLevelVars := Array.mkEmpty 3,
     symbolStrCache := Std.HashMap.emptyWithCapacity,
     funCtorCache := Std.HashMap.emptyWithCapacity,
     coerceCache := Std.HashMap.emptyWithCapacity,
     abstractTypeCache := Std.HashMap.emptyWithCapacity,
     options := default
   }

/-- Type defining the environment used when optimizing a lean theorem and translating to Smt-lib. -/
structure TranslateEnv where
  /-- Environment used when translating to Smt-ling. -/
  smtEnv : SmtEnv
  /-- Environment used when optimization a lean expression. -/
  optEnv : OptimizeEnv

instance : Inhabited TranslateEnv where
  default :=
    { smtEnv := default,
      optEnv := default
    }

abbrev TranslateEnvT := StateRefT TranslateEnv MetaM

def getMCtx' : MetaM MetavarContext := do
  return (← get).mctx

def modifyMCtx' (f : MetavarContext → MetavarContext) : MetaM Unit := modifyMCtx f

instance : MonadMCtx TranslateEnvT where
  getMCtx := getMCtx'
  modifyMCtx f := modifyMCtx' f

protected def throwEnvError (msg : MessageData) : TranslateEnvT α := do
  if let some p := (← get).smtEnv.smtProc then
    p.kill
    discard $ p.wait
  throwError msg

/-- macro `throwEnvError` to avoid applying format on msg before throwEnvError is called -/
syntax "throwEnvError " (interpolatedStr(term) <|> term) : term

macro_rules
  | `(throwEnvError $msg:interpolatedStr) => `(Blaster.Optimize.throwEnvError (m! $msg))
  | `(throwEnvError $msg:term)            => `(Blaster.Optimize.throwEnvError $msg)


def getAppFnWithArgsAux : Expr → Array Expr → Nat → (Expr × Array Expr)
  | Expr.app f a, as, i => getAppFnWithArgsAux f (as.set! i a) (i-1)
  | f,       as, _ => (f, as)

/-- Return a function and its arguments -/
@[always_inline, inline] def getAppFnWithArgs (e : Expr) : (Expr × Array Expr) :=
  let dummy := mkSort levelZero
  let nargs := e.getAppNumArgs
  getAppFnWithArgsAux e (Array.replicate nargs dummy) (nargs-1)

@[inline] def modifyOptEnv (f : OptimizeEnv → OptimizeEnv) : TranslateEnvT Unit :=
  modify fun ⟨s, o⟩ => ⟨s, f o⟩

/-- Update global rewrite cache with `a := b`. -/
@[inline] def updateGlobalRewriteCache (a : Expr) (b : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨globalRewriteCache, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨globalRewriteCache.insert a b, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Update local rewrite cache with `a := b`. -/
@[inline] def updateLocalRewriteCache (a : Expr) (b : Expr) : TranslateEnvT Unit := do
  modifyOptEnv fun ⟨o1, localRewriteCache, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, localRewriteCache.insert a b, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Update both global and local rewrite caches with `a := b`. -/
@[inline] def updateRewriteCaches (a : Expr) (b : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨globalRewriteCache, localRewriteCache, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨globalRewriteCache.insert a b, localRewriteCache.insert a b, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Update synthesize decidable instance cache with `a := b`. -/
@[always_inline, inline]
def updateSynthCache (a : Expr) (b : Option Expr) : TranslateEnvT Unit := do
  modifyOptEnv fun ⟨o1, o2, synthInstanceCache, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, synthInstanceCache.insert a b, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

@[always_inline, inline]
def updateHypothesis (h : HypothesisContext) (localCache : RewriteCacheMap) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, _, o3, o4, o5, o6, o7, o8, _, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, localCache, o3, o4, o5, o6, o7, o8, h, o10, o11, o12, o13, o14, o15⟩

@[always_inline, inline]
def updateMatchContext
  (mcontext  : MatchNotEqPatternMap) (hopt : Option EqualityMap)
  (localCache : RewriteCacheMap) : TranslateEnvT Unit :=
  match hopt with
  | some eqMap =>
         modifyOptEnv fun ⟨o1, _, o3, o4, o5, o6, o7, o8, ⟨hypothesisMap, _⟩, _, o11, o12, o13, o14, o15⟩ =>
                          ⟨o1, localCache, o3, o4, o5, o6, o7, o8, ⟨hypothesisMap, eqMap⟩, mcontext, o11, o12, o13, o14, o15⟩
  | none =>
         modifyOptEnv fun ⟨o1, _, o3, o4, o5, o6, o7, o8, o9, _, o11, o12, o13, o14, o15⟩ =>
                          ⟨o1, localCache, o3, o4, o5, o6, o7, o8, o9, mcontext, o11, o12, o13, o14, o15⟩

@[always_inline, inline]
def updateLocalContext (h : LocalDeclContext) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, _, o15⟩ =>
                   ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, h, o15⟩

@[always_inline, inline]
def assignMVar (mvar : Expr) (val : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, mAssignments⟩ =>
                   ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, mAssignments.insert mvar val⟩

@[always_inline, inline]
def updateWhnfCache (e : Expr) (res : Option Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, whnfCache, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, o3, whnfCache.insert e res, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

@[inline] def updateMatchCache (t : Expr) (res : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, o4, matchCache, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, o3, o4, matchCache.insert t res, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Add an instance recursive application (see function `getInstApp`) to
    the visited recursive function cache.
-/
@[inline] def cacheFunName (f : Expr) : TranslateEnvT Unit :=
 modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, recFunCache, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                  ⟨o1, o2, o3, o4, o5, o6, recFunCache.insert f, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Remove an instance recursive application (see function `getInstApp`) from
    the visited recursive function cache.
-/
@[inline] def uncacheFunName (f : Expr) : TranslateEnvT Unit :=
 modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, recFunCache, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                  ⟨o1, o2, o3, o4, o5, o6, recFunCache.erase f, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Given `f` which is either a function name expression or a fully/partially instantiated polymorphic function (see `getInstApp`),
    and `fbody` corresponding to `f`'s definition, update the recursive instance cache (i.e., `recFunInstCache`),
-/
@[inline] def updateRecFunInst (f : Expr) (fbody : Expr) : TranslateEnvT Unit := do
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, recFunInstCache, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, o3, o4, o5, recFunInstCache.insert f fbody, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

@[inline] def updateRecFunMap (body : Expr) (f : Expr) : TranslateEnvT Unit := do
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, o7, recFunMap, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, o3, o4, o5, o6, o7, recFunMap.insert body f, o9, o10, o11, o12, o13, o14, o15⟩

@[always_inline, inline]
def incContextId : IO Unit :=
  contextId.modify (. + 1)

/-- Return the current analysis Step -/
@[always_inline, inline]
def getCurrentDepth : TranslateEnvT Nat := do
  return (← get).optEnv.options.mcDepth

/-- set restart flag to `true`. -/
@[always_inline, inline]
def setRestart : TranslateEnvT Unit := do
  modify (fun env => { env with optEnv.restart := true })

/-- reset restart flag to `false`. -/
@[always_inline, inline]
def resetRestart : TranslateEnvT Unit := do
  modify (fun env => { env with optEnv.restart := false })

/-- Return the restart flag. -/
@[always_inline, inline]
def isRestart : TranslateEnvT Bool := do
  return (← get).optEnv.restart

/-- set optimize option `normalizeFunCall` to `b`. -/
@[always_inline, inline]
def setNormalizeFunCall (b : Bool) : TranslateEnvT Unit := do
  modify (fun env => { env with optEnv.options.normalizeFunCall := b })

/-- set optimize option `inFunApp` to `b`. -/
@[always_inline, inline]
def setInFunApp (b : Bool) : TranslateEnvT Unit := do
  modify (fun env => { env with optEnv.options.inFunApp := b })

/-- Return `true` if optimize option `inFunApp` is set to `true`. -/
@[always_inline, inline]
def isInFunApp : TranslateEnvT Bool :=
  return (← get).optEnv.options.inFunApp

@[always_inline, inline]
def getMatchContext : TranslateEnvT MatchNotEqPatternMap := do
  return (← get).optEnv.matchInContext


@[always_inline, inline]
def mkLocalContext : MetaM LocalDeclContext := do
  return { ctx := ← getLCtx, localInsts := ← getLocalInstances }

@[always_inline, inline]
def withLocalContext (f : TranslateEnvT α) : TranslateEnvT α := do
  let ctx := (← get).optEnv.ctx
  withLCtx ctx.ctx ctx.localInsts $ do f

@[inline] def modifyMemCache (f : MemoizeEnv → MemoizeEnv) : TranslateEnvT Unit :=
  modify fun ⟨s, ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩⟩ =>
             ⟨s, ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, f o11, o12, o13, o14, o15⟩⟩

@[inline] def updateConstInfoCache (n : Name) (info : ConstantInfo) : TranslateEnvT Unit :=
  modifyMemCache fun ⟨m1, m2, m3, m4, getConstInfoCache, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, getConstInfoCache.insert n info, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateBetaLambdaCache (e : Expr) (nbArgs : Nat) (decl : BetaLambda) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, betaLambdaCache, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, betaLambdaCache.insert (e, nbArgs) decl, m16, m17⟩

@[inline] def updateForallMetaCache (t : Expr) (inst : ForallMeta) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, forallMetaCache, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, forallMetaCache.insert t inst, m17⟩

@[inline] def updateInstanceCache (f : Name) (b : Bool) : TranslateEnvT Unit :=
  modifyMemCache fun ⟨m1, isInstanceCache, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, isInstanceCache.insert f b, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateIsRecFunCache (f : Name) (b : Bool) : TranslateEnvT Unit :=
  modifyMemCache fun ⟨isRecFunCache, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨isRecFunCache.insert f b, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateIsClassCache (n : Name) (b : Bool) : TranslateEnvT Unit :=
  modifyMemCache fun ⟨m1, m2, isClassCache, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, isClassCache.insert n b, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateMatcherCache (n : Name) (m : Option MatcherRecInfo) : TranslateEnvT Unit :=
  modifyMemCache fun ⟨m1, m2, m3, getMatcherCache, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, getMatcherCache.insert n m, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateIsMatcherCache (n : Name) (mInfo : MatchInfo) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, isMatcherCache, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, isMatcherCache.insert n mInfo, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateIsPartialCache (n : Name) (b : Bool) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, isPartialCache, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, isPartialCache.insert n b, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateInferTypeCache (e : Expr) (t : Expr) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, inferTypeCache, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, inferTypeCache.insert e t, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updatePropCache (e : Expr) (b : Bool) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, isPropCache, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, isPropCache.insert e b, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateFunInfoCache (f : Expr) (info : FunEnvInfo) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, m8, getFunEnvInfoCache, m10, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, m8, getFunEnvInfoCache.insert f info, m10, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateFunBodyCache (f : Expr) (body : Option Expr) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, getFunBodyCache, m11, m12, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, getFunBodyCache.insert f body, m11, m12, m13, m14, m15, m16, m17⟩

@[inline] def updateIsNotFunCache (e : Expr) (b : Bool) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, isNotFunCache, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, isNotFunCache.insert e b, m14, m15, m16, m17⟩

@[inline] def updateMatchAltsCache (genApp : Expr) (alts : Array Expr) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, matchAltsCache, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, matchAltsCache.insert genApp alts, m15, m16, m17⟩

@[inline] def updateMatchToIteCache (n : Name) (b : Bool) : TranslateEnvT Unit := do
  modifyMemCache fun ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, isMatchToIte, m13, m14, m15, m16, m17⟩ =>
                     ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, isMatchToIte.insert n b, m13, m14, m15, m16, m17⟩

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

/-- Return `true` if optimize option `normalizeFunCall` is set to `true`. -/
def isOptimizeRecCall : TranslateEnvT Bool :=
  return (← get).optEnv.options.normalizeFunCall

@[always_inline, inline]
def findGlobalCache (a : Expr) (env : TranslateEnv) : Option Expr :=
  env.optEnv.globalRewriteCache.get? a

@[always_inline, inline]
def findLocalCache (a : Expr) (env : TranslateEnv) : Option Expr :=
  env.optEnv.localRewriteCache.get? a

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

/-- Return `a'` if `a := a'` is already in optimization cache.
    Otherwise, the following actions are performed:
      - add `a := a` in cache only when cacheResult is set to true
      - return `a`
-/
@[always_inline, inline]
def mkExpr (a : Expr) (cacheResult := true) : TranslateEnvT Expr := do
   match findGlobalCache a (← get) with
   | some a' => return a'
   | none => do
       if cacheResult then
         updateRewriteCaches a a
       return a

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


/-- Internal generalized rec fun const to be used for in normalized recursive
    definition kept in `recFunMap`.
-/
def internalRecFun : Name := `_recFun

/-- Tag expression as recursive call. This metadata is used when
    replacing a recursive call function with `internalRecfun`.
-/
@[always_inline, inline]
def tagAsRecursiveCall (e : Expr) : Expr :=
 mkAnnotation `_solver.recursivecall e

/-- Return `some b` if `e := mkAnnotation `_solver.recursivecall b'`. -/
def toTaggedRecursiveCall? (e : Expr) : Option Expr :=
 match e with
 | Expr.mdata d b =>
      if d.size == 1 && d.getBool `_solver.recursivecall false
      then some b else none
 | _ => none

/-- Return `true` if `e := mkAnnotation `_solver.recursivecall b'`. -/
def isTaggedRecursiveCall (e : Expr) : Bool :=
 match e with
 | Expr.mdata d _ => d.size == 1 && d.getBool `_solver.recursivecall
 | _ => false


/-- Return `true` if `f` is already in the recursive function cache. -/
@[always_inline, inline] def isVisitedRecFun (f : Expr) : TranslateEnvT Bool :=
 return (← get).optEnv.recFunCache.contains f


/-- Return `true` if `f` corresponds to a theorem name. -/
@[always_inline, inline]
def isTheorem (f : Name) : TranslateEnvT Bool := do
  match (← getConstEnvInfo f) with
  | ConstantInfo.thmInfo _ => pure true
  | _ => pure false


/-- Return cached `Bool` type. -/
def mkBoolType : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.boolType

/-- Return cached `true` boolean constructort. -/
def mkBoolTrue : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.boolTrue

/-- Return cached `false` boolean constructor. -/
def mkBoolFalse : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.boolFalse

/-- Given `b` a boolean value return the corresponding
    boolean constructor expression and cache result.
-/
def mkBoolLit (b : Bool) : TranslateEnvT Expr :=
  if b then mkBoolTrue else mkBoolFalse

/-- Return `not` boolean operator and cache result. -/
def mkBoolNotOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.boolNot

/-- Return `or` boolean operator and cache result. -/
def mkBoolOrOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.boolOr

/-- Return `and` boolean operator and cache result. -/
def mkBoolAndOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.boolAnd

/-- Return `Prop` type and cache result. -/
def mkPropType : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.propType

/-- Return `True` Prop and cache result. -/
def mkPropTrue : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.propTrue

/-- Return `False` Prop and cache result. -/
def mkPropFalse : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.propFalse

/-- Given `b` a boolean value return the corresponding
    propositional expression and cache result.
-/
def mkPropLit (b : Bool) : TranslateEnvT Expr :=
  if b then mkPropTrue else mkPropFalse

/-- Return `Not` operator and cache result. -/
def mkPropNotOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.propNot

/-- Return `Or` operator and cache result. -/
def mkPropOrOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.propOr

/-- Return `And` operator and cache result. -/
def mkPropAndOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.propAnd


/-- Return `BEq.beq` operator and cache result. -/
def mkBeqOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.beq

/-- Return `Eq` operator and cache result. -/
def mkEqOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.eq

/-- Return `Blaster.dite'` operator and cache result. -/
def mkBlasterDIteOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.blasterDite


/-- Return `LE.le` operator and cache result. -/
def mkLeOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.le

/-- Return `LT` const expression and cache result. -/
def mkLTConst : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.ltCstr


/-- Return `LT.lt` operator and cache result. -/
def mkLtOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.lt

/-- Return `Decidable` const expression and cache result. -/
def mkDecidableConst : TranslateEnvT Expr := mkExpr (mkConst ``Decidable)

/-- Return `Decidable` const expression and cache result. -/
def mkDecidableEqConst : TranslateEnvT Expr := mkExpr (mkConst ``DecidableEq)

/-- Return `Blaster.decide'` const expression and cache result. -/
def mkBlasterDecideConst : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.blasterDecide

/-- Return `Inhabited` const expression and cache result. -/
def mkInhabitedConst : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.sharedExpr.inhabited

/-- Return `LawfulBEq` const expression and cache result. -/
def mkLawfulBEqConst : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.sharedExpr.lawfulBEq

/-- Return `True.intro` const expression and cache result. -/
def mkTrueIntro : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.sharedExpr.trueIntro

/-- Return `not_false` const expression and cache result. -/
def mkNotFalse : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.sharedExpr.notFalse

/-- Return `of_decide_eq_true` const expression and cache result. -/
def mkOfDecideEqTrue : TranslateEnvT Expr := mkExpr (mkConst ``of_decide_eq_true)

/-- Return `of_decide_eq_false` const expression and cache result. -/
def mkOfDecideEqFalse : TranslateEnvT Expr := mkExpr (mkConst ``of_decide_eq_false)

/-- Return `Eq.refl` const expression and cache result. -/
def mkEqRefl : TranslateEnvT Expr := mkExpr (mkConst ``Eq.refl [levelOne])

/-- Return `Nat` Type and cache result. -/
def mkNatType : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.sharedExpr.natType

/-- Create a `Nat.add` operator expression and cache result. -/
def mkNatAddOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natAdd

/-- Create a `Nat.sub` operator expression and cache result. -/
def mkNatSubOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natSub

/-- Create a `Nat.mul` operator expression and cache result. -/
def mkNatMulOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natMul

/-- Creata a `Nat.div` operator expression and cache result. -/
def mkNatDivOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natDiv

/-- Create a `Nat.mod` operator expression and cache result. -/
def mkNatModOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natMod

/-- Create a `Nat.pow` operator expression and cache result. -/
def mkNatPowOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natPow

/-- Return cached `Nat.beq` operator -/
def natBeq : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natBeq

/-- Return cached `Nat.ble` operator -/
def natBle : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.sharedExpr.natBle

/-- Return `Nat.blt` operator and cache result. -/
def mkNatBltOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.sharedExpr.natBlt

/-- Return `Int` Type and cache result. -/
def mkIntType : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.sharedExpr.intType

/-- Return `Int.add` operator and cache result. -/
def mkIntAddOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.sharedExpr.intAdd

/-- Return `Int.mul` operator and cache result. -/
def mkIntMulOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.sharedExpr.intMul


/-- Create an `Int.pow` operator expression and cache result. -/
def mkIntPowOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.sharedExpr.intPow


/-- Create an `Int.ediv` operator expression and cache result. -/
def mkIntEDivOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.sharedExpr.intEDiv

/-- Create an `Int.emod` operator expression and cache result. -/
def mkIntEModOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intEMod

/-- Return `Int.fdiv` operator and cache result. -/
def mkIntFDivOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intFDiv

/-- Return `Int.fmod` operator and cache result. -/
def mkIntFModOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intFMod

/-- Return `Int.tdiv` operator and cache result. -/
def mkIntTDivOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intTDiv

/-- Return `Int.tmod` operator and cache result. -/
def mkIntTModOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intTMod

/-- Return `Int.neg` operator and cache result. -/
def mkIntNegOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intNeg

/-- Return `Int.ofNat` constructor and cache result. -/
def mkIntOfNat : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intOfNat

/-- Return `Int.toNat` operator and cache result. -/
def mkIntToNatOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intToNat

/-- `mkAppExpr f #[a₀, ..., aₙ]` constructs the application `f a₀ ... aₙ` and cache the result. -/
def mkAppExpr (f : Expr) (args: Array Expr) : TranslateEnvT Expr :=
  mkExpr (mkAppN f args)

/-- Return "==" Nat operator and cache result. -/
def mkNatBEqOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natBEqInst

/-- Return the `≤` Nat operator and cache result. -/
def mkNatLeOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natLe

/-- Return the `<` Nat operator and cache result. -/
def mkNatLtOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.natLt

/-- Return the `≤` Int operator and cache result. -/
def mkIntLeOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intLe

/-- Return the `<` Int operator and cache result. -/
def mkIntLtOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.sharedExpr.intLt

def mkForallFVar (n : Expr) (b : Expr) : MetaM Expr := do
  let fv := n.fvarId!
  if fVarInExpr fv b then
    mkForallFVars #[n] b
  else
    let decl ← fv.getDecl
    return mkForall decl.userName decl.binderInfo decl.type b

@[always_inline, inline]
def mkForallFVars' (fvars : Array Expr) (b : Expr) : MetaM Expr :=
  fvars.foldrM (λ v acc => mkForallFVar v acc) b

/-- `mkForallExpr n b` constructs `∀ n, b` and cache result. -/
@[always_inline, inline]
def mkForallExpr (n : Expr) (b : Expr) : TranslateEnvT Expr := do
  mkExpr (← mkForallFVar n b)

def mkLambdaFVar (n : Expr) (b : Expr) : MetaM Expr := do
  let fv := n.fvarId!
  if fVarInExpr fv b then
    mkLambdaFVars #[n] b
  else
    let decl ← fv.getDecl
    return mkLambda decl.userName decl.binderInfo decl.type b

@[always_inline, inline]
def mkLambdaFVars' (fvars : Array Expr) (b : Expr) : MetaM Expr :=
  fvars.foldrM (λ v acc => mkLambdaFVar v acc) b

/-- `mkLambdaExpr n b` constructs `fun n => b` and cache result. -/
@[always_inline, inline]
def mkLambdaExpr (n : Expr) (b : Expr) : TranslateEnvT Expr := do
  mkExpr (← mkLambdaFVar n b)

/-- `mkNatLitExpr n` constructs `Expr.lit (Literal.natVal n)` and cache result. -/
def mkNatLitExpr (n : Nat) : TranslateEnvT Expr :=
  mkExpr (mkRawNatLit n)

/-- Return Nat `a = b` but don't cache result. -/
def mkNatEqExpr (a : Expr) (b : Expr) : TranslateEnvT Expr := do
  return mkApp3 (← mkEqOp) (← mkNatType) a b

/-- Return Nat `a < b` and don't cache result. -/
def mkNatLtExpr (a : Expr) (b : Expr) : TranslateEnvT Expr := do
 return mkApp2 (← mkNatLtOp) a b

/-- Return Nat `a ≤ b` and don't cache result. -/
def mkNatLeExpr (a : Expr) (b : Expr) : TranslateEnvT Expr := do
  return mkApp2 (← mkNatLeOp) a b

/-- `evalBinNatOp f n1 n2 perform the following:
      -  let r := f n1 n2
      - construct nat literal for `r`
      - cache result and return r
-/
def evalBinNatOp (f: Nat -> Nat -> Nat) (n1 n2 : Nat) : TranslateEnvT Expr :=
  mkNatLitExpr (f n1 n2)

/-- `mkIntLitExpr n` constructs and cache an Int literal expression, i.e.,
     either `Int.ofNat (Expr.lit (Literal.natVal n)` or `Int.negSucc (Expr.lit (Literal.natVal n)`.
-/
def mkIntLitExpr (n : Int) : TranslateEnvT Expr := do
  match n with
  | Int.ofNat n => mkExpr (mkApp (← mkIntOfNat) (← mkNatLitExpr n))
  | Int.negSucc n => mkExpr (mkApp (mkConst ``Int.negSucc) (← mkNatLitExpr n))

/-- Return Int `a = b` and don't cache result. -/
def mkIntEqExpr (a : Expr) (b : Expr) : TranslateEnvT Expr := do
  return mkApp3 (← mkEqOp) (← mkIntType) a b

/-- Returns Int `a < b` and don't cache result. -/
def mkIntLtExpr (a : Expr) (b : Expr) : TranslateEnvT Expr := do
  return mkApp2 (← mkIntLtOp) a b

/-- Return Int `a ≤ b` and don't cache result. -/
def mkIntLeExpr (a : Expr) (b : Expr) : TranslateEnvT Expr := do
  return mkApp2 (← mkIntLeOp) a b

/-- `mkNatNegExpr n` constructs and cache the negation of a Nat literal expression, i.e.,
     Int.negSucc (Expr.lit (Literal.natVal (n - 1))`.
-/
def mkNatNegExpr (n : Nat) : TranslateEnvT Expr := do
  mkExpr (mkApp (← mkExpr (mkConst ``Int.negSucc)) (← mkNatLitExpr (n - 1)))

/- Given `e` of type `Bool`, return `b = e` but don't cache result.  -/
def mkEqBool (e : Expr) (b : Bool) : TranslateEnvT Expr := do
  return mkApp3 (← mkEqOp) (← mkBoolType) (← mkBoolLit b) e

/-- `evalBinIntOp f n1 n2 perform the following:
      - let r := f n1 n2
      - construct int literal for `r`
      - cache result and return r
-/
@[always_inline, inline]
def evalBinIntOp (f: Int -> Int -> Int) (n1 n2 : Int) : TranslateEnvT Expr :=
  mkIntLitExpr (f n1 n2)

/-- `mkStrLitExpr s` constructs `Expr.lit (Literal.strVal s)` and cache result. -/
def mkStrLitExpr (s : String) : TranslateEnvT Expr :=
  mkExpr (mkStrLit s)


/-- `mkDecidableConstraint e` constructs constraint [Decidable e] and cache the result. -/
def mkDecidableConstraint (e : Expr) (cacheDecidableCst := true) : TranslateEnvT Expr := do
  let decideCstr := mkApp (← mkDecidableConst) e
  if cacheDecidableCst then mkExpr decideCstr else return decideCstr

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

/-- Return the body in a sequence of forall / lambda. -/
def getForallLambdaBody (e : Expr) : Expr :=
 match e with
 | Expr.lam _ _ b _ => getForallLambdaBody b
 | Expr.forallE _ _ b .. => getForallLambdaBody b
 | _ => e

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
