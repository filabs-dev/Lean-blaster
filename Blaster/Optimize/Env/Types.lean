import Lean
import Blaster.Optimize.Expr
import Blaster.Optimize.MatchInfo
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

abbrev HashConsMap := Std.HashMap SharedExpr Lean.Expr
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


structure CommonExpr where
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
  instBEqNat : Expr
  instBEqOfDecEq : Expr
  instBEqOfDecEqNat : Expr
  instDecEqNat : Expr
  instIntLt : Expr
  instLTInt : Expr
  instLTNat : Expr
  instNatBeq : Expr
  instNatLt : Expr
  intType : Expr
  intAdd : Expr
  intEDiv : Expr
  intEMod : Expr
  intFDiv : Expr
  intFMod : Expr
  intLt : Expr
  intMul : Expr
  intNeg : Expr
  intNegSucc : Expr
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
  commonExpr : CommonExpr

private def mkCommonExpr : CommonExpr :=
  let le := mkConst ``LE.le [levelZero]
  let lt := mkConst ``LT.lt [levelZero]
  let intType := mkConst ``Int
  let instBEqOfDecEq := mkConst ``instBEqOfDecidableEq [levelZero]
  let instDecEqNat := mkConst ``instDecidableEqNat
  let instLTInt := mkConst ``Int.instLTInt
  let instIntLt := mkApp lt intType
  let beq := mkConst ``BEq.beq [levelZero]
  let natType := mkConst ``Nat
  let instBEqOfDecEqNat := mkApp instBEqOfDecEq natType
  let instBEqNat := mkApp instBEqOfDecEqNat instDecEqNat
  let instNatBeq := mkApp beq natType
  let instNatLt := mkApp lt natType
  let instLTNat := mkConst ``instLTNat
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
  , instBEqNat
  , instBEqOfDecEq
  , instBEqOfDecEqNat
  , instDecEqNat
  , instIntLt
  , instLTInt
  , instLTNat
  , instNatBeq
  , instNatLt
  , intType
  , intAdd := mkConst ``Int.add
  , intEDiv := mkConst ``Int.ediv
  , intEMod := mkConst ``Int.emod
  , intFDiv := mkConst ``Int.fdiv
  , intFMod := mkConst ``Int.fmod
  , intLt := mkApp instIntLt instLTInt
  , intMul := mkConst ``Int.mul
  , intNeg := mkConst ``Int.neg
  , intNegSucc := mkConst ``Int.negSucc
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
  , natBEqInst := mkApp instNatBeq instBEqNat
  , natBle := mkConst ``Nat.ble
  , natBlt := mkConst ``Nat.blt
  , natDiv := mkConst ``Nat.div
  , natLt := mkApp instNatLt instLTNat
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
    commonExpr := mkCommonExpr
  }

structure LocalDeclContext where
  /-- local lean context updated when optimizing lambda and forall expression -/
  ctx : LocalContext

  /-- local instances  updated when optimizing lambda and forall expression -/
  localInsts : LocalInstances
deriving Inhabited

/-- Type defining the environment used when optimizing a lean theorem. -/
structure OptimizeEnv where
  /-- Cache use for hashconsing expressions -/
  hashConsCache : HashConsMap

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
     List.foldr (fun (c : Expr) s => s.insert c c) (Std.HashMap.emptyWithCapacity 2048)
     [ memCache.commonExpr.beq
     , memCache.commonExpr.blasterDite
     , memCache.commonExpr.blasterDecide
     , memCache.commonExpr.boolType
     , memCache.commonExpr.boolTrue
     , memCache.commonExpr.boolFalse
     , memCache.commonExpr.boolNot
     , memCache.commonExpr.boolOr
     , memCache.commonExpr.boolAnd
     , memCache.commonExpr.eq
     , memCache.commonExpr.inhabited
     , memCache.commonExpr.instBEqNat
     , memCache.commonExpr.instBEqOfDecEq
     , memCache.commonExpr.instBEqOfDecEqNat
     , memCache.commonExpr.instDecEqNat
     , memCache.commonExpr.instIntLt
     , memCache.commonExpr.instLTInt
     , memCache.commonExpr.instLTNat
     , memCache.commonExpr.instNatBeq
     , memCache.commonExpr.instNatLt
     , memCache.commonExpr.intType
     , memCache.commonExpr.intAdd
     , memCache.commonExpr.intEDiv
     , memCache.commonExpr.intEMod
     , memCache.commonExpr.intFDiv
     , memCache.commonExpr.intFMod
     , memCache.commonExpr.intLt
     , memCache.commonExpr.intMul
     , memCache.commonExpr.intNeg
     -- Uncomment for hashconscache
     -- , memCache.commonExpr.intNegSucc
     , memCache.commonExpr.intOfNat
     , memCache.commonExpr.intPow
     , memCache.commonExpr.intSub
     , memCache.commonExpr.intTDiv
     , memCache.commonExpr.intTMod
     , memCache.commonExpr.intToNat
     , memCache.commonExpr.le
     , memCache.commonExpr.lt
     , memCache.commonExpr.ltCstr
     , memCache.commonExpr.lawfulBEq
     , memCache.commonExpr.natAdd
     , memCache.commonExpr.natBeq
     , memCache.commonExpr.natBEqInst
     , memCache.commonExpr.natBle
     , memCache.commonExpr.natBlt
     , memCache.commonExpr.natDiv
     , memCache.commonExpr.natLt
     , memCache.commonExpr.natMod
     , memCache.commonExpr.natMul
     , memCache.commonExpr.natPow
     , memCache.commonExpr.natSub
     , memCache.commonExpr.natType
     , memCache.commonExpr.notFalse
     , memCache.commonExpr.propAnd
     , memCache.commonExpr.propFalse
     , memCache.commonExpr.propNot
     , memCache.commonExpr.propOr
     , memCache.commonExpr.propTrue
     , memCache.commonExpr.propType
     , memCache.commonExpr.trueIntro
     ]
   { hashConsCache := Std.HashMap.emptyWithCapacity,
     globalRewriteCache,
     localRewriteCache := Std.HashMap.emptyWithCapacity,
     synthInstanceCache := Std.HashMap.emptyWithCapacity,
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

@[inline] def modifyOptEnv (f : OptimizeEnv → OptimizeEnv) : TranslateEnvT Unit :=
  modify fun ⟨s, o⟩ => ⟨s, f o⟩

/-- Update global rewrite cache with `a := b`. -/
@[inline] def updateGlobalRewriteCache (a : Expr) (b : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, globalRewriteCache, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, globalRewriteCache.insert a b, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Update local rewrite cache with `a := b`. -/
@[inline] def updateLocalRewriteCache (a : Expr) (b : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, localRewriteCache, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, localRewriteCache.insert a b, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Update both global and local rewrite caches with `a := b`. -/
@[inline] def updateRewriteCaches (a : Expr) (b : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, globalRewriteCache, localRewriteCache, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, globalRewriteCache.insert a b, localRewriteCache.insert a b, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

/-- Update synthesize decidable instance cache with `a := b`. -/
@[always_inline, inline]
def updateSynthCache (a : Expr) (b : Option Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, synthInstanceCache, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, o3, synthInstanceCache.insert a b, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

@[always_inline, inline]
def updateHypothesis (h : HypothesisContext) (localCache : RewriteCacheMap) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, _, o3, o4, o5, o6, o7, _, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, localCache, o3, o4, o5, o6, o7, h, o9, o10, o11, o12, o13, o14, o15⟩

@[always_inline, inline]
def updateEqualityMap (lhs : Expr) (rhs : Expr) : TranslateEnvT Unit := do
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, o7, o8, ⟨hypothesisMap, equalityMap⟩, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, o3, o4, o5, o6, o7, o8, ⟨hypothesisMap, equalityMap.insert lhs rhs⟩, o9, o10, o11, o12, o13, o14, o15⟩

@[always_inline, inline]
def updateLocalContext (h : LocalDeclContext) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, _, o14, o15⟩ =>
                   ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, h, o14, o15⟩

@[always_inline, inline]
def assignMVar (mvar : Expr) (val : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, mAssignments⟩ =>
                   ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, mAssignments.insert mvar val⟩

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
@[inline] def updateRecFunInst (f : Expr) (fbody : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, recFunInstCache, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, o3, o4, o5, recFunInstCache.insert f fbody, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩

@[inline] def updateRecFunMap (body : Expr) (f : Expr) : TranslateEnvT Unit :=
  modifyOptEnv fun ⟨o1, o2, o3, o4, o5, o6, o7, recFunMap, o9, o10, o11, o12, o13, o14, o15⟩ =>
                   ⟨o1, o2, o3, o4, o5, o6, o7, recFunMap.insert body f, o9, o10, o11, o12, o13, o14, o15⟩

/-- Return the current analysis Step -/
@[always_inline, inline]
def getCurrentDepth : TranslateEnvT Nat :=
  return (← get).optEnv.options.mcDepth

/-- set restart flag to `true`. -/
@[always_inline, inline]
def setRestart : TranslateEnvT Unit :=
  modify (fun env => { env with optEnv.restart := true })

/-- reset restart flag to `false`. -/
@[always_inline, inline]
def resetRestart : TranslateEnvT Unit :=
  modify (fun env => { env with optEnv.restart := false })

/-- Return the restart flag. -/
@[always_inline, inline]
def isRestart : TranslateEnvT Bool :=
  return (← get).optEnv.restart

/-- set optimize option `normalizeFunCall` to `b`. -/
@[always_inline, inline]
def setNormalizeFunCall (b : Bool) : TranslateEnvT Unit :=
  modify (fun env => { env with optEnv.options.normalizeFunCall := b })

/-- set optimize option `inFunApp` to `b`. -/
@[always_inline, inline]
def setInFunApp (b : Bool) : TranslateEnvT Unit :=
  modify (fun env => { env with optEnv.options.inFunApp := b })

/-- Return `true` if optimize option `inFunApp` is set to `true`. -/
@[always_inline, inline]
def isInFunApp : TranslateEnvT Bool :=
  return (← get).optEnv.options.inFunApp

@[always_inline, inline]
def getMatchContext : TranslateEnvT MatchNotEqPatternMap :=
  return (← get).optEnv.matchInContext


@[always_inline, inline]
def mkLocalContext : MetaM LocalDeclContext :=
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

/-- Return `true` if optimize option `normalizeFunCall` is set to `true`. -/
def isOptimizeRecCall : TranslateEnvT Bool :=
  return (← get).optEnv.options.normalizeFunCall

@[always_inline, inline]
def findGlobalCache (a : Expr) (env : TranslateEnv) : Option Expr :=
  env.optEnv.globalRewriteCache.get? a

@[always_inline, inline]
def findLocalCache (a : Expr) (env : TranslateEnv) : Option Expr :=
  env.optEnv.localRewriteCache.get? a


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


/-- Return cached `Bool` type. -/
def mkBoolType : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.boolType

/-- Return cached `true` boolean constructort. -/
def mkBoolTrue : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.boolTrue

/-- Return cached `false` boolean constructor. -/
def mkBoolFalse : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.boolFalse

/-- Given `b` a boolean value return the corresponding
    boolean constructor expression and cache result.
-/
def mkBoolLit (b : Bool) : TranslateEnvT Expr :=
  if b then mkBoolTrue else mkBoolFalse

/-- Return `not` boolean operator and cache result. -/
def mkBoolNotOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.boolNot

/-- Return `or` boolean operator and cache result. -/
def mkBoolOrOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.boolOr

/-- Return `and` boolean operator and cache result. -/
def mkBoolAndOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.boolAnd

/-- Return `Prop` type and cache result. -/
def mkPropType : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.propType

/-- Return `True` Prop and cache result. -/
def mkPropTrue : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.propTrue

/-- Return `False` Prop and cache result. -/
def mkPropFalse : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.propFalse

/-- Given `b` a boolean value return the corresponding
    propositional expression and cache result.
-/
def mkPropLit (b : Bool) : TranslateEnvT Expr :=
  if b then mkPropTrue else mkPropFalse

/-- Return `Not` operator and cache result. -/
def mkPropNotOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.propNot

/-- Return `Or` operator and cache result. -/
def mkPropOrOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.propOr

/-- Return `And` operator and cache result. -/
def mkPropAndOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.propAnd


/-- Return `BEq.beq` operator and cache result. -/
def mkBeqOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.beq

/-- Return `Eq` operator and cache result. -/
def mkEqOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.eq

/-- Return `Blaster.dite'` operator and cache result. -/
def mkBlasterDIteOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.blasterDite


/-- Return `LE.le` operator and cache result. -/
def mkLeOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.le

/-- Return `LT` const expression and cache result. -/
def mkLTConst : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.ltCstr


/-- Return `LT.lt` operator and cache result. -/
def mkLtOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.lt

/-- Return `Decidable` const expression and cache result. -/
def mkDecidableConst : TranslateEnvT Expr := mkExpr (mkConst ``Decidable)

/-- Return `Decidable` const expression and cache result. -/
def mkDecidableEqConst : TranslateEnvT Expr := mkExpr (mkConst ``DecidableEq)

/-- Return `Blaster.decide'` const expression and cache result. -/
def mkBlasterDecideConst : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.blasterDecide

/-- Return `Inhabited` const expression and cache result. -/
def mkInhabitedConst : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.commonExpr.inhabited

/-- Return `LawfulBEq` const expression and cache result. -/
def mkLawfulBEqConst : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.commonExpr.lawfulBEq

/-- Return `True.intro` const expression and cache result. -/
def mkTrueIntro : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.commonExpr.trueIntro

/-- Return `not_false` const expression and cache result. -/
def mkNotFalse : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.commonExpr.notFalse

/-- Return `of_decide_eq_true` const expression and cache result. -/
def mkOfDecideEqTrue : TranslateEnvT Expr := mkExpr (mkConst ``of_decide_eq_true)

/-- Return `of_decide_eq_false` const expression and cache result. -/
def mkOfDecideEqFalse : TranslateEnvT Expr := mkExpr (mkConst ``of_decide_eq_false)

/-- Return `Eq.refl` const expression and cache result. -/
def mkEqRefl : TranslateEnvT Expr := mkExpr (mkConst ``Eq.refl [levelOne])

/-- Return `Nat` Type and cache result. -/
def mkNatType : TranslateEnvT Expr :=
    return (← get).optEnv.memCache.commonExpr.natType

/-- Create a `Nat.add` operator expression and cache result. -/
def mkNatAddOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natAdd

/-- Create a `Nat.sub` operator expression and cache result. -/
def mkNatSubOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natSub

/-- Create a `Nat.mul` operator expression and cache result. -/
def mkNatMulOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natMul

/-- Creata a `Nat.div` operator expression and cache result. -/
def mkNatDivOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natDiv

/-- Create a `Nat.mod` operator expression and cache result. -/
def mkNatModOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natMod

/-- Create a `Nat.pow` operator expression and cache result. -/
def mkNatPowOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natPow

/-- Return cached `Nat.beq` operator -/
def natBeq : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natBeq

/-- Return cached `Nat.ble` operator -/
def natBle : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.commonExpr.natBle

/-- Return `Nat.blt` operator and cache result. -/
def mkNatBltOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.commonExpr.natBlt

/-- Return `Int` Type and cache result. -/
def mkIntType : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.commonExpr.intType

/-- Return `Int.add` operator and cache result. -/
def mkIntAddOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.commonExpr.intAdd

/-- Return `Int.mul` operator and cache result. -/
def mkIntMulOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.commonExpr.intMul


/-- Create an `Int.pow` operator expression and cache result. -/
def mkIntPowOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.commonExpr.intPow


/-- Create an `Int.ediv` operator expression and cache result. -/
def mkIntEDivOp : TranslateEnvT Expr :=
 return (← get).optEnv.memCache.commonExpr.intEDiv

/-- Create an `Int.emod` operator expression and cache result. -/
def mkIntEModOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intEMod

/-- Return `Int.fdiv` operator and cache result. -/
def mkIntFDivOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intFDiv

/-- Return `Int.fmod` operator and cache result. -/
def mkIntFModOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intFMod

/-- Return `Int.tdiv` operator and cache result. -/
def mkIntTDivOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intTDiv

/-- Return `Int.tmod` operator and cache result. -/
def mkIntTModOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intTMod

/-- Return `Int.neg` operator and cache result. -/
def mkIntNegOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intNeg

/-- Return `Int.ofNat` constructor and cache result. -/
def mkIntOfNat : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intOfNat

/-- Return `Int.negSucc` constructor and cache result. -/
def mkIntNegSucc : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intNegSucc

/-- Return `Int.toNat` operator and cache result. -/
def mkIntToNatOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intToNat

/-- `mkAppExpr f #[a₀, ..., aₙ]` constructs the application `f a₀ ... aₙ` and cache the result. -/
def mkAppExpr (f : Expr) (args: Array Expr) : TranslateEnvT Expr :=
  mkExpr (mkAppN f args)

/-- Return "==" Nat operator and cache result. -/
def mkNatBEqOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natBEqInst

/-- Return the `<` Nat operator and cache result. -/
def mkNatLtOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.natLt

/-- Return the `<` Int operator and cache result. -/
def mkIntLtOp : TranslateEnvT Expr :=
  return (← get).optEnv.memCache.commonExpr.intLt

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
  | Int.negSucc n => mkExpr (mkApp (← mkIntNegSucc) (← mkNatLitExpr n))

/-- Return Int `a = b` and don't cache result. -/
def mkIntEqExpr (a : Expr) (b : Expr) : TranslateEnvT Expr := do
  return mkApp3 (← mkEqOp) (← mkIntType) a b

/-- Returns Int `a < b` and don't cache result. -/
def mkIntLtExpr (a : Expr) (b : Expr) : TranslateEnvT Expr := do
  return mkApp2 (← mkIntLtOp) a b

/-- `mkNatNegExpr n` constructs and cache the negation of a Nat literal expression, i.e.,
     Int.negSucc (Expr.lit (Literal.natVal (n - 1))`.
-/
def mkNatNegExpr (n : Nat) : TranslateEnvT Expr := do
  mkExpr (mkApp (← mkIntNegSucc) (← mkNatLitExpr (n - 1)))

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


end Blaster.Optimize
