import RzkCore.Bounded

/-!
# Checking supplied instances of schematic declarations

The source elaborator supplies the ordered prefix of meta-parameters and any
preceding ordinary parameters, the declared level parameters and constraints,
and a proposed raw core judgment. Referenced schema arguments take their kinds
from a supplied environment. The instance check verifies prefix saturation,
scope, and bounds for one valuation. Typing the ordinary arguments and binding
the result to the source and the checked declaration environment belong to the
typed verifier and the source correspondence work.
-/

namespace RzkCore

/-- The layer, or function kind, of an explicitly supplied schema argument. -/
inductive SchemaKind where
  | objectType
  | cube
  | tope
  | cubePoint
  | term
  | function : SchemaKind → SchemaKind → SchemaKind
  deriving Repr, DecidableEq

/-- Raw arguments and references to previously classified schema parameters. -/
inductive SchemaArg where
  | objectType : Expr → SchemaArg
  | cube : Cube → SchemaArg
  | tope : Tope → SchemaArg
  | cubePoint : CubeTerm → SchemaArg
  | term : Expr → SchemaArg
  | decl : Nat → SchemaArg
  deriving DecidableEq

/-- A reference obtains its kind from the environment, including when it is a family. -/
def SchemaArg.kind (env : List SchemaKind) : SchemaArg → Option SchemaKind
  | .objectType _ => some .objectType
  | .cube _ => some .cube
  | .tope _ => some .tope
  | .cubePoint _ => some .cubePoint
  | .term _ => some .term
  | .decl i => env[i]?

private def SchemaArg.checkScope (ctx : Context) : SchemaArg → Bool
  | .objectType A | .term A => A.checkScope ctx.cubes ctx.types.length
  | .cube _ | .decl _ => true
  | .tope φ => φ.checkScope ctx.cubes
  | .cubePoint t => (inferCubeType ctx.cubes t).isSome

/-- Pairwise kind agreement for the entire prefix, with no extra or missing arguments. -/
def SchemaArgsMatch (env : List SchemaKind) : List SchemaArg → List SchemaKind → Prop
  | [], [] => True
  | arg :: args, expected :: kinds => arg.kind env = some expected ∧ SchemaArgsMatch env args kinds
  | _, _ => False

private def checkSchemaArgs (env : List SchemaKind) : List SchemaArg → List SchemaKind → Bool
  | [], [] => true
  | arg :: args, expected :: kinds => decide (arg.kind env = some expected) &&
      checkSchemaArgs env args kinds
  | _, _ => false

private theorem checkSchemaArgs_iff {env : List SchemaKind} {args : List SchemaArg}
    {kinds : List SchemaKind} : checkSchemaArgs env args kinds = true ↔ SchemaArgsMatch env args kinds := by
  induction args generalizing kinds <;> cases kinds <;> simp_all [checkSchemaArgs, SchemaArgsMatch]

/-- Fixed declaration metadata. The source inventory includes levels used by premises
and dependencies, including successors required by universe formation. -/
structure SchemaSignature where
  arity : Nat
  constraints : List LevelConstraint
  levels : List Level
  parameterKinds : List SchemaKind

/-- One level assignment, one prefix application, and its proposed raw object judgment. -/
structure SchemaInstance where
  values : List Nat
  height : Nat
  args : List SchemaArg
  judgment : Judgment

/-- The valuation used by the object kernel. Scope checks rule out use of its default value. -/
def SchemaInstance.limits (inst : SchemaInstance) : UniverseLimits where
  arity := inst.values.length
  height := inst.height
  valuation i := inst.values[i]?.getD 0

private def Expr.levels : Expr → List Level
  | .var _ => []
  | .univ l => [l]
  | .unitType | .unit | .recBot => []
  | .recOr _ a _ b => a.levels ++ b.levels
  | .idElim A a B d y p => A.levels ++ a.levels ++ B.levels ++ d.levels ++ y.levels ++ p.levels
  | .pi A B | .lam A B | .app A B | .sigma A B | .pair A B | .restrict A _ B =>
      A.levels ++ B.levels
  | .id A B C | .coerce A B C => A.levels ++ B.levels ++ C.levels
  | .fst A | .snd A | .refl A | .shapePi _ _ A | .shapeLam _ _ A | .shapeApp A _
  | .modal _ A | .modIntro _ A => A.levels

private def SchemaArg.levels : SchemaArg → List Level
  | .objectType A | .term A => A.levels
  | _ => []

/-- The local context of any raw judgment. -/
def Judgment.context : Judgment → Context
  | .isContext ctx | .isType ctx _ _ | .hasType ctx _ _ | .convType ctx _ _
  | .convTerm ctx _ _ _ | .typeEq ctx _ _ _ | .termEq ctx _ _ _ | .subType ctx _ _ _ => ctx

/-- The levels written in the judgment and its local telescope. -/
def Judgment.levels (j : Judgment) : List Level :=
  let telescopeLevels := j.context.types.flatMap fun (_, A) => A.levels
  telescopeLevels ++ match j with
    | .isContext _ => []
    | .isType _ A l => l :: A.levels
    | .hasType _ t A | .convType _ t A => t.levels ++ A.levels
    | .typeEq _ A B l => A.levels ++ B.levels ++ [l]
    | .convTerm _ t u A | .termEq _ t u A | .subType _ t u A => t.levels ++ u.levels ++ A.levels

/-- Check the raw context and the scope of the expressions in the judgment. -/
def Judgment.checkObjectScope (j : Judgment) : Bool :=
  let ctx := j.context
  let check (e : Expr) := e.checkScope ctx.cubes ctx.types.length
  ctx.checkScope && match j with
    | .isContext _ => true
    | .isType _ A _ => check A
    | .hasType _ t A | .convType _ t A => check t && check A
    | .typeEq _ A B _ => check A && check B
    | .convTerm _ t u A | .termEq _ t u A | .subType _ t u A => check t && check u && check A

/-- Levels explicitly supplied by the declaration and occurring in the raw instance. -/
def SchemaInstance.usedLevels (sig : SchemaSignature) (inst : SchemaInstance) : List Level :=
  sig.levels ++ inst.judgment.levels ++ inst.args.flatMap SchemaArg.levels

/-- Admissibility at the particular assignment supplied with this instance. -/
def SchemaInstance.LevelsAdmissible (sig : SchemaSignature) (inst : SchemaInstance) : Prop :=
  inst.values.length = sig.arity ∧
    (∀ c ∈ sig.constraints, c.WellScoped sig.arity ∧ c.holds inst.limits.valuation) ∧
    (∀ l ∈ inst.usedLevels sig, l.WellScoped sig.arity) ∧
    LevelsFit inst.limits.valuation inst.height (inst.usedLevels sig)

/-- Saturation and structural scope of a raw object instance, including the supplied bounds.
A later checker must establish `Derivable inst.limits inst.judgment`. -/
structure SchemaInstance.Admissible (env : List SchemaKind) (sig : SchemaSignature)
    (inst : SchemaInstance) : Prop where
  levels : inst.LevelsAdmissible sig
  argumentsMatch : SchemaArgsMatch env inst.args sig.parameterKinds
  argumentsScoped : inst.args.all (SchemaArg.checkScope inst.judgment.context) = true
  judgmentScoped : inst.judgment.checkObjectScope = true

/-- Check one explicit application of a schema prefix and one level assignment. -/
def SchemaInstance.check (env : List SchemaKind) (sig : SchemaSignature) (inst : SchemaInstance) : Bool :=
  (decide (inst.values.length = sig.arity) &&
    checkUniverseBounds sig.arity inst.limits.valuation sig.constraints inst.height (inst.usedLevels sig)) &&
    checkSchemaArgs env inst.args sig.parameterKinds &&
    inst.args.all (SchemaArg.checkScope inst.judgment.context) && inst.judgment.checkObjectScope

/-- Accepted instances satisfy the declaration bounds and have a complete, kind-correct prefix. -/
theorem SchemaInstance.check_iff {env : List SchemaKind} {sig : SchemaSignature} {inst : SchemaInstance} :
    inst.check env sig = true ↔ inst.Admissible env sig := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, checkUniverseBounds_iff, checkSchemaArgs_iff]
  constructor
  · rintro ⟨⟨⟨hlevels, hp⟩, ha⟩, hj⟩
    exact ⟨hlevels, hp, ha, hj⟩
  · intro h
    exact ⟨⟨⟨h.levels, h.argumentsMatch⟩, h.argumentsScoped⟩, h.judgmentScoped⟩

/-- A uniform result about a schema must cover every admissible instance. -/
def SchemaSignature.ForEveryInstance (sig : SchemaSignature) (env : List SchemaKind)
    (P : SchemaInstance → Prop) : Prop :=
  ∀ inst, inst.Admissible env sig → P inst

private def levelSchema : SchemaSignature where
  arity := 1
  constraints := [.le (.var 0) (.succ .zero)]
  levels := [.var 0, .succ (.var 0)]
  parameterKinds := [.objectType]

private def levelInstance (value : Nat) : SchemaInstance where
  values := [value]
  height := 3
  args := [.objectType (.univ (.var 0))]
  judgment := .isType ⟨[], [], []⟩ (.univ (.var 0)) (.succ (.var 0))

-- Two different admissible assignments to a single polymorphic declaration.
example : (levelInstance 0).check [] levelSchema = true := rfl
example : (levelInstance 1).check [] levelSchema = true := rfl
example : ({ levelInstance 2 with height := 4 }).check [] levelSchema = false := rfl
example : ({ levelInstance 1 with height := 2 }).check [] levelSchema = false := rfl

example : ({ levelInstance 0 with
    judgment := .isType ⟨[], [], []⟩ (.univ (.var 1)) (.succ (.var 0)) }).check [] levelSchema =
      false := rfl

example : Derivable (levelInstance 1).limits (levelInstance 1).judgment :=
  Derivable.univForm (.boundedContext rfl .nil) ⟨by
    change 0 < 1
    decide, by decide⟩

-- Reduced from #547's `extext` at 0/4: the prefix binds a cube, two tope
-- families, and a type family. The reduction replaces the ordinary suffix by Unit.
-- A named full schema can occupy a function-kind parameter. Object use consumes
-- the four parameters first, leaving the ordinary suffix for the object verifier.
private def topeFamily := SchemaKind.function .cubePoint .tope
private def typeFamily := SchemaKind.function .cubePoint .objectType
private def extextPrefix : List SchemaKind := [.cube, topeFamily, topeFamily, typeFamily]
private def extextKind : SchemaKind := extextPrefix.foldr SchemaKind.function .term

private def reducedInstance (args : List SchemaArg) : SchemaInstance where
  values := []
  height := 2
  args := args
  judgment := .isType ⟨[], [], []⟩ (.univ .zero) (.succ .zero)

example : (reducedInstance [.decl 0]).check [extextKind] ⟨0, [], [], [.objectType]⟩ = false := rfl
example : (reducedInstance [.decl 0]).check [extextKind] ⟨0, [], [], [extextKind]⟩ = true := rfl
example : (reducedInstance []).check [extextKind] ⟨0, [], [], extextPrefix⟩ = false := rfl
example : (reducedInstance [.cube .interval, .decl 0, .decl 0, .decl 1]).check
    [topeFamily, typeFamily] ⟨0, [], [], extextPrefix⟩ = true := rfl

end RzkCore
