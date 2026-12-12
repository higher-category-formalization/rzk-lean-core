import RzkCore.LockedReplay

/-!
# Ordered declarations with directed cube fields

One nonrecursive constructor with fields in the directed interval.
The modes belong to the declaration. A use supplies neither an alternative
layout nor a type in place of the cube. This is the cube-field fragment
of Rzk's checkDataConFieldLayers at 575d5954.
-/

namespace RzkCore.FullVerify.CubeFields

open Modal

structure Block where
  source : DeclarationId
  constructorName : String
  modes : List Mode
  deriving DecidableEq

def Block.names (b : Block) : List String :=
  PointData.generatedNames b.source.name [b.constructorName]

variable {L : UniverseLimits}

structure Entry (L : UniverseLimits) where
  block : Block
  formed : RealizedShape.Formation L ⟨[], [], []⟩ .interval .top

abbrev Prefix (L : UniverseLimits) := List (Entry L)

def names (prior : Prefix L) := prior.flatMap fun e => e.block.names

def separate (prior : Prefix L) (newNames : List String) : Bool :=
  newNames.all fun n => !(names prior).contains n

def ready (p : Locked.Prefix L) (prior : Prefix L) (b : Block) : Prop :=
  b.modes ≠ [] ∧ b.names.Nodup ∧ separate prior b.names ∧
    b.names.all (fun n => !n.isEmpty && !p.env.names.contains n) = true

instance (p : Locked.Prefix L) (prior : Prefix L) (b : Block) :
    Decidable (ready p prior b) := by unfold ready; infer_instance

def install (p : Locked.Prefix L) (prior : Prefix L) (b : Block) :
    Option (Prefix L) :=
  if h : RealizedShape.check L ⟨[], [], []⟩ .interval .top then
    if ready p prior b then
      some (⟨b, RealizedShape.formation (.boundedContext rfl .nil) h⟩ :: prior)
    else none
  else none

theorem installed {p : Locked.Prefix L} {prior next : Prefix L} {b : Block}
    (ok : install p prior b = some next) :
    ready p prior b ∧ ∃ formed, next = ⟨b, formed⟩ :: prior := by
  unfold install at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨by assumption, _, (Option.some.inj ok).symm⟩

/-- Cube slots count backwards through cube declarations only. -/
structure Applied (prior : Prefix L) (u : Locked.Use) where
  entry : Entry L
  resolved : prior[u.index]? = some entry
  named : entry.block.source = u.family
  plan : Match.Plan (.cubes entry.formed entry.block.constructorName entry.block.modes)
    u.mode u.locals u.input
  bounded : Locked.BoundedPlan plan

def applyAt (prior : Prefix L) (u : Locked.Use) : Except Locked.Error (Applied prior u) := do
  match found : prior[u.index]? with
  | none => throw .missing
  | some e =>
    if same : e.block.source = u.family then
      let src := Match.Source.cubes e.formed e.block.constructorName e.block.modes
      match Match.compile src u.mode u.locals u.input with
      | .error err => throw (.pattern err)
      | .ok plan =>
        let some safe := Locked.boundPlan plan | throw .height
        return ⟨e, found, same, plan, safe.down⟩
    else throw .wrongSource

end RzkCore.FullVerify.CubeFields
