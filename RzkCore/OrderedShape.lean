import RzkCore.LockedReplay

/-!
# Guarded Shape matches against an ordered declaration history

Rzk 575d5954, Decl.hs (bindElims), Decl/Data.hs and Judgements.hs.
The single Shape declaration fixes a context, cube and guard. Each
ordinary match specializes the earlier named family and method at the
same finite valuation, before substituting the point argument.
-/

namespace RzkCore.FullVerify.Shapes

open RealizedShape

variable {L : UniverseLimits}

/-- Use the same zero extension of a finite valuation as SchemaInstance. -/
def values (L : UniverseLimits) := List.ofFn fun i : Fin L.arity => L.valuation i

def bounds (L : UniverseLimits) : UniverseLimits :=
  ⟨(values L).length, fun i => (values L)[i]?.getD 0, L.height⟩

theorem bounds_agree (L : UniverseLimits) :
    (bounds L).arity = L.arity ∧ (bounds L).height = L.height ∧
      ∀ i < L.arity, (bounds L).valuation i = L.valuation i := by
  refine ⟨by simp [bounds, values], rfl, fun i hi => ?_⟩
  simp [bounds, values, hi]

structure Block where
  owner : DeclarationId
  ctx : Context
  cube : Cube
  guard : Tope
  contextProof : Proof

structure Entry (L : UniverseLimits) where
  block : Block
  owner : block.owner.name = "Shape"
  formed : Formation (bounds L) block.ctx block.cube block.guard

def separate (prior : Option (Entry L)) (xs : List String) : Bool :=
  prior.isNone || xs.all fun n => !RealizedShape.names.contains n

inductive Error where
  | duplicate | name | context | declaration | missing | signature
  | family | method | pattern | goal
  deriving DecidableEq, Repr

def install (p : Locked.Prefix L) (prior : Option (Entry L)) (b : Block) :
    Except Error (Entry L) := do
  if prior.isSome then throw .duplicate
  if hn : b.owner.name = "Shape" then
    if ctx : (checker (bounds L)).verify (.isContext b.ctx) b.contextProof then
      if ok : checkDeclaration p.env b.ctx b.cube b.guard then
        have small : check (bounds L) b.ctx b.cube b.guard :=
          (Bool.and_eq_true_iff.mp ok).1
        return ⟨b, hn, formation ((checker _).sound ctx) small⟩
      else throw .declaration
    else throw .context
  else throw .name

theorem installed {p : Locked.Prefix L} {prior b e} (ok : install p prior b = .ok e) :
    prior = none ∧ e.block = b ∧ checkDeclaration p.env b.ctx b.cube b.guard := by
  cases prior with
  | some => change Except.error Error.duplicate = Except.ok e at ok; contradiction
  | none =>
    simp [install] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl, rfl, by assumption⟩

structure Use where
  request : ShapeMatch
  compute : Bool
  goal : Judgment

def Use.family (u : Use) : DeclarationUse :=
  let q := u.request
  ⟨q.family, .isType (u.goal.context.withCubeGuard q.point.cube q.point.guard) q.point.family .zero⟩

def Use.method (u : Use) : DeclarationUse :=
  let q := u.request
  ⟨q.method, .hasType (u.goal.context.withCubeGuard q.point.cube q.point.guard)
    q.point.body q.point.family⟩

/-- In a computation both lookups belong to the conversion dependencies. -/
def Use.dependencies (u : Use) : List DeclarationUse × List DeclarationUse :=
  let deps := [u.family, u.method]
  if u.compute then ([], deps) else (deps, [])

def resolves (L : UniverseLimits) (ds : List CheckedDeclaration) (r : DeclarationUse) : Bool :=
  decide (r.key.levelValues = values L ∧ r.key.height = L.height) &&
    ds.any fun d => decide (d.key = r.key ∧ d.declaration.instanceData.judgment = r.expected)

variable {ds : List CheckedDeclaration} {r : DeclarationUse}

theorem resolved (ok : resolves L ds r) (history : ∀ d ∈ ds, Proven d) :
    Derivable (bounds L) r.expected := by
  simp only [resolves, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  obtain ⟨⟨v, h⟩, d, mem, key, j⟩ := ok
  rw [← key] at v h
  have eq : bounds L = d.declaration.instanceData.limits := by
    change d.declaration.instanceData.values = _ at v
    change d.declaration.instanceData.height = _ at h
    simp only [bounds, SchemaInstance.limits, v, h]
  rw [eq, ← j]
  exact history d mem

def agrees (b : Block) (u : Use) : Prop :=
  u.request.owner = b.owner ∧ u.goal.context = b.ctx ∧
    u.request.point.cube = b.cube ∧ u.request.point.guard = b.guard

instance (b : Block) (u : Use) : Decidable (agrees b u) := by unfold agrees; infer_instance

structure Applied (ds : List CheckedDeclaration) (prior : Option (Entry L)) (u : Use) : Prop where
  installed : ∃ e, prior = some e ∧ agrees e.block u
  family : resolves L ds u.family
  method : resolves L ds u.method
  typed : (∀ d ∈ ds, Proven d) → Derivable (bounds L) u.goal

def applyAt (ds : List CheckedDeclaration) (prior : Option (Entry L)) (u : Use) :
    Except Error (PLift (Applied ds prior u)) := do
  match found : prior with
  | none => throw .missing
  | some e =>
    if sig : agrees e.block u then
      if fam : resolves L ds u.family then
        if meth : resolves L ds u.method then
          match u.request.plan u.compute (bounds L) ds u.goal.context with
          | none => throw .pattern
          | some plan =>
            if exactGoal : plan.goal = u.goal then
              if args : plan.premises = [.isContext u.goal.context, u.family.expected, u.method.expected] then
                return ⟨⟨⟨e, found, sig⟩, fam, meth, fun history => by
                  rw [← exactGoal]
                  apply plan.derive
                  rw [args]
                  exact ⟨sig.2.1.symm ▸ e.formed.context, resolved fam history,
                    resolved meth history, trivial⟩⟩⟩
              else throw .pattern
            else throw .goal
        else throw .method
      else throw .family
    else throw .signature

end RzkCore.FullVerify.Shapes
