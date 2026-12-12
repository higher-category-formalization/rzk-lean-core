import Semantics.DependentValidity
import Semantics.ImplicitCoercions

/-!
# Substitution and retyping at a common value

A model supplies a natural encoding faithful on each fiber. Its inclusions
must preserve this encoding where the same raw term can have both types.
Neither a judgment of subtyping nor an arbitrary morphism implies this law.

The pairing equations below compute the values of *telescope lookups*.
They are semantic substitution steps. The structural substitution theorem
for raw expressions and construction of a full model are separate tasks.
-/

namespace Semantics

namespace SectionValues

variable {M : SplitComprehensionCat} {P : Comprehension M} (V : SectionValues P)
  {Γ Δ : M.Ctx} {A B : M.Ty Δ}

theorem encode_transport (e : A = B) (a : Section M A) :
    V.encode (a.transport e) = V.encode a := by
  cases e
  rfl

/-- Substitution at the newest variable recovers the supplied section's value. -/
theorem read_pair_zero (tel : InterpretedTelescope M Δ) (σ : M.Subst Γ Δ)
    (a : Section M (M.reindexTy σ A)) :
    (V.read (tel.extend A) 0).map (V.pull (P.pair σ A a).val) = some (V.encode a) := by
  change some (V.pull (P.pair σ A a).val (V.encode (P.generic A))) = _
  rw [← V.natural]
  exact congrArg some ((V.encode_transport _ _).symm.trans
    (congrArg (fun x => V.encode x) (P.reindex_generic_pair σ A a)))

/-- Substitution at every older index uses the prefix substitution. The equation
includes indices outside the telescope, for which both sides are undefined. -/
theorem read_pair_succ (tel : InterpretedTelescope M Δ) (σ : M.Subst Γ Δ)
    (a : Section M (M.reindexTy σ A)) (i : Nat) :
    (V.read (tel.extend A) (i+1)).map (V.pull (P.pair σ A a).val) =
      (V.read tel i).map (V.pull σ) := by
  unfold read
  rw [InterpretedTelescope.lookup]
  cases tel.lookup P i with
  | none => rfl
  | some b =>
    change some (V.pull (P.pair σ A a).val (V.encode (P.reindex (M.proj A) b.2))) = _
    rw [V.natural, ← V.pull_comp, (P.pair σ A a).property]
    rfl

/-- A specified map that leaves the underlying value unchanged. -/
def Preserves (f : M.TyHom A B) : Prop :=
  ∀ a : Section M A, V.encode (P.mapSection f a) = V.encode a

/-- Coherence here concerns the induced actions on sections. No faithfulness of
the comprehension functor on abstract type morphisms is assumed. -/
theorem actions_agree {f g : M.TyHom A B} (hf : V.Preserves f) (hg : V.Preserves g)
    (a : Section M A) : P.mapSection f a = P.mapSection g a :=
  V.faithful ((hf a).trans (hg a).symm)

/-- A genuine section of the restricted type is required. A morphism in
the forgetting direction alone gives no section in the other direction. -/
theorem restrict_subst (σ : M.Subst Γ Δ) {forget : M.TyHom B A}
    (incl : V.Preserves forget) {a : Section M A} (b : Section M B)
    (agrees : P.mapSection forget b = a) {r : Option (V.Value Δ)}
    (ha : r = some (V.encode a)) :
    r.map (V.pull σ) = some (V.encode (P.reindex σ b)) := by
  rw [ha, V.natural, ← agrees, incl]
  rfl

/-- Partial semantic realization. This uses choice only to extract the unique
section when it exists. It is not a rule of the executable checker. -/
noncomputable def realize (A : M.Ty Δ) (r : Option (V.Value Δ)) : Option (Section M A) := by
  classical
  exact if h : ∃ a : Section M A, r = some (V.encode a) then some h.choose else none

theorem realize_iff {a : Section M A} {r : Option (V.Value Δ)} :
    V.realize A r = some a ↔ r = some (V.encode a) := by
  unfold realize
  split
  next h =>
    constructor
    · intro e
      exact h.choose_spec.trans (congrArg (fun x => some (V.encode x)) (Option.some.inj e))
    · intro e
      exact congrArg some (V.faithful (Option.some.inj (h.choose_spec.symm.trans e)))
  next h =>
    exact ⟨fun e => (nomatch e), fun e => (h ⟨a, e⟩).elim⟩

end SectionValues

namespace PartialInterpretation

open RzkCore

variable {M : CCTTWithShapes} {L : UniverseLimits} (I : PartialInterpretation M L)
  {ctx : Context} {G : InterpretedContext M.toSplitComprehensionCat} {t A B : Expr}

/-- A single partial value accounts for all typings of this occurrence.
The equivalence quantifies over actual sections, without any typing premise. -/
structure Evaluates (ctx : Context) (G : InterpretedContext M.toSplitComprehensionCat)
    (t : Expr) (r : Option (I.values.Value G.1)) : Prop where
  factor : ∀ {X : M.Ty G.1} (a : Section M.toSplitComprehensionCat X),
    I.TermDenotes ctx G X t a ↔ r = some (I.values.encode a)

theorem evaluates_var (ctx : Context) (G : InterpretedContext M.toSplitComprehensionCat)
    (i : Nat) : I.Evaluates ctx G (.var i) (I.values.read G.2 i) :=
  ⟨fun _ => Iff.rfl⟩

/-- The evaluator for constructors other than variables cannot see the
expected type. Variables always read the interpreted telescope. -/
abbrev OtherValues := Context → (G : InterpretedContext M.toSplitComprehensionCat) →
  Expr → Option (I.values.Value G.1)

def value (eval : I.OtherValues) (ctx : Context)
    (G : InterpretedContext M.toSplitComprehensionCat) : Expr → Option (I.values.Value G.1)
  | .var i => I.values.read G.2 i
  | t => eval ctx G t

/-- Obtain the expected-type API from a model's common-value evaluator. -/
noncomputable def withEvaluator (eval : I.OtherValues) : PartialInterpretation M L :=
  { I with interpOtherTerm := fun ctx G X t => I.values.realize X (eval ctx G t) }

theorem evaluates_withEvaluator (eval : I.OtherValues) (ctx : Context)
    (G : InterpretedContext M.toSplitComprehensionCat) (t : Expr) :
    (I.withEvaluator eval).Evaluates ctx G t (I.value eval ctx G t) := by
  constructor
  intro X a
  cases t
  case var => exact Iff.rfl
  all_goals exact I.values.realize_iff

variable {I} {r : Option (I.values.Value G.1)} {X Y : M.Ty G.1}

/-- Retyping uses a section of the target and the same value, without
identifying the two types. In particular this applies to a boundary
extension whose image under the specified forgetting map is the old term. -/
theorem Evaluates.retype (ev : I.Evaluates ctx G t r) {a : Section M.toSplitComprehensionCat X}
    (ha : I.Typed ctx G t A a) (target : I.interpType ctx G B = some Y)
    {b : Section M.toSplitComprehensionCat Y} (same : I.values.encode b = I.values.encode a) :
    I.Typed ctx G t B b :=
  ⟨ha.ready, target, (ev.factor b).mpr (((ev.factor a).mp ha.term).trans (congrArg some same.symm))⟩

theorem Evaluates.restrict (ev : I.Evaluates ctx G t r)
    {a : Section M.toSplitComprehensionCat X} (ha : I.Typed ctx G t A a)
    (target : I.interpType ctx G B = some Y) {forget : M.TyHom Y X}
    (incl : I.values.Preserves forget) (b : Section M.toSplitComprehensionCat Y)
    (agrees : I.comprehension.mapSection forget b = a) :
    I.Typed ctx G t B b :=
  ev.retype ha target ((incl b).symm.trans (congrArg (fun x => I.values.encode x) agrees))

variable {i j : Fin L.height}

/-- Cumulative use of the same syntax at a higher interpreted universe. -/
theorem Evaluates.lift (ev : I.Evaluates ctx G t r)
    (ij : i.val ≤ j.val) {a : I.universes.universes.Code G.1 i}
    (ha : I.Typed ctx G t A a)
    (target : I.interpType ctx G B = some (I.universes.universes.stack.univCode j))
    (incl : I.values.Preserves (I.universes.universes.stack.liftCode (Γ := G.1) ij)) :
    I.Typed ctx G t B (I.universes.universes.liftCode I.comprehension ij a) :=
  ev.retype ha target (incl a)

/-- The image under a #691 path is the section denoted at the target
universe. This needs the target guard at the identity. In particular an
empty target guard does not produce an ambient term. -/
theorem Evaluates.path (ev : I.Evaluates ctx G t r)
    {D F : Implicit.Object I.universes G.1} (p : Implicit.Path D F) (a : Implicit.Family D)
    (total : F.guard (M.idSubst G.1))
    (ha : I.Typed ctx G t A (a.get (M.idSubst G.1) (p.includeGuard _ total)))
    (target : I.interpType ctx G B = some (I.universes.universes.stack.univCode F.level))
    (incl : I.values.Preserves (I.universes.universes.stack.liftCode (Γ := G.1) p.le)) :
    I.Typed ctx G t B ((p.map a).get (M.idSubst G.1) total) := by
  rw [p.normal]
  exact ev.lift p.le ha target incl

/-- Reindexing the raw value of a lifted code agrees with first substituting
at its original classifier and then using the chosen lift. -/
theorem Evaluates.lift_subst (ev : I.Evaluates ctx G t r)
    (ij : i.val ≤ j.val) {a : I.universes.universes.Code G.1 i}
    (ha : I.Typed ctx G t A a)
    (incl : I.values.Preserves (I.universes.universes.stack.liftCode (Γ := G.1) ij))
    {Δ : M.Ctx} (σ : M.Subst Δ G.1) :
    r.map (I.values.pull σ) = some (I.values.encode
      (I.universes.universes.liftCode I.comprehension ij
        (I.universes.universes.reindexCode I.comprehension σ a))) := by
  rw [(ev.factor a).mp ha.term, ← I.universes.reindex_lift]
  unfold StableUniverseStack.reindexCode StableUniverseStack.liftCode
  rw [I.values.encode_transport, I.values.natural, incl]
  rfl

end PartialInterpretation

end Semantics
