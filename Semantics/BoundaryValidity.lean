import Semantics.SectionValues
import Semantics.Restriction

/-!
# Typed boundary displays in split comprehension

The chosen face inclusion and a section over it are both inputs. Agreement
ranges over refinements of a probe, including those reaching a proper face.
Representability gives a display over the same context. Its arrow over the
ambient extension preserves the generic value. These are model conditions,
independent of the interpretation or derivability of any raw expression.

The local rules use the face telescope of the boundary, a restriction
equation for each term's partial value, and a splitting when the face is
entailed. The raw interpretation must realize the given inclusion for the
indicated tope. Constructing this correspondence uniformly for syntax is a
separate obligation.

The comparison under base change below describes represented values. Strict
equality of the chosen types needs additional structure (or a construction).
-/

namespace Semantics

namespace SectionValues

variable {M : SplitComprehensionCat} {P : Comprehension M} (V : SectionValues P)
  {Γ Δ Θ : M.Ctx} {A : M.Ty Γ}

theorem pull_pair (σ : M.Subst Δ Γ) (x : Section M (M.reindexTy σ A)) :
    V.pull (P.pair σ A x).val (V.encode (P.generic A)) = V.encode x :=
  Option.some.inj (V.read_pair_zero (.base Γ) σ x)

theorem pull_arrow (σ : M.Subst Δ Γ) (x : ArrowOver M σ A) :
    V.pull x.val (V.encode (P.generic A)) = V.encode (P.unpair σ A x) := by
  have h := V.pull_pair σ (P.unpair σ A x)
  rw [P.pair_unpair] at h
  exact h

theorem pull_section (x : Section M A) :
    V.pull x.val (V.encode (P.generic A)) = V.encode x := by
  have h := V.pull_pair (M.idSubst Γ) (P.reindex (M.idSubst Γ) x)
  rw [P.pair_reindex, M.id_comp, V.natural, V.pull_id] at h
  exact h

/-- Existence of a section at a given value after substitution. -/
def Represents (A : M.Ty Γ) (σ : M.Subst Δ Γ) (r : V.Value Δ) : Prop :=
  ∃ a : Section M (M.reindexTy σ A), V.encode a = r

theorem represents_id (r : V.Value Γ) :
    V.Represents A (M.idSubst Γ) r ↔ ∃ a : Section M A, V.encode a = r := by
  unfold Represents
  rw [M.reindexTy_id]

theorem represents_comp (σ : M.Subst Δ Γ) (τ : M.Subst Θ Δ) (r : V.Value Θ) :
    V.Represents (M.reindexTy σ A) τ r ↔ V.Represents A (M.compSubst σ τ) r := by
  unfold Represents
  rw [M.reindexTy_comp]

end SectionValues

namespace SpecifiedBoundary

variable {M : CCTTWithShapes} {P : Comprehension M.toSplitComprehensionCat}
  {Γ Δ Θ : M.Ctx} {A : M.Ty Γ} {φ : M.Shape Γ}
  (b : SpecifiedBoundary M A φ) (V : SectionValues P)

/-- The value on every refinement landing in the face is prescribed by the
specified section. The maps into the face are part of the test. -/
def Agrees (σ : M.Subst Δ Γ) (r : V.Value Δ) : Prop :=
  ∀ {Ω : M.Ctx} (u : M.Subst Ω Δ) (v : M.Subst Ω b.face.domain),
    M.compSubst σ u = M.compSubst b.face.inclusion v →
    V.pull u r = V.pull v (V.encode b.value)

/-- A chosen cartesian base change of the indicated face. Existence of
lifts suffices because the new inclusion is monic. -/
structure Change (σ : M.Subst Δ Γ) where
  face : M.FaceContext (M.reindexShape σ φ)
  map : M.Subst face.domain b.face.domain
  square : M.compSubst σ face.inclusion = M.compSubst b.face.inclusion map
  lift : ∀ {Ω : M.Ctx} (u : M.Subst Ω Δ) (v : M.Subst Ω b.face.domain),
    M.compSubst σ u = M.compSubst b.face.inclusion v →
    ∃ w : M.Subst Ω face.domain, M.compSubst face.inclusion w = u ∧ M.compSubst map w = v

/-- Pull the typed section back around the chosen cartesian square. -/
def pull (P : Comprehension M.toSplitComprehensionCat) {σ : M.Subst Δ Γ}
    (c : b.Change σ) : SpecifiedBoundary M (M.reindexTy σ A) (M.reindexShape σ φ) where
  face := c.face
  value := (P.reindex c.map b.value).transport (Comprehension.typeAlongSquare c.square.symm A)

theorem agrees_pull {σ : M.Subst Δ Γ} (c : b.Change σ)
    (τ : M.Subst Θ Δ) (r : V.Value Θ) :
    (b.pull P c).Agrees V τ r ↔ b.Agrees V (M.compSubst σ τ) r := by
  unfold Agrees pull
  simp only [V.encode_transport, V.natural]
  constructor
  · intro h Ω u v e
    rw [← M.comp_assoc] at e
    obtain ⟨w, hw, hw'⟩ := c.lift _ _ e
    have a := h u w hw.symm
    rw [← V.pull_comp, hw'] at a
    exact a
  · intro h Ω u v e
    change M.compSubst τ u = M.compSubst c.face.inclusion v at e
    have a := h u (M.compSubst c.map v) (by
      rw [← M.comp_assoc, e, M.comp_assoc, c.square, M.comp_assoc])
    rw [← V.pull_comp]
    exact a

theorem agrees_id (r : V.Value Γ) :
    b.Agrees V (M.idSubst Γ) r ↔ V.pull b.face.inclusion r = V.encode b.value := by
  constructor
  · intro h
    have e := h b.face.inclusion (M.idSubst b.face.domain)
      ((M.comp_id _).trans (M.id_comp _).symm)
    rw [V.pull_id] at e
    exact e
  · intro h Ω u v e
    rw [M.comp_id] at e
    rw [e, V.pull_comp, h]

theorem agrees_section (x : Section M.toSplitComprehensionCat A) :
    b.Agrees V (M.idSubst Γ) (V.encode x) ↔ P.reindex b.face.inclusion x = b.value := by
  rw [b.agrees_id V, ← V.natural]
  exact ⟨fun e => V.faithful e, fun e => congrArg (fun s => V.encode s) e⟩

/-- A display over the ambient context representing the specified boundary.
The first two laws test the generic element. The last law asks for an arrow
over each agreeing probe. Uniqueness will follow from faithfulness. -/
structure Display where
  form : M.Ty Γ
  forget : M.TyHom form A
  transparent : V.pull (P.typeMap forget) (V.encode (P.generic A)) = V.encode (P.generic form)
  boundary : b.Agrees V (M.proj form) (V.encode (P.generic form))
  factor : ∀ {Ω : M.Ctx} (σ : M.Subst Ω Γ)
    (x : Section M.toSplitComprehensionCat (M.reindexTy σ A)),
    b.Agrees V σ (V.encode x) →
    ∃ y : M.Subst Ω (M.ext Γ form), M.compSubst (M.proj form) y = σ ∧
      M.compSubst (P.typeMap forget) y = (P.pair σ A x).val

namespace Display

variable {b V} (D : b.Display V)

theorem preserves : V.Preserves D.forget := by
  intro a
  rw [← V.pull_section (P.mapSection D.forget a)]
  change V.pull (M.compSubst (P.typeMap D.forget) a.val) _ = _
  rw [V.pull_comp, D.transparent, V.pull_section]

/-- Every section at every base change is determined by its underlying
ambient value. The converse uses only the arrow supplied by factorization. -/
theorem represents (σ : M.Subst Δ Γ) (r : V.Value Δ) :
    V.Represents D.form σ r ↔ V.Represents A σ r ∧ b.Agrees V σ r := by
  constructor
  · rintro ⟨y, rfl⟩
    let f := P.pair σ D.form y
    let x : ArrowOver M.toSplitComprehensionCat σ A :=
      ⟨M.compSubst (P.typeMap D.forget) f.val, by
        rw [M.comp_assoc, P.typeMap_proj, f.property]⟩
    constructor
    · refine ⟨P.unpair σ A x, ?_⟩
      rw [← V.pull_arrow]
      change V.pull (M.compSubst (P.typeMap D.forget) f.val) _ = _
      rw [V.pull_comp, D.transparent]
      exact V.pull_pair σ y
    · intro Ω u v e
      rw [← V.pull_pair σ y, ← V.pull_comp]
      exact D.boundary (M.compSubst f.val u) v (by rw [M.comp_assoc, f.property, e])
  · rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨y, hy, eq⟩ := D.factor σ x hx
    let f : ArrowOver M.toSplitComprehensionCat σ D.form := ⟨y, hy⟩
    refine ⟨P.unpair σ D.form f, ?_⟩
    rw [← V.pull_arrow, ← D.transparent]
    change V.pull y _ = _
    rw [← V.pull_comp, eq, V.pull_pair]

/-- Base change compares *represented values* at every further probe.
This does not identify chosen type names in an arbitrary model. -/
theorem represents_pull {σ : M.Subst Δ Γ} (c : b.Change σ)
    (E : (b.pull P c).Display V) (τ : M.Subst Θ Δ) (r : V.Value Θ) :
    V.Represents E.form τ r ↔ V.Represents (M.reindexTy σ D.form) τ r := by
  rw [E.represents, V.represents_comp, V.represents_comp, D.represents, b.agrees_pull]

theorem section_iff (a : Section M.toSplitComprehensionCat A) :
    (∃ y : Section M.toSplitComprehensionCat D.form, P.mapSection D.forget y = a) ↔
      P.reindex b.face.inclusion a = b.value := by
  have e := D.represents (M.idSubst Γ) (V.encode a)
  rw [V.represents_id, V.represents_id, b.agrees_section] at e
  constructor
  · rintro ⟨y, rfl⟩
    exact (e.mp ⟨y, (D.preserves y).symm⟩).2
  · intro h
    obtain ⟨y, hy⟩ := e.mpr ⟨⟨a, rfl⟩, h⟩
    exact ⟨y, V.faithful ((D.preserves y).trans hy)⟩

/-- The underlying map of extensions is monic, including at probes that
are not sections of the original projection. -/
theorem cancel {u v : M.Subst Δ (M.ext Γ D.form)}
    (e : M.compSubst (P.typeMap D.forget) u = M.compSubst (P.typeMap D.forget) v) :
    u = v := by
  have h := congrArg (M.compSubst (M.proj A)) e
  simp only [M.comp_assoc, P.typeMap_proj] at h
  let σ := M.compSubst (M.proj D.form) u
  let x : ArrowOver M.toSplitComprehensionCat σ D.form := ⟨u, rfl⟩
  let y : ArrowOver M.toSplitComprehensionCat σ D.form := ⟨v, h.symm⟩
  have same : P.unpair σ D.form x = P.unpair σ D.form y := by
    apply V.faithful
    rw [← V.pull_arrow, ← V.pull_arrow, ← D.transparent]
    change V.pull u _ = V.pull v _
    rw [← V.pull_comp, ← V.pull_comp, e]
  have eq := congrArg (P.pair σ D.form) same
  rw [P.pair_unpair, P.pair_unpair] at eq
  exact congrArg Subtype.val eq

theorem unique {x y : Section M.toSplitComprehensionCat D.form}
    (h : P.mapSection D.forget x = P.mapSection D.forget y) : x = y := by
  apply V.faithful
  rw [← D.preserves x, ← D.preserves y, h]

theorem compute (x : Section M.toSplitComprehensionCat D.form) :
    P.reindex b.face.inclusion (P.mapSection D.forget x) = b.value :=
  (D.section_iff _).mp ⟨x, rfl⟩

/-- The semantic part of restriction congruence. The two factorizations
come from entailment in both directions. One equality of sections on the
intersection suffices. Merely forgetting both boundaries would not do. -/
theorem represents_congr {ψ : M.Shape Γ} {d : SpecifiedBoundary M A ψ}
    (E : d.Display V) (i : M.Subst b.face.domain d.face.domain)
    (j : M.Subst d.face.domain b.face.domain)
    (hi : M.compSubst d.face.inclusion i = b.face.inclusion)
    (hj : M.compSubst b.face.inclusion j = d.face.inclusion)
    (c : b.Change d.face.inclusion)
    (overlap : P.reindex c.face.inclusion d.value = (b.pull P c).value)
    (σ : M.Subst Δ Γ) (r : V.Value Δ) :
    V.Represents D.form σ r ↔ V.Represents E.form σ r := by
  have e : (b.pull P c).Agrees V (M.idSubst _) (V.encode d.value) :=
    ((b.pull P c).agrees_section V d.value).mpr overlap
  rw [b.agrees_pull, M.id_comp] at e
  rw [D.represents, E.represents]
  apply and_congr_right
  intro _
  constructor
  · intro h Ω u v eq
    have k : M.compSubst d.face.inclusion v =
        M.compSubst b.face.inclusion (M.compSubst j v) := by rw [M.comp_assoc, hj]
    exact (h u _ (eq.trans k)).trans (e v _ k).symm
  · intro h Ω u v eq
    have k : M.compSubst d.face.inclusion (M.compSubst i v) =
        M.compSubst b.face.inclusion v := by rw [M.comp_assoc, hi]
    exact (h u _ (eq.trans k.symm)).trans (e _ v k)

/-- Closure at the actual universe of the ambient family. This condition
refers to the specified boundary and makes no use of the shape-only field. -/
def Small {height : Nat} (U : DecodedUniverses M P height) : Prop :=
  ∀ i : Fin height, U.Small i A → U.Small i D.form

end Display

namespace Display

open RzkCore

variable {M : CCTTWithShapes} {L : UniverseLimits} {I : PartialInterpretation M L}
  {ctx : Context} {G : InterpretedContext M.toSplitComprehensionCat}
  {X : M.Ty G.1} {ψ : M.Shape G.1} {b : SpecifiedBoundary M X ψ}
  (D : b.Display I.values) {φ : Tope} {A a t : Expr} {l : Level}
  {tel : InterpretedTelescope M.toSplitComprehensionCat b.face.domain}

/-- The model's formation equation is applied to the actual boundary
witness over the face. Its type is the pullback of the ambient family. -/
theorem formation (small : D.Small I.universes)
    (hX : I.Formed ctx G A l X)
    (ha : I.Typed (ctx.withFace φ) ⟨_, tel⟩ a A b.value)
    (form : I.TermDenotes (ctx.withFace φ) ⟨_, tel⟩ _ a b.value →
      I.interpType ctx G (.restrict A φ a) = some D.form) :
    I.Formed ctx G (.restrict A φ a) l D.form := by
  obtain ⟨i, hi, hs⟩ := hX.small
  exact ⟨hX.ready, form ha.term, hX.levelScope, i, hi, small i hs⟩

/-- The specific forgetting witness interprets a subtyping judgment. -/
theorem forgetting (hX : I.Formed ctx G A l X)
    (form : I.interpType ctx G (.restrict A φ a) = some D.form)
    (map : I.interpCoercion ctx G D.form X (.lam (.restrict A φ a) (.var 0)) = some D.forget) :
    I.Valid (.subType ctx (.restrict A φ a) A (.lam (.restrict A φ a) (.var 0))) :=
  ⟨G, hX.ready, D.form, X, form, hX.type, D.forget, map⟩

/-- The same proof handles both conversion and typed equality on the face.
The only compatibility needed of the term evaluator here is restriction
along the indicated face inclusion. -/
theorem introduction (form : I.interpType ctx G (.restrict A φ a) = some D.form)
    (ha : I.Typed (ctx.withFace φ) ⟨_, tel⟩ a A b.value)
    {x : Section M.toSplitComprehensionCat X}
    (ht : I.Typed ctx G t A x) {r : Option (I.values.Value G.1)}
    (ev : I.Evaluates ctx G t r)
    (face : I.Evaluates (ctx.withFace φ) ⟨_, tel⟩ t (r.map (I.values.pull b.face.inclusion)))
    (eq : I.Valid (.termEq (ctx.withFace φ) t a A)) :
    ∃ y : Section M.toSplitComprehensionCat D.form,
      I.Typed ctx G t (.restrict A φ a) y ∧ I.comprehension.mapSection D.forget y = x := by
  have h : I.Typed (ctx.withFace φ) ⟨_, tel⟩ t A
      (I.comprehension.reindex b.face.inclusion x) := by
    refine ⟨ha.ready, ha.type, (face.factor _).mpr ?_⟩
    rw [(ev.factor x).mp ht.term, I.values.natural]
    rfl
  obtain ⟨y, hy⟩ := (D.section_iff x).mpr (h.same ha eq)
  exact ⟨y, ev.restrict ht form D.preserves y hy, hy⟩

/-- When entailment splits the inclusion, the boundary term already has
the value of the forgotten section in the ambient context. The hypothesis on
the evaluator relates partial values, so it cannot discard undefinedness. -/
theorem boundaryConversion (hX : I.Formed ctx G A l X)
    (ha : I.Typed (ctx.withFace φ) ⟨_, tel⟩ a A b.value)
    {y : Section M.toSplitComprehensionCat D.form}
    (ht : I.Typed ctx G t (.restrict A φ a) y)
    (s : M.Subst G.1 b.face.domain) (split : M.compSubst b.face.inclusion s = M.idSubst G.1)
    {r : Option (I.values.Value G.1)} (ev : I.Evaluates ctx G a r)
    (face : I.Evaluates (ctx.withFace φ) ⟨_, tel⟩ a (r.map (I.values.pull b.face.inclusion)))
    (cast : ∀ z, I.TermDenotes ctx G D.form t z →
      I.interpOtherTerm ctx G X (.coerce (.lam (.restrict A φ a) (.var 0)) A t) =
        some (I.comprehension.mapSection D.forget z)) :
    I.Valid (.convTerm ctx (.coerce (.lam (.restrict A φ a) (.var 0)) A t) a A) := by
  refine ⟨G, hX.ready, X, hX.type, I.comprehension.mapSection D.forget y, cast y ht.term,
    (ev.factor _).mpr ?_⟩
  have e := (face.factor b.value).mp ha.term
  rw [← D.compute y, I.values.natural] at e
  cases r with
  | none => contradiction
  | some v =>
    have h := congrArg (I.values.pull s) (Option.some.inj e)
    rw [← I.values.pull_comp, ← I.values.pull_comp, split, I.values.pull_id, I.values.pull_id] at h
    exact congrArg some h

end Display

end SpecifiedBoundary
end Semantics
