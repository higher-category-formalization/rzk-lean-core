import Semantics.Bisimplicial
import Semantics.Validity

/-!
# Cube diagrams and tope subobjects

The directed interval has bounded total order at each bisimplicial degree.
Its restrictions preserve the two distinct endpoints and the order.
Unit and products are pointwise. A tope cuts out the subdiagram of cube
points satisfying its formula, and a context intersects its assumed topes.
-/

namespace Semantics

open RzkCore

universe u

/-- The data on the directed interval used by the tope rules. -/
structure DirectedInterval where
  diagram : BisimplicialSet.{u}
  laws : diagram.IsDiagram
  zero : ∀ p q, diagram.obj p q
  one : ∀ p q, diagram.obj p q
  le : ∀ {p q}, diagram.obj p q → diagram.obj p q → Prop
  refl : ∀ {p q} (a : diagram.obj p q), le a a
  trans : ∀ {p q} {a b c : diagram.obj p q}, le a b → le b c → le a c
  antisymm : ∀ {p q} {a b : diagram.obj p q}, le a b → le b a → a = b
  total : ∀ {p q} (a b : diagram.obj p q), le a b ∨ le b a
  zero_le : ∀ {p q} (a : diagram.obj p q), le (zero p q) a
  le_one : ∀ {p q} (a : diagram.obj p q), le a (one p q)
  zero_ne_one : ∀ p q, zero p q ≠ one p q
  map_zero : ∀ {p p' q q'} (f : SimplexHom p' p) (g : SimplexHom q' q),
    diagram.map f g (zero p q) = zero p' q'
  map_one : ∀ {p p' q q'} (f : SimplexHom p' p) (g : SimplexHom q' q),
    diagram.map f g (one p q) = one p' q'
  map_le : ∀ {p p' q q'} (f : SimplexHom p' p) (g : SimplexHom q' q)
    {a b : diagram.obj p q}, le a b → le (diagram.map f g a) (diagram.map f g b)

namespace ShapeContexts

/-- Elements of unit, interval and product cubes at one degree. -/
inductive Value (α : Type u) where
  | star
  | point (a : α)
  | pair (a b : Value α)

inductive Value.HasSort {α : Type u} : Value α → Cube → Prop where
  | star : HasSort .star .unit
  | point (a : α) : HasSort (.point a) .interval
  | pair {a b : Value α} {I J : Cube} : HasSort a I → HasSort b J → HasSort (.pair a b) (.prod I J)

private def Value.fst {α : Type u} : Value α → Value α
  | .pair a _ => a
  | _ => .star

private def Value.snd {α : Type u} : Value α → Value α
  | .pair _ b => b
  | _ => .star

private theorem Value.HasSort.fst {α : Type u} {v : Value α} {I J : Cube}
    (h : v.HasSort (.prod I J)) : v.fst.HasSort I := by
  cases h with | pair ha _ => exact ha

private theorem Value.HasSort.snd {α : Type u} {v : Value α} {I J : Cube}
    (h : v.HasSort (.prod I J)) : v.snd.HasSort J := by
  cases h with | pair _ hb => exact hb

private theorem Value.HasSort.isStar {α : Type u} {v : Value α} (h : v.HasSort .unit) :
    v = .star := by
  cases h
  rfl

private theorem Value.HasSort.eta {α : Type u} {v : Value α} {I J : Cube}
    (h : v.HasSort (.prod I J)) : Value.pair v.fst v.snd = v := by
  cases h
  rfl

private theorem Value.HasSort.isPoint {α : Type u} {v : Value α} (h : v.HasSort .interval) :
    ∃ a, v = .point a := by
  cases h with | point a => exact ⟨a, rfl⟩

private def Value.map {α β : Type u} (f : α → β) : Value α → Value β
  | .star => .star
  | .point a => .point (f a)
  | .pair a b => .pair (a.map f) (b.map f)

private theorem Value.map_id {α : Type u} (v : Value α) : v.map id = v := by
  induction v with
  | star | point => rfl
  | pair _ _ ih₁ ih₂ => simp only [Value.map, ih₁, ih₂]

private theorem Value.map_comp {α β γ : Type u} (f : α → β) (g : β → γ) (v : Value α) :
    v.map (g ∘ f) = (v.map f).map g := by
  induction v with
  | star | point => rfl
  | pair _ _ ih₁ ih₂ => simp only [Value.map, ih₁, ih₂]

private theorem Value.HasSort.map {α β : Type u} {a : Value α} {J : Cube}
    (h : a.HasSort J) (f : α → β) : (a.map f).HasSort J := by
  induction h with
  | star => exact .star
  | point => exact .point _
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂

/-- Cube points have one value of the prescribed sort for each declared variable.
The unit value represents all indices beyond the declared context. -/
def Points (α : Type u) (Ξ : CubeCtx) :=
  {ρ : Nat → Value α // ∀ i, (ρ i).HasSort (Ξ[i]?.getD .unit)}

variable (D : DirectedInterval.{u}) {p q : Nat} {Ξ Ξ' Ξ'' : CubeCtx}

/-- Evaluate a cube term pointwise. The fallback projections at the wrong sort
are never used to interpret a sorted product projection. -/
def eval (ρ : Nat → Value (D.diagram.obj p q)) : CubeTerm → Value (D.diagram.obj p q)
  | .var i => ρ i
  | .star => .star
  | .zero => .point (D.zero p q)
  | .one => .point (D.one p q)
  | .pair a b => .pair (eval ρ a) (eval ρ b)
  | .fst a => (eval ρ a).fst
  | .snd a => (eval ρ a).snd

theorem eval_hasSort (ρ : Points (D.diagram.obj p q) Ξ)
    {t : CubeTerm} {J : Cube} (h : CubeTyping Ξ t J) : (eval D ρ.1 t).HasSort J := by
  induction h with
  | @var i J atIndex => simpa [eval, atIndex] using ρ.2 i
  | star => exact .star
  | zero | one => exact .point _
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact ih.fst
  | snd _ ih => exact ih.snd

/-- The sorted point map induced by a cube substitution. -/
def reindex (σ : CubeSubst Ξ' Ξ) (ρ : Points (D.diagram.obj p q) Ξ') :
    Points (D.diagram.obj p q) Ξ := by
  refine ⟨fun i => match Ξ[i]? with
    | none => .star
    | some _ => eval D ρ.1 (σ.apply i), ?_⟩
  intro i
  cases hi : Ξ[i]? with
  | none => simpa only [hi, Option.getD] using (Value.HasSort.star (α := D.diagram.obj p q))
  | some I => simpa only [hi, Option.getD] using eval_hasSort D ρ (σ.typing hi)

theorem eval_subst (σ : CubeSubst Ξ' Ξ) (ρ : Points (D.diagram.obj p q) Ξ')
    {t : CubeTerm} {J : Cube} (h : CubeTyping Ξ t J) :
    eval D ρ.1 (t.subst σ) = eval D (reindex D σ ρ).1 t := by
  induction h with
  | var atIndex => simp [CubeTerm.subst, eval, reindex, atIndex]
  | star | zero | one => rfl
  | pair _ _ ih₁ ih₂ => simp [CubeTerm.subst, eval, ih₁, ih₂]
  | fst _ ih | snd _ ih => simp [CubeTerm.subst, eval, ih]

theorem reindex_id (ρ : Points (D.diagram.obj p q) Ξ) :
    reindex D (CubeSubst.id Ξ) ρ = ρ := by
  apply Subtype.ext
  funext i
  cases hi : Ξ[i]? with
  | none =>
      have hs : (ρ.1 i).HasSort .unit := by simpa [hi] using ρ.2 i
      simp [reindex, hi, hs.isStar]
  | some I => simp [reindex, hi, eval, CubeSubst.id]

theorem reindex_comp (τ : CubeSubst Ξ'' Ξ') (σ : CubeSubst Ξ' Ξ)
    (ρ : Points (D.diagram.obj p q) Ξ'') :
    reindex D (τ.comp σ) ρ = reindex D σ (reindex D τ ρ) := by
  apply Subtype.ext
  funext i
  cases hi : Ξ[i]? with
  | none => simp [reindex, hi]
  | some I => simpa only [reindex, hi, CubeSubst.comp] using eval_subst D τ ρ (σ.typing hi)

private theorem eval_map {p' q' : Nat} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (ρ : Nat → Value (D.diagram.obj p q)) (t : CubeTerm) :
    eval D (fun i => (ρ i).map (D.diagram.map f g)) t =
      (eval D ρ t).map (D.diagram.map f g) := by
  induction t with
  | var | star => rfl
  | zero => simp only [eval, Value.map, D.map_zero]
  | one => simp only [eval, Value.map, D.map_one]
  | pair _ _ ih₁ ih₂ => simp only [eval, Value.map, ih₁, ih₂]
  | fst t ih | snd t ih =>
      simp only [eval, ih]
      cases eval D ρ t <;> rfl

/-- Pointwise restriction of a cube diagram along a bisimplicial operator. -/
def mapPoints {p' q' : Nat} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (ρ : Points (D.diagram.obj p q) Ξ) : Points (D.diagram.obj p' q') Ξ :=
  ⟨fun i => (ρ.1 i).map (D.diagram.map f g), fun i => (ρ.2 i).map _⟩

theorem reindex_natural {p' q' : Nat} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (σ : CubeSubst Ξ' Ξ) (ρ : Points (D.diagram.obj p q) Ξ') :
    reindex D σ (mapPoints D f g ρ) = mapPoints D f g (reindex D σ ρ) := by
  apply Subtype.ext
  funext i
  cases hi : Ξ[i]? with
  | none => simp [mapPoints, Value.map, reindex, hi]
  | some I => simpa only [mapPoints, reindex, hi] using eval_map D f g ρ.1 (σ.apply i)

/-- A sorted cube term is a morphism into the diagram of the named cube sort. -/
def cubeDiagram (Ξ : CubeCtx) : BisimplicialSet.{u} where
  obj p q := Points (D.diagram.obj p q) Ξ
  map := mapPoints D

theorem cubeDiagram_laws (Ξ : CubeCtx) : (cubeDiagram D Ξ).IsDiagram where
  map_id {p q} ρ := by
    apply Subtype.ext
    funext i
    have h : D.diagram.map (SimplexHom.id p) (SimplexHom.id q) = id := funext D.laws.map_id
    simp only [cubeDiagram, mapPoints, h, Value.map_id]
  map_comp f g f' g' ρ := by
    apply Subtype.ext
    funext i
    have h : D.diagram.map (f.comp f') (g.comp g') = D.diagram.map f' g' ∘ D.diagram.map f g :=
      funext (D.laws.map_comp f g f' g')
    simp only [cubeDiagram, mapPoints, h, Value.map_comp]

def cubeSubstitution (σ : CubeSubst Ξ' Ξ) : BisimplicialHom (cubeDiagram D Ξ') (cubeDiagram D Ξ) where
  app _ _ := reindex D σ
  naturality f g ρ := reindex_natural D f g σ ρ

def cubeTermMap {t : CubeTerm} {J : Cube} (h : CubeTyping Ξ t J) :
    BisimplicialHom (cubeDiagram D Ξ) (cubeDiagram D [J]) :=
  cubeSubstitution D (CubeSubst.cons h (CubeSubst.empty Ξ))

/- The raw calculus admits order reflexivity even before the scope check.
   Equality supplies the reflexive extension to values outside the interval.
   On sorted interval values, this is exactly the interval order. -/
private def valueLE (a b : Value (D.diagram.obj p q)) : Prop :=
  a = b ∨ ∃ x y, a = .point x ∧ b = .point y ∧ D.le x y

private theorem valueLE_points (a b : D.diagram.obj p q) :
    valueLE D (.point a) (.point b) ↔ D.le a b := by
  constructor
  · rintro (h | ⟨x, y, hx, hy, h⟩)
    · cases h
      exact D.refl _
    · cases hx
      cases hy
      exact h
  · intro h
    exact Or.inr ⟨_, _, rfl, rfl, h⟩

private theorem valueLE_trans {a b c : Value (D.diagram.obj p q)}
    (hab : valueLE D a b) (hbc : valueLE D b c) : valueLE D a c := by
  rcases hab with rfl | ⟨x, y, rfl, rfl, h⟩
  · exact hbc
  rcases hbc with rfl | ⟨y', z, he, rfl, h'⟩
  · exact (valueLE_points D _ _).mpr h
  cases he
  exact (valueLE_points D _ _).mpr (D.trans h h')

private theorem valueLE_antisymm {a b : Value (D.diagram.obj p q)}
    (hab : valueLE D a b) (hba : valueLE D b a) : a = b := by
  rcases hab with he | ⟨x, y, rfl, rfl, h⟩
  · exact he
  exact congrArg Value.point (D.antisymm h ((valueLE_points D _ _).mp hba))

private theorem eval_interval (ρ : Points (D.diagram.obj p q) Ξ) {t : CubeTerm}
    (h : CubeTyping Ξ t .interval) : ∃ a, eval D ρ.1 t = .point a :=
  (eval_hasSort D ρ h).isPoint

/-- The fiberwise predicate for a tope, before restricting to its context. -/
def holds (ρ : Nat → Value (D.diagram.obj p q)) : Tope → Prop
  | .top => True
  | .bot => False
  | .eq a b => eval D ρ a = eval D ρ b
  | .le a b => valueLE D (eval D ρ a) (eval D ρ b)
  | .conj φ ψ => holds ρ φ ∧ holds ρ ψ
  | .disj φ ψ => holds ρ φ ∨ holds ρ ψ

def satisfies (ρ : Points (D.diagram.obj p q) Ξ) (Φ : TopeCtx) : Prop :=
  ∀ ψ ∈ Φ, holds D ρ.1 ψ

theorem holds_le_iff {ρ : Nat → Value (D.diagram.obj p q)} {r s : CubeTerm}
    {a b : D.diagram.obj p q} (hr : eval D ρ r = .point a) (hs : eval D ρ s = .point b) :
    holds D ρ (.le r s) ↔ D.le a b := by
  simp only [holds, hr, hs, valueLE_points]

private theorem satisfies_cons (ρ : Points (D.diagram.obj p q) Ξ) (φ : Tope) (Φ : TopeCtx) :
    satisfies D ρ (φ :: Φ) ↔ holds D ρ.1 φ ∧ satisfies D ρ Φ := by
  simp [satisfies, List.mem_cons, or_imp, forall_and]

/-- Every declarative rule is sound on cube points of every bisimplicial degree. -/
theorem entails_sound {Φ : TopeCtx} {ψ : Tope} (h : TopeEntails Ξ Φ ψ)
    (ρ : Points (D.diagram.obj p q) Ξ) (hΦ : satisfies D ρ Φ) : holds D ρ.1 ψ := by
  induction h with
  | assume hm => exact hΦ _ hm
  | topIntro => trivial
  | botElim _ ih => exact False.elim (ih hΦ)
  | conjIntro _ _ ih₁ ih₂ => exact ⟨ih₁ hΦ, ih₂ hΦ⟩
  | conjElimL _ ih => exact (ih hΦ).1
  | conjElimR _ ih => exact (ih hΦ).2
  | disjIntroL _ ih => exact Or.inl (ih hΦ)
  | disjIntroR _ ih => exact Or.inr (ih hΦ)
  | disjElim _ _ _ ih ih₁ ih₂ =>
      exact (ih hΦ).elim
        (fun left => ih₁ ((satisfies_cons D ρ _ _).mpr ⟨left, hΦ⟩))
        (fun right => ih₂ ((satisfies_cons D ρ _ _).mpr ⟨right, hΦ⟩))
  | eqRefl => rfl
  | leRefl => exact Or.inl rfl
  | leZero h =>
      obtain ⟨a, ha⟩ := eval_interval D ρ h
      simp only [holds, eval, ha, valueLE_points]
      exact D.zero_le a
  | leOne h =>
      obtain ⟨a, ha⟩ := eval_interval D ρ h
      simp only [holds, eval, ha, valueLE_points]
      exact D.le_one a
  | zeroNeOne _ ih =>
      have he := ih hΦ
      exact D.zero_ne_one p q (Value.point.inj he)
  | leTrans _ _ ih₁ ih₂ => exact valueLE_trans D (ih₁ hΦ) (ih₂ hΦ)
  | leAntisym _ _ ih₁ ih₂ => exact valueLE_antisymm D (ih₁ hΦ) (ih₂ hΦ)
  | leTotal h₁ h₂ =>
      obtain ⟨a, ha⟩ := eval_interval D ρ h₁
      obtain ⟨b, hb⟩ := eval_interval D ρ h₂
      simp only [holds, ha, hb, valueLE_points]
      exact D.total a b
  | eqSymm _ ih => exact (ih hΦ).symm
  | eqTrans _ _ ih₁ ih₂ => exact (ih₁ hΦ).trans (ih₂ hΦ)
  | leCongr _ _ _ ih₁ ih₂ ih =>
      simp only [holds] at ih₁ ih₂ ⊢
      rw [← ih₁ hΦ, ← ih₂ hΦ]
      exact ih hΦ
  | eqPair _ _ ih₁ ih₂ =>
      simp only [holds] at ih₁ ih₂
      simp only [holds, eval, ih₁ hΦ, ih₂ hΦ]
  | eqFst _ ih => exact congrArg Value.fst (ih hΦ)
  | eqSnd _ ih => exact congrArg Value.snd (ih hΦ)
  | unitUnique hr hs =>
      exact (eval_hasSort D ρ hr).isStar.trans (eval_hasSort D ρ hs).isStar.symm
  | fstBeta | sndBeta => rfl
  | prodEta hp => exact (eval_hasSort D ρ hp).eta

theorem certificate_sound {Φ : TopeCtx} {ψ : Tope} {c : TopeCert}
    (hc : verifyTopeCert Ξ Φ c ψ = true) (ρ : Points (D.diagram.obj p q) Ξ)
    (hΦ : satisfies D ρ Φ) : holds D ρ.1 ψ :=
  entails_sound D (verifyTopeCert_sound hc) ρ hΦ

private theorem holds_map {p' q' : Nat} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (ρ : Nat → Value (D.diagram.obj p q)) {φ : Tope} (h : holds D ρ φ) :
    holds D (fun i => (ρ i).map (D.diagram.map f g)) φ := by
  induction φ with
  | top => trivial
  | bot => exact h
  | eq a b =>
      simp only [holds, eval_map] at h ⊢
      exact congrArg (Value.map (D.diagram.map f g)) h
  | le a b =>
      simp only [holds, eval_map] at h ⊢
      rcases h with h | ⟨x, y, hx, hy, h⟩
      · exact Or.inl (congrArg (Value.map (D.diagram.map f g)) h)
      · rw [hx, hy]
        exact (valueLE_points D _ _).mpr (D.map_le f g h)
  | conj _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | disj _ _ ih₁ ih₂ => exact h.elim (fun ha => Or.inl (ih₁ ha)) (fun hb => Or.inr (ih₂ hb))

theorem holds_subst (σ : CubeSubst Ξ' Ξ) (ρ : Points (D.diagram.obj p q) Ξ')
    {φ : Tope} (hs : φ.checkScope Ξ = true) :
    holds D ρ.1 (φ.subst σ) ↔ holds D (reindex D σ ρ).1 φ := by
  induction φ with
  | top | bot => rfl
  | eq a b =>
      cases ha : inferCubeType Ξ a <;> cases hb : inferCubeType Ξ b <;>
        simp [Tope.checkScope, ha, hb] at hs
      simp only [holds, Tope.subst, eval_subst D σ ρ (inferCubeType_sound ha),
        eval_subst D σ ρ (inferCubeType_sound hb)]
  | le a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
      simp only [holds, Tope.subst, eval_subst D σ ρ (checkCubeTyping_sound ha),
        eval_subst D σ ρ (checkCubeTyping_sound hb)]
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
      simp only [holds, Tope.subst, ih₁ ha, ih₂ hb]

/-- A subobject of a bisimplicial diagram, given by a predicate stable under restriction. -/
structure Subobject (X : BisimplicialSet.{u}) where
  holds : ∀ {p q}, X.obj p q → Prop
  map_mem : ∀ {p p' q q'} (f : SimplexHom p' p) (g : SimplexHom q' q) {x : X.obj p q},
    holds x → holds (X.map f g x)

namespace Subobject

variable {X Y : BisimplicialSet.{u}}

def domain (S : Subobject X) : BisimplicialSet.{u} where
  obj p q := {x : X.obj p q // S.holds x}
  map f g x := ⟨X.map f g x.1, S.map_mem f g x.2⟩

theorem domain_laws (S : Subobject X) (laws : X.IsDiagram) : S.domain.IsDiagram where
  map_id x := Subtype.ext (laws.map_id x.1)
  map_comp f g f' g' x := Subtype.ext (laws.map_comp f g f' g' x.1)

def inclusion (S : Subobject X) : BisimplicialHom S.domain X where
  app _ _ := Subtype.val
  naturality _ _ _ := rfl

def ofSubset {T S : Subobject X} (h : ∀ {p q} {x : X.obj p q}, T.holds x → S.holds x) :
    BisimplicialHom T.domain S.domain where
  app _ _ x := ⟨x.1, h x.2⟩
  naturality _ _ _ := rfl

def inter (S T : Subobject X) : Subobject X where
  holds x := S.holds x ∧ T.holds x
  map_mem f g _ h := ⟨S.map_mem f g h.1, T.map_mem f g h.2⟩

def union (S T : Subobject X) : Subobject X where
  holds x := S.holds x ∨ T.holds x
  map_mem f g _ h := h.elim (fun hs => Or.inl (S.map_mem f g hs)) (fun ht => Or.inr (T.map_mem f g ht))

def empty (X : BisimplicialSet.{u}) : Subobject X where
  holds _ := False
  map_mem _ _ _ h := h

def pullback (f : BisimplicialHom X Y) (S : Subobject Y) : Subobject X where
  holds {p q} x := S.holds (f.app p q x)
  map_mem f' g' x h := (f.naturality f' g' x).symm ▸ S.map_mem f' g' h

/-- The lifted map over a homomorphism to the ambient diagram. -/
def pullbackMap (f : BisimplicialHom X Y) (S : Subobject Y) :
    BisimplicialHom (S.pullback f).domain S.domain where
  app p q x := ⟨f.app p q x.1, x.2⟩
  naturality f' g' x := Subtype.ext (f.naturality f' g' x.1)

theorem pullback_inter (f : BisimplicialHom X Y) (S T : Subobject Y) :
    (S.inter T).pullback f = (S.pullback f).inter (T.pullback f) := rfl

theorem pullback_union (f : BisimplicialHom X Y) (S T : Subobject Y) :
    (S.union T).pullback f = (S.pullback f).union (T.pullback f) := rfl

theorem pullback_empty (f : BisimplicialHom X Y) : (empty Y).pullback f = empty X := rfl

/-- The unique pointwise lift in the pullback square, natural in both directions. -/
def pullbackLift {Z : BisimplicialSet.{u}} (f : BisimplicialHom X Y) (S : Subobject Y)
    (k : BisimplicialHom Z X) (g : BisimplicialHom Z S.domain)
    (comm : ∀ p q z, f.app p q (k.app p q z) = (g.app p q z).1) :
    BisimplicialHom Z (S.pullback f).domain where
  app p q z := ⟨k.app p q z, show S.holds (f.app p q (k.app p q z)) by
    rw [comm p q z]
    exact (g.app p q z).2⟩
  naturality f' g' z := Subtype.ext (k.naturality f' g' z)

theorem pullback_lift_unique {Z : BisimplicialSet.{u}} (f : BisimplicialHom X Y) (S : Subobject Y)
    (k g : BisimplicialHom Z (S.pullback f).domain)
    (he : ∀ p q z, (k.app p q z).1 = (g.app p q z).1) : k = g := by
  have apps : k.app = g.app := by
    funext p q z
    exact Subtype.ext (he p q z)
  cases k
  cases g
  cases apps
  rfl

end Subobject

def topeSubobject (φ : Tope) : Subobject (cubeDiagram D Ξ) where
  holds ρ := holds D ρ.1 φ
  map_mem f g _ h := holds_map D f g _ h

def topeContext (Φ : TopeCtx) : Subobject (cubeDiagram D Ξ) where
  holds ρ := satisfies D ρ Φ
  map_mem f g _ h ψ hm := holds_map D f g _ (h ψ hm)

theorem guard_inter (φ : Tope) (Φ : TopeCtx) {ρ : Points (D.diagram.obj p q) Ξ} :
    (topeContext D (φ :: Φ)).holds ρ ↔
      ((topeSubobject D φ).inter (topeContext D Φ)).holds ρ :=
  satisfies_cons D ρ φ Φ

/-- Entailment of each original assumption gives the refinement inclusion over the cube. -/
def refine {Φ Ψ : TopeCtx} (h : ∀ φ ∈ Φ, TopeEntails Ξ Ψ φ) :
    BisimplicialHom (topeContext D (Ξ := Ξ) Ψ).domain (topeContext D (Ξ := Ξ) Φ).domain :=
  Subobject.ofSubset (fun hΨ φ hm => entails_sound D (h φ hm) _ hΨ)

theorem tope_pullback (σ : CubeSubst Ξ' Ξ) {φ : Tope} (h : φ.checkScope Ξ = true)
    (ρ : Points (D.diagram.obj p q) Ξ') :
    ((topeSubobject D φ).pullback (cubeSubstitution D σ)).holds ρ ↔
      (topeSubobject D (φ.subst σ)).holds ρ :=
  (holds_subst D σ ρ h).symm

theorem context_pullback (σ : CubeSubst Ξ' Ξ) {Φ : TopeCtx}
    (h : Φ.all (Tope.checkScope Ξ) = true) (ρ : Points (D.diagram.obj p q) Ξ') :
    ((topeContext D Φ).pullback (cubeSubstitution D σ)).holds ρ ↔
      (topeContext D (Φ.subst σ)).holds ρ := by
  change satisfies D (reindex D σ ρ) Φ ↔ satisfies D ρ (Φ.subst σ)
  constructor
  · intro hΦ φ hm
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hm
    exact (holds_subst D σ ρ (List.all_eq_true.mp h ψ hψ)).mpr (hΦ ψ hψ)
  · intro hΦ φ hm
    exact (holds_subst D σ ρ (List.all_eq_true.mp h φ hm)).mp (hΦ _ (List.mem_map_of_mem hm))

end ShapeContexts

/-- Recover the base of the actual interpreted term telescope. -/
def InterpretedTelescope.baseObject {M : SplitComprehensionCat} {Γ : M.Ctx} :
    InterpretedTelescope M Γ → M.Ctx
  | .base Δ => Δ
  | .extend tel _ => tel.baseObject

/-- Connect model-derived validity to a realization of the actual cube and tope diagrams.
The model supplies the realization and the compatibility with its interpreted telescopes. -/
structure ShapeRealization {M : CCTTWithShapes} {limits : UniverseLimits}
    (I : PartialInterpretation M limits) (D : DirectedInterval.{u}) where
  realize : BisimplicialSet.{u} → M.Ctx
  realizeMap : ∀ {X Y}, BisimplicialHom X Y → M.Subst (realize X) (realize Y)
  realize_id : ∀ X, realizeMap (BisimplicialHom.id X) = M.idSubst (realize X)
  realize_comp : ∀ {X Y Z} (g : BisimplicialHom Y Z) (f : BisimplicialHom X Y),
    realizeMap (g.comp f) = M.compSubst (realizeMap g) (realizeMap f)
  base_eq : ∀ {ctx G}, I.ContextReady ctx G →
    G.2.baseObject = realize (ShapeContexts.topeContext D (Ξ := ctx.cubes) ctx.topes).domain

theorem ShapeRealization.valid_context_base {M : CCTTWithShapes} {limits : UniverseLimits}
    {I : PartialInterpretation M limits} {D : DirectedInterval.{u}}
    (R : ShapeRealization I D) {ctx : Context} (h : I.Valid (.isContext ctx)) :
    ∃ G, I.ContextReady ctx G ∧
      G.2.baseObject = R.realize (ShapeContexts.topeContext D (Ξ := ctx.cubes) ctx.topes).domain := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG, R.base_eq hG⟩

end Semantics
