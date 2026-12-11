import Semantics.Restriction

/-!
# Descent for tope elimination

A branch is a section over its actual face. Agreement over the
intersection makes the two branch rules compatible at every degree.
Coverage then determines one natural section of the display.
-/

namespace Semantics.RestrictionModel

open RzkCore ShapeContexts

universe u

variable {Γ X : BisimplicialSet.{u}} {A : Display Γ} {σ : BisimplicialHom X Γ}
  {S T : Subobject X}

/-- Coverage of the test context is checked at every bidegree. -/
def Covers (S T : Subobject X) : Prop :=
  ∀ p q (x : X.obj p q), S.holds x ∨ T.holds x

/-- Agreement means equality of the two actual sections on their intersection. -/
def AgreeOnIntersection (left : DisplaySection A (σ.comp S.inclusion))
    (right : DisplaySection A (σ.comp T.inclusion)) : Prop :=
  ∀ p q (x : X.obj p q) (hS : S.holds x) (hT : T.holds x),
    left.lift.app p q ⟨x, hS⟩ = right.lift.app p q ⟨x, hT⟩

private noncomputable def gluedValue
    (left : DisplaySection A (σ.comp S.inclusion)) (right : DisplaySection A (σ.comp T.inclusion))
    (cover : Covers S T) {p q : Nat} (x : X.obj p q) : A.total.obj p q := by
  classical
  exact if hs : S.holds x then left.lift.app p q ⟨x, hs⟩
    else right.lift.app p q ⟨x, (cover p q x).resolve_left hs⟩

private theorem gluedValue_left
    (left : DisplaySection A (σ.comp S.inclusion)) (right : DisplaySection A (σ.comp T.inclusion))
    (cover : Covers S T) {p q : Nat} {x : X.obj p q} (hs : S.holds x) :
    gluedValue left right cover x = left.lift.app p q ⟨x, hs⟩ := by
  classical
  simp [gluedValue, hs]

private theorem gluedValue_right
    (left : DisplaySection A (σ.comp S.inclusion)) (right : DisplaySection A (σ.comp T.inclusion))
    (cover : Covers S T) (agree : AgreeOnIntersection left right) {p q : Nat}
    {x : X.obj p q} (ht : T.holds x) :
    gluedValue left right cover x = right.lift.app p q ⟨x, ht⟩ := by
  classical
  by_cases hs : S.holds x
  · exact (gluedValue_left left right cover hs).trans (agree p q x hs ht)
  · simp [gluedValue, hs]

/-- Gluing compatible sections gives the interpretation of disjunction elimination. -/
noncomputable def glueSections
    (left : DisplaySection A (σ.comp S.inclusion)) (right : DisplaySection A (σ.comp T.inclusion))
    (cover : Covers S T) (agree : AgreeOnIntersection left right) : DisplaySection A σ where
  lift.app _ _ := gluedValue left right cover
  lift.naturality {p p' q q'} f g x := by
    rcases cover p q x with h | h
    · rw [gluedValue_left left right cover (S.map_mem f g h), gluedValue_left left right cover h]
      exact left.lift.naturality f g ⟨x, h⟩
    · rw [gluedValue_right left right cover agree (T.map_mem f g h), gluedValue_right left right cover agree h]
      exact right.lift.naturality f g ⟨x, h⟩
  over p q x := by
    change A.proj.app p q (gluedValue left right cover x) = σ.app p q x
    rcases cover p q x with h | h
    · rw [gluedValue_left left right cover h]
      exact left.over p q ⟨x, h⟩
    · rw [gluedValue_right left right cover agree h]
      exact right.over p q ⟨x, h⟩

/-- Restricting the glued section to the left face gives the left branch. -/
theorem glueSections_left
    (left : DisplaySection A (σ.comp S.inclusion)) (right : DisplaySection A (σ.comp T.inclusion))
    (cover : Covers S T) (agree : AgreeOnIntersection left right) :
    (glueSections left right cover agree).precompose S.inclusion = left := by
  apply DisplaySection.ext
  intro p q x
  exact gluedValue_left left right cover x.2

/-- Restricting the glued section to the right face gives the right branch. -/
theorem glueSections_right
    (left : DisplaySection A (σ.comp S.inclusion)) (right : DisplaySection A (σ.comp T.inclusion))
    (cover : Covers S T) (agree : AgreeOnIntersection left right) :
    (glueSections left right cover agree).precompose T.inclusion = right := by
  apply DisplaySection.ext
  intro p q x
  exact gluedValue_right left right cover agree x.2

/-- A section is determined by its two restrictions on a cover. -/
theorem glueSections_unique
    {left : DisplaySection A (σ.comp S.inclusion)} {right : DisplaySection A (σ.comp T.inclusion)}
    (cover : Covers S T) (agree : AgreeOnIntersection left right) {b : DisplaySection A σ}
    (hl : b.precompose S.inclusion = left) (hr : b.precompose T.inclusion = right) :
    b = glueSections left right cover agree := by
  apply DisplaySection.ext
  intro p q x
  rcases cover p q x with h | h
  · exact (congrArg (fun z => z.lift.app p q ⟨x, h⟩) hl).trans
      (gluedValue_left left right cover h).symm
  · exact (congrArg (fun z => z.lift.app p q ⟨x, h⟩) hr).trans
      (gluedValue_right left right cover agree h).symm

/-- Any section extending both branches supplies the overlap equation. -/
theorem agreeOnIntersection_of_extension
    {left : DisplaySection A (σ.comp S.inclusion)} {right : DisplaySection A (σ.comp T.inclusion)}
    {b : DisplaySection A σ} (hl : b.precompose S.inclusion = left)
    (hr : b.precompose T.inclusion = right) : AgreeOnIntersection left right := by
  intro p q x hs ht
  exact (congrArg (fun z => z.lift.app p q ⟨x, hs⟩) hl).symm.trans
    (congrArg (fun z => z.lift.app p q ⟨x, ht⟩) hr)

/-- A cover pulls back along any map of test contexts. -/
theorem Covers.pullback (cover : Covers S T) {Y : BisimplicialSet.{u}} (f : BisimplicialHom Y X) :
    Covers (S.pullback f) (T.pullback f) :=
  fun p q y => cover p q (f.app p q y)

/-- Pulling back branch sections preserves their overlap equation. -/
theorem AgreeOnIntersection.pullback {left : DisplaySection A (σ.comp S.inclusion)}
    {right : DisplaySection A (σ.comp T.inclusion)} (agree : AgreeOnIntersection left right)
    {Y : BisimplicialSet.{u}} (f : BisimplicialHom Y X) :
    AgreeOnIntersection (σ := σ.comp f) (S := S.pullback f) (T := T.pullback f)
      (left.precompose (S.pullbackMap f)) (right.precompose (T.pullbackMap f)) :=
  fun p q y hs ht => agree p q (f.app p q y) hs ht

/-- Gluing commutes with base change, in particular with both interpreted
cube substitutions and ordinary context substitutions. -/
theorem glueSections_precompose
    (left : DisplaySection A (σ.comp S.inclusion)) (right : DisplaySection A (σ.comp T.inclusion))
    (cover : Covers S T) (agree : AgreeOnIntersection left right)
    {Y : BisimplicialSet.{u}} (f : BisimplicialHom Y X) :
    (glueSections left right cover agree).precompose f =
      glueSections (σ := σ.comp f) (S := S.pullback f) (T := T.pullback f)
        (left.precompose (S.pullbackMap f)) (right.precompose (T.pullbackMap f))
        (cover.pullback f) (agree.pullback f) := by
  apply DisplaySection.ext
  intro p q y
  let left' := left.precompose (S.pullbackMap f)
  let right' := right.precompose (T.pullbackMap f)
  change gluedValue left right cover (f.app p q y) =
    gluedValue (σ := σ.comp f) left' right' (cover.pullback f) y
  rcases cover p q (f.app p q y) with hs | ht
  · have hy : (S.pullback f).holds y := hs
    rw [gluedValue_left left right cover hs,
      gluedValue_left (σ := σ.comp f) left' right' (cover.pullback f) hy]
    rfl
  · have hy : (T.pullback f).holds y := ht
    rw [gluedValue_right left right cover agree ht,
      gluedValue_right (σ := σ.comp f) left' right' (cover.pullback f) (agree.pullback f) hy]
    rfl

/-- Empty-face elimination is the section on the empty locus. -/
def emptySection (A : Display Γ) (σ : BisimplicialHom X Γ) :
    DisplaySection A (σ.comp (Subobject.empty X).inclusion) where
  lift.app _ _ x := x.2.elim
  lift.naturality _ _ x := x.2.elim
  over _ _ x := x.2.elim

/-- The empty locus admits exactly one section of the display. -/
theorem emptySection_unique (b : DisplaySection A (σ.comp (Subobject.empty X).inclusion)) :
    b = emptySection A σ := by
  apply DisplaySection.ext
  intro _ _ x
  exact x.2.elim

/-- Empty-face elimination is stable under base change. -/
theorem emptySection_pullback {Y : BisimplicialSet.{u}} (f : BisimplicialHom Y X) :
    (emptySection A σ).precompose ((Subobject.empty X).pullbackMap f) =
      emptySection A (σ.comp f) := by
  apply DisplaySection.ext
  intro _ _ x
  exact x.2.elim

section InterpretedTopes

variable (D : DirectedInterval.{u}) {Ξ : CubeCtx} {Φ : TopeCtx}

/-- Interpret a further face in a context that already satisfies its local topes. -/
def interpretedFace (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain) (φ : Tope) :
    Subobject X :=
  (topeSubobject D φ).pullback ((topeContext D Φ).inclusion.comp ρ)

/-- A derivation of a disjunction gives an actual cover, by soundness of tope entailment. -/
theorem covers_of_entails (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain)
    {φ ψ : Tope} (h : TopeEntails Ξ Φ (.disj φ ψ)) :
    Covers (interpretedFace D ρ φ) (interpretedFace D ρ ψ) :=
  fun p q x => entails_sound D h (ρ.app p q x).1 (ρ.app p q x).2

/-- The semantic result of recOR is the unique extension of the two local sections. -/
noncomputable def recOr (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain)
    {φ ψ : Tope} (h : TopeEntails Ξ Φ (.disj φ ψ))
    (left : DisplaySection A (σ.comp (interpretedFace D ρ φ).inclusion))
    (right : DisplaySection A (σ.comp (interpretedFace D ρ ψ).inclusion))
    (agree : AgreeOnIntersection left right) : DisplaySection A σ :=
  glueSections left right (covers_of_entails D ρ h) agree

theorem recOr_left (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain)
    {φ ψ : Tope} (h : TopeEntails Ξ Φ (.disj φ ψ))
    (left : DisplaySection A (σ.comp (interpretedFace D ρ φ).inclusion))
    (right : DisplaySection A (σ.comp (interpretedFace D ρ ψ).inclusion))
    (agree : AgreeOnIntersection left right) :
    (recOr D ρ h left right agree).precompose (interpretedFace D ρ φ).inclusion = left :=
  glueSections_left left right (covers_of_entails D ρ h) agree

theorem recOr_right (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain)
    {φ ψ : Tope} (h : TopeEntails Ξ Φ (.disj φ ψ))
    (left : DisplaySection A (σ.comp (interpretedFace D ρ φ).inclusion))
    (right : DisplaySection A (σ.comp (interpretedFace D ρ ψ).inclusion))
    (agree : AgreeOnIntersection left right) :
    (recOr D ρ h left right agree).precompose (interpretedFace D ρ ψ).inclusion = right :=
  glueSections_right left right (covers_of_entails D ρ h) agree

/-- A context entailing a face factors through that face, with no change of points. -/
def entailedFace (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain)
    {φ : Tope} (h : TopeEntails Ξ Φ φ) : BisimplicialHom X (interpretedFace D ρ φ).domain where
  app p q x := ⟨x, entails_sound D h (ρ.app p q x).1 (ρ.app p q x).2⟩
  naturality _ _ _ := rfl

/-- recBOT is the empty-locus section reindexed to a context entailing bottom. -/
def recBot (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain)
    (h : TopeEntails Ξ Φ .bot) : DisplaySection A σ :=
  (emptySection A σ).precompose (entailedFace D ρ h)

theorem recBot_unique (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain)
    (h : TopeEntails Ξ Φ .bot) (b : DisplaySection A σ) : b = recBot D ρ h := by
  apply DisplaySection.ext
  intro p q x
  exact False.elim (entails_sound D h (ρ.app p q x).1 (ρ.app p q x).2)

/-- On an entailed face, forgetting the constraint computes to its prescribed
section. Natural refinement, including substitution, is built into the section. -/
theorem forget_agrees_of_entails (ρ : BisimplicialHom Γ (topeContext D (Ξ := Ξ) Φ).domain)
    {φ : Tope} (boundary : DisplaySection A (interpretedFace D ρ φ).inclusion)
    (b : DisplaySection (restrict boundary) σ) {Ψ : TopeCtx}
    (ρ' : BisimplicialHom X (topeContext D (Ξ := Ξ) Ψ).domain)
    (compatible : ∀ p q x, (ρ.app p q (σ.app p q x)).1 = (ρ'.app p q x).1)
    (h : TopeEntails Ξ Ψ φ) :
    ∀ p q x, (forgetSection boundary b).lift.app p q x =
      boundary.lift.app p q ⟨σ.app p q x,
        (congrArg (fun r : Points (D.diagram.obj p q) Ξ => holds D r.1 φ) (compatible p q x)).mpr
          (entails_sound D h (ρ'.app p q x).1 (ρ'.app p q x).2)⟩ := by
  intro p q x
  exact forget_agrees boundary b p q x _

end InterpretedTopes

end Semantics.RestrictionModel
