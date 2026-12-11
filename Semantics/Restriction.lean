import Semantics.ShapeContexts

/-!
# Restrictions of bisimplicial displays

The total space of the restriction consists of points whose restrictions
agree with the given section whenever their base enters the face. The
defining test ranges over all arrows into the current bidegree.
-/

namespace Semantics

universe u

/-- A boundary in a comprehension model is a section over the face
inclusion, at the pullback of the ambient type. -/
structure SpecifiedBoundary (M : CCTTWithShapes) {Γ : M.Ctx} (A : M.Ty Γ) (φ : M.Shape Γ) where
  face : M.FaceContext φ
  value : Section M.toSplitComprehensionCat (M.reindexTy face.inclusion A)

namespace RestrictionModel

open ShapeContexts

/-- A display is a lawful total diagram with a natural projection. -/
structure Display (Γ : BisimplicialSet.{u}) where
  total : BisimplicialSet.{u}
  laws : total.IsDiagram
  proj : BisimplicialHom total Γ

/-- A section at a test context is a lift of its map to the base. -/
structure DisplaySection {Γ X : BisimplicialSet.{u}} (A : Display Γ) (σ : BisimplicialHom X Γ) where
  lift : BisimplicialHom X A.total
  over : ∀ p q x, A.proj.app p q (lift.app p q x) = σ.app p q x

variable {Γ X : BisimplicialSet.{u}} {A : Display Γ} {S : Subobject Γ}

theorem DisplaySection.ext {σ : BisimplicialHom X Γ} {a b : DisplaySection A σ}
    (h : ∀ p q x, a.lift.app p q x = b.lift.app p q x) : a = b := by
  have e : a.lift = b.lift := BisimplicialHom.ext h
  cases a
  cases b
  cases e
  rfl

/-- Precomposing a section reindexes it over the composite base map. -/
def DisplaySection.precompose {Z : BisimplicialSet.{u}} {σ : BisimplicialHom X Γ}
    (a : DisplaySection A σ) (f : BisimplicialHom Z X) : DisplaySection A (σ.comp f) where
  lift := a.lift.comp f
  over p q z := a.over p q (f.app p q z)

/-- Boundary agreement is checked after every change of simplicial degree. -/
def Allowed (a : DisplaySection A S.inclusion) {p q : Nat} (x : A.total.obj p q) : Prop :=
  ∀ {p' q'} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (h : S.holds (A.proj.app p' q' (A.total.map f g x))),
    A.total.map f g x = a.lift.app p' q' ⟨A.proj.app p' q' (A.total.map f g x), h⟩

/-- Stability follows by testing the composite simplicial operator. -/
def restrictionSubobject (a : DisplaySection A S.inclusion) : Subobject A.total where
  holds x := Allowed a x
  map_mem f g x hx := by
    intro p' q' f' g' h
    have step := A.laws.map_comp f g f' g' x
    have he := congrArg (A.proj.app p' q') step
    have hc : S.holds (A.proj.app p' q' (A.total.map (f.comp f') (g.comp g') x)) := he.symm ▸ h
    calc
      _ = A.total.map (f.comp f') (g.comp g') x := step.symm
      _ = a.lift.app p' q' ⟨_, hc⟩ := hx (f.comp f') (g.comp g') hc
      _ = _ := congrArg (a.lift.app p' q') (Subtype.ext he)

def restrict (a : DisplaySection A S.inclusion) : Display Γ where
  total := (restrictionSubobject a).domain
  laws := (restrictionSubobject a).domain_laws A.laws
  proj := A.proj.comp (restrictionSubobject a).inclusion

/-- The forgetful map is the inclusion of the constrained total space. -/
def forget (a : DisplaySection A S.inclusion) : BisimplicialHom (restrict a).total A.total :=
  (restrictionSubobject a).inclusion

def forgetSection (a : DisplaySection A S.inclusion) {σ : BisimplicialHom X Γ}
    (b : DisplaySection (restrict a) σ) : DisplaySection A σ where
  lift := (forget a).comp b.lift
  over := b.over

/-- The equation on the face after pulling the boundary to a test context. -/
def Agrees (a : DisplaySection A S.inclusion) {σ : BisimplicialHom X Γ}
    (b : DisplaySection A σ) : Prop :=
  ∀ p q x (h : S.holds (σ.app p q x)),
    b.lift.app p q x = a.lift.app p q ⟨σ.app p q x, h⟩

theorem allowed_current (a : DisplaySection A S.inclusion) {p q} {x : A.total.obj p q}
    (hx : Allowed a x) (h : S.holds (A.proj.app p q x)) :
    x = a.lift.app p q ⟨A.proj.app p q x, h⟩ := by
  have hm : S.holds (A.proj.app p q (A.total.map (SimplexHom.id p) (SimplexHom.id q) x)) := by
    rw [A.laws.map_id x]
    exact h
  simpa only [A.laws.map_id x] using hx (SimplexHom.id p) (SimplexHom.id q) hm

/-- The forgotten section computes to the prescribed section on the face. -/
theorem forget_agrees (a : DisplaySection A S.inclusion) {σ : BisimplicialHom X Γ}
    (b : DisplaySection (restrict a) σ) : Agrees a (forgetSection a b) := by
  intro p q x h
  have hbase := b.over p q x
  change A.proj.app p q (b.lift.app p q x).1 = σ.app p q x at hbase
  have hb : S.holds (A.proj.app p q (b.lift.app p q x).1) := hbase.symm ▸ h
  have he := allowed_current a (b.lift.app p q x).2 hb
  simpa only [forgetSection, forget, BisimplicialHom.comp, Subobject.inclusion, hbase] using he

/-- A natural section that agrees on the face factors through the constraint
at all degrees, since naturality transports the agreement along each test arrow. -/
def extendSection (a : DisplaySection A S.inclusion) {σ : BisimplicialHom X Γ}
    (b : DisplaySection A σ) (e : Agrees a b) : DisplaySection (restrict a) σ where
  lift.app p q x := ⟨b.lift.app p q x, by
    intro p' q' f g h
    have step := (b.lift.naturality f g x).symm
    have he := (congrArg (A.proj.app p' q') step).trans (b.over p' q' (X.map f g x))
    have hx : S.holds (σ.app p' q' (X.map f g x)) := he ▸ h
    calc
      _ = b.lift.app p' q' (X.map f g x) := step
      _ = a.lift.app p' q' ⟨_, hx⟩ := e p' q' (X.map f g x) hx
      _ = _ := congrArg (a.lift.app p' q') (Subtype.ext he.symm)⟩
  lift.naturality f g x := Subtype.ext (b.lift.naturality f g x)
  over := b.over

theorem forget_extend (a : DisplaySection A S.inclusion) {σ : BisimplicialHom X Γ}
    (b : DisplaySection A σ) (e : Agrees a b) :
    forgetSection a (extendSection a b e) = b := by
  apply DisplaySection.ext
  intros
  rfl

theorem extend_forget (a : DisplaySection A S.inclusion) {σ : BisimplicialHom X Γ}
    (b : DisplaySection (restrict a) σ) :
    extendSection a (forgetSection a b) (forget_agrees a b) = b := by
  apply DisplaySection.ext
  intros
  rfl

/-- Pointwise equality of the forgotten sections determines their lifts uniquely. -/
theorem forget_injective (a : DisplaySection A S.inclusion) {σ : BisimplicialHom X Γ}
    {b c : DisplaySection (restrict a) σ} (h : forgetSection a b = forgetSection a c) : b = c := by
  apply DisplaySection.ext
  intro p q x
  apply Subtype.ext
  exact congrArg (fun s => s.lift.app p q x) h

/-- The split pullback display has the two coordinates of the actual pullback. -/
def Display.pullback (A : Display Γ) (σ : BisimplicialHom X Γ) (laws : X.IsDiagram) : Display X where
  total.obj p q := {x : X.obj p q × A.total.obj p q // A.proj.app p q x.2 = σ.app p q x.1}
  total.map f g x := ⟨(X.map f g x.1.1, A.total.map f g x.1.2), by
    exact (A.proj.naturality f g x.1.2).trans
      ((congrArg (Γ.map f g) x.2).trans (σ.naturality f g x.1.1).symm)⟩
  laws.map_id x := Subtype.ext (Prod.ext (laws.map_id x.1.1) (A.laws.map_id x.1.2))
  laws.map_comp f g f' g' x :=
    Subtype.ext (Prod.ext (laws.map_comp f g f' g' x.1.1) (A.laws.map_comp f g f' g' x.1.2))
  proj.app _ _ x := x.1.1
  proj.naturality _ _ _ := rfl

def DisplaySection.pullback (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) : DisplaySection (A.pullback σ laws) (S.pullback σ).inclusion where
  lift.app p q x :=
    let y := (S.pullbackMap σ).app p q x
    ⟨(x.1, a.lift.app p q y), a.over p q y⟩
  lift.naturality f g x := Subtype.ext (Prod.ext rfl
    ((congrArg (a.lift.app _ _) ((S.pullbackMap σ).naturality f g x)).trans
      (a.lift.naturality f g ((S.pullbackMap σ).app _ _ x))))
  over _ _ _ := rfl

/-- Reindexing the face and the prescribed section tests exactly the same
points as reindexing the original display's restriction. -/
theorem allowed_pullback (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) {p q} (x : (A.pullback σ laws).total.obj p q) :
    Allowed (a.pullback σ laws) x ↔ Allowed a x.1.2 := by
  constructor
  · intro h p' q' f g hs
    let y := (A.pullback σ laws).total.map f g x
    have hf : S.holds (σ.app p' q' y.1.1) := y.2 ▸ hs
    have he := congrArg (fun z : (A.pullback σ laws).total.obj p' q' => z.1.2) (h f g hf)
    change A.total.map f g x.1.2 = a.lift.app p' q' ⟨σ.app p' q' y.1.1, hf⟩ at he
    exact he.trans (congrArg (a.lift.app p' q') (Subtype.ext y.2.symm))
  · intro h p' q' f g hf
    let y := (A.pullback σ laws).total.map f g x
    have hs : S.holds (A.proj.app p' q' y.1.2) := y.2.symm ▸ hf
    have he := h f g hs
    exact Subtype.ext (Prod.ext rfl (he.trans (congrArg (a.lift.app p' q') (Subtype.ext y.2))))

/-- Move the membership proof from the original restricted fiber to the reindexed fiber. -/
def restrictPullbackTo (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) :
    BisimplicialHom ((restrict a).pullback σ laws).total (restrict (a.pullback σ laws)).total where
  app p q x :=
    let y : (A.pullback σ laws).total.obj p q := ⟨(x.1.1, x.1.2.1), x.2⟩
    ⟨y, (allowed_pullback a σ laws y).mpr x.1.2.2⟩
  naturality _ _ _ := rfl

/-- Move the reindexed membership proof to the fiber of the original restriction. -/
def restrictPullbackFrom (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) :
    BisimplicialHom (restrict (a.pullback σ laws)).total ((restrict a).pullback σ laws).total where
  app _ _ x := ⟨(x.1.1.1, ⟨x.1.1.2, (allowed_pullback a σ laws x.1).mp x.2⟩), x.1.2⟩
  naturality _ _ _ := rfl

theorem restrictPullback_from_to (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) :
    (restrictPullbackFrom a σ laws).comp (restrictPullbackTo a σ laws) =
      BisimplicialHom.id ((restrict a).pullback σ laws).total := by
  apply BisimplicialHom.ext
  intros
  rfl

theorem restrictPullback_to_from (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) :
    (restrictPullbackTo a σ laws).comp (restrictPullbackFrom a σ laws) =
      BisimplicialHom.id (restrict (a.pullback σ laws)).total := by
  apply BisimplicialHom.ext
  intros
  rfl

/-- Reindex the inclusion into the original ambient display. -/
def pullbackForget (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) :
    BisimplicialHom ((restrict a).pullback σ laws).total (A.pullback σ laws).total where
  app _ _ x := ⟨(x.1.1, x.1.2.1), x.2⟩
  naturality _ _ _ := rfl

/-- The comparison of the two split presentations respects forgetting. -/
theorem forget_pullback (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) :
    (forget (a.pullback σ laws)).comp (restrictPullbackTo a σ laws) = pullbackForget a σ laws :=
  rfl

theorem restrictPullback_over (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) :
    (restrict (a.pullback σ laws)).proj.comp (restrictPullbackTo a σ laws) =
      ((restrict a).pullback σ laws).proj :=
  rfl

end RestrictionModel

end Semantics
