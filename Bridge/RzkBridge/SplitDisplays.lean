import RzkBridge.BisimplicialPullback
import Semantics.Comprehension

/-!
# Split comprehension of small Reedy displays

A type is a small Reedy display together with a name into its base.
Precomposition of the name gives the split type action. A context
extension is the chosen geometric pullback along the name.
-/

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u v

/-- A small Reedy display with a name in its base from the current context.
Every small Reedy display over the context has a presentation named by the identity. -/
structure NamedDisplay (κ : Cardinal.{v}) (Γ : BisimplicialSet.{u}) where
  base : BisimplicialSet.{u}
  display : SmallReedyDisplay base κ
  name : Γ ⟶ base

namespace NamedDisplay

variable {κ : Cardinal.{v}} {Γ Δ Θ : BisimplicialSet.{u}}

def reindex (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ) : NamedDisplay κ Γ :=
  ⟨A.base, A.display, σ ≫ A.name⟩

theorem reindex_id (A : NamedDisplay κ Γ) : A.reindex (𝟙 Γ) = A :=
  congrArg (NamedDisplay.mk A.base A.display) (Category.id_comp A.name)

theorem reindex_comp (A : NamedDisplay κ Θ) (τ : Δ ⟶ Θ) (σ : Γ ⟶ Δ) :
    A.reindex (σ ≫ τ) = (A.reindex τ).reindex σ :=
  congrArg (NamedDisplay.mk A.base A.display) (Category.assoc σ τ A.name)

noncomputable def extension (A : NamedDisplay κ Γ) : BisimplicialSet.{u} :=
  pullback A.name A.display.proj

noncomputable def proj (A : NamedDisplay κ Γ) : A.extension ⟶ Γ :=
  pullback.fst _ _

noncomputable def displayLeg (A : NamedDisplay κ Γ) : A.extension ⟶ A.display.total :=
  pullback.snd _ _

theorem extension_pullback (A : NamedDisplay κ Γ) :
    IsPullback A.displayLeg A.proj A.display.proj A.name :=
  (IsPullback.of_hasPullback A.name A.display.proj).flip

/-- The actual extension projection is Reedy and carries the original size bound. -/
noncomputable def extensionDisplay (A : NamedDisplay κ Γ) : CartesianDisplay A.display A.name :=
  A.display.baseChange A.extension_pullback

/-- The fibrant part of the context tower is closed under these extensions. -/
theorem extension_fibrant (A : NamedDisplay κ Γ) (hΓ : IsReedyFibrant Γ) :
    IsReedyFibrant A.extension :=
  isReedyFibrant_of_isPullback A.extension_pullback A.display.reedy hΓ

/-- The cartesian map is determined by the new context projection followed
by the substitution, and the unchanged leg into the original display. -/
noncomputable def cartesianMap (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ) :
    (A.reindex σ).extension ⟶ A.extension :=
  pullback.lift ((A.reindex σ).proj ≫ σ) (A.reindex σ).displayLeg
    (by simp only [Category.assoc]; exact (A.reindex σ).extension_pullback.w.symm)

@[reassoc (attr := simp)]
theorem cartesianMap_proj (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ) :
    A.cartesianMap σ ≫ A.proj = (A.reindex σ).proj ≫ σ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem cartesianMap_displayLeg (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ) :
    A.cartesianMap σ ≫ A.displayLeg = (A.reindex σ).displayLeg :=
  pullback.lift_snd _ _ _

/-- Pasting the two displayed coordinates gives the pullback for the
composite name. Cancelling the original pullback gives this square. -/
theorem cartesianSquare (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ) :
    IsPullback (A.cartesianMap σ) (A.reindex σ).proj A.proj σ := by
  apply IsPullback.of_right _ (A.cartesianMap_proj σ) A.extension_pullback
  rw [cartesianMap_displayLeg]
  exact (A.reindex σ).extension_pullback

/-- The chosen base change is a small relative Reedy display over the new context. -/
noncomputable def baseChange (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ) :
    CartesianDisplay A.extensionDisplay.display σ :=
  A.extensionDisplay.display.baseChange (A.cartesianSquare σ)

/-- A different geometric pullback has a canonical comparison over both legs. -/
noncomputable def comparePullback (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ)
    {P : BisimplicialSet.{u}} {a : P ⟶ A.extension} {p : P ⟶ Γ}
    (h : IsPullback a p A.proj σ) : (A.reindex σ).extension ≅ P :=
  (A.cartesianSquare σ).isoIsPullback _ _ h

@[reassoc (attr := simp)]
theorem comparePullback_original (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ)
    {P : BisimplicialSet.{u}} {a : P ⟶ A.extension} {p : P ⟶ Γ}
    (h : IsPullback a p A.proj σ) : (A.comparePullback σ h).hom ≫ a = A.cartesianMap σ :=
  IsPullback.isoIsPullback_hom_fst _ _ (A.cartesianSquare σ) h

@[reassoc (attr := simp)]
theorem comparePullback_proj (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ)
    {P : BisimplicialSet.{u}} {a : P ⟶ A.extension} {p : P ⟶ Γ}
    (h : IsPullback a p A.proj σ) : (A.comparePullback σ h).hom ≫ p = (A.reindex σ).proj :=
  IsPullback.isoIsPullback_hom_snd _ _ (A.cartesianSquare σ) h

/-- Maps between extensions that preserve their context coordinate. -/
def Hom (A B : NamedDisplay κ Γ) :=
  { f : A.extension ⟶ B.extension // f ≫ B.proj = A.proj }

/-- Name an actual display over its own base. -/
def ofDisplay (A : SmallReedyDisplay Γ κ) : NamedDisplay κ Γ :=
  ⟨Γ, A, 𝟙 Γ⟩

/-- The identity-named presentation recovers the original total space over its base. -/
noncomputable def ofDisplayIso (A : SmallReedyDisplay Γ κ) :
    (ofDisplay A).extension ≅ A.total := by
  letI : IsIso (ofDisplay A).name := by change IsIso (𝟙 Γ); infer_instance
  have iso : IsIso (ofDisplay A).displayLeg := (ofDisplay A).extension_pullback.flip.isIso_snd_of_isIso
  exact @asIso _ _ _ _ (ofDisplay A).displayLeg iso

@[reassoc (attr := simp)]
theorem ofDisplayIso_hom_proj (A : SmallReedyDisplay Γ κ) :
    (ofDisplayIso A).hom ≫ A.proj = (ofDisplay A).proj := by
  change (ofDisplay A).displayLeg ≫ A.proj = (ofDisplay A).proj
  simpa only [ofDisplay, Category.comp_id] using (ofDisplay A).extension_pullback.w

end NamedDisplay

/-- The context category has the standard terminal bisimplicial diagram. -/
noncomputable def terminalContext : BisimplicialSet.{u} := ⊤_ _

noncomputable def terminalContextIsTerminal : IsTerminal (terminalContext.{u}) := terminalIsTerminal

/-- Split choices act on names by ordinary categorical precomposition. -/
noncomputable abbrev splitDisplays (κ : Cardinal.{v}) : Semantics.SplitComprehensionCat where
  Ctx := BisimplicialSet.{u}
  Subst Γ Δ := Γ ⟶ Δ
  idSubst Γ := 𝟙 Γ
  compSubst g f := f ≫ g
  comp_id f := Category.comp_id f
  id_comp f := Category.id_comp f
  comp_assoc f g h := Category.assoc h g f
  Ty Γ := NamedDisplay κ Γ
  TyHom A B := NamedDisplay.Hom A B
  idTyHom A := ⟨𝟙 _, Category.id_comp A.proj⟩
  compTyHom g f := ⟨f.val ≫ g.val, by rw [Category.assoc, g.property, f.property]⟩
  reindexTy σ A := A.reindex σ
  reindexTy_id A := A.reindex_id
  reindexTy_comp τ σ A := A.reindex_comp τ σ
  ext _ A := A.extension
  proj A := A.proj

namespace NamedDisplay

variable {κ : Cardinal.{v}} {Γ Δ Θ : BisimplicialSet.{u}}

noncomputable def comprehensionSquare (A : NamedDisplay κ Δ) (σ : Γ ⟶ Δ) :
    Semantics.ComprehensionSquare (splitDisplays.{u, v} κ) σ A where
  map := A.cartesianMap σ
  commutes := A.cartesianMap_proj σ
  lift δ f h :=
    let square := A.cartesianSquare σ
    ⟨square.lift f δ h, square.lift_snd _ _ _, square.lift_fst _ _ _⟩
  lift_unique δ f h g p m := by
    let square := A.cartesianSquare σ
    exact square.hom_ext (m.trans (square.lift_fst _ _ _).symm)
      (p.trans (square.lift_snd _ _ _).symm)

/-- Transport along equality of the names preserves both pullback legs. -/
private theorem changeSource_legs {V X : BisimplicialSet.{u}} (D : SmallReedyDisplay V κ)
    {n n' : Γ ⟶ V} (e : n = n') (p : X ⟶ Δ) (a : X ⟶ D.total)
    (f : (NamedDisplay.mk V D n).extension ⟶ X) (σ : Γ ⟶ Δ)
    (hp : f ≫ p = (NamedDisplay.mk V D n).proj ≫ σ)
    (ha : f ≫ a = (NamedDisplay.mk V D n).displayLeg) :
    let g := Semantics.changeSource (M := splitDisplays.{u, v} κ)
      (congrArg (NamedDisplay.mk V D) e) f
    g ≫ p = (NamedDisplay.mk V D n').proj ≫ σ ∧
      g ≫ a = (NamedDisplay.mk V D n').displayLeg := by
  cases e
  exact ⟨hp, ha⟩

theorem square_id (A : NamedDisplay κ Γ) :
    Semantics.changeSource (M := splitDisplays.{u, v} κ) A.reindex_id
      (A.cartesianMap (𝟙 Γ)) = 𝟙 A.extension := by
  have legs := changeSource_legs A.display (Category.id_comp A.name) A.proj A.displayLeg
    (A.cartesianMap (𝟙 Γ)) (𝟙 Γ) (A.cartesianMap_proj _) (A.cartesianMap_displayLeg _)
  apply pullback.hom_ext
  · change _ ≫ A.proj = 𝟙 A.extension ≫ A.proj
    rw [Category.id_comp]
    exact legs.1.trans (Category.comp_id A.proj)
  · change _ ≫ A.displayLeg = 𝟙 A.extension ≫ A.displayLeg
    rw [Category.id_comp]
    exact legs.2

theorem square_comp (A : NamedDisplay κ Θ) (τ : Δ ⟶ Θ) (σ : Γ ⟶ Δ) :
    Semantics.changeSource (M := splitDisplays.{u, v} κ) (A.reindex_comp τ σ)
      (A.cartesianMap (σ ≫ τ)) = (A.reindex τ).cartesianMap σ ≫ A.cartesianMap τ := by
  have legs := changeSource_legs A.display (Category.assoc σ τ A.name) A.proj A.displayLeg
    (A.cartesianMap (σ ≫ τ)) (σ ≫ τ) (A.cartesianMap_proj _) (A.cartesianMap_displayLeg _)
  apply pullback.hom_ext
  · change _ ≫ A.proj = _
    have projected : ((A.reindex τ).reindex σ).proj ≫ (σ ≫ τ) =
        ((A.reindex τ).cartesianMap σ ≫ A.cartesianMap τ) ≫ A.proj := by
      simp only [Category.assoc, cartesianMap_proj, cartesianMap_proj_assoc]
    exact legs.1.trans projected
  · change _ ≫ A.displayLeg = _
    have projected : ((A.reindex τ).reindex σ).displayLeg =
        ((A.reindex τ).cartesianMap σ ≫ A.cartesianMap τ) ≫ A.displayLeg := by
      rw [Category.assoc, A.cartesianMap_displayLeg]
      exact ((A.reindex τ).cartesianMap_displayLeg σ).symm
    exact legs.2.trans projected

end NamedDisplay

/-- Chosen cartesian squares and the action of type morphisms on extensions. -/
noncomputable def splitDisplayComprehension (κ : Cardinal.{v}) :
    Semantics.Comprehension (splitDisplays.{u, v} κ) where
  square σ A := A.comprehensionSquare σ
  square_id A := A.square_id
  square_comp τ σ A := A.square_comp τ σ
  typeMap f := f.val
  typeMap_proj f := f.property
  typeMap_id _ := rfl
  typeMap_comp _ _ := rfl

end RzkBridge
