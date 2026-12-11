import RzkBridge.SplitDisplays
import RzkBridge.OrdinalDisplays

/-!
# Size of the raw split presentation

Literal classification of every cardinal-small named display would require
enough codes to distinguish the names of even trivial displays. This
gives an obstruction to using the raw split presentation as the domain
of an exactly decoded nested classifier.
-/

open CategoryTheory Functor Limits Opposite HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge

universe u

private abbrev constantSpaceFunctor : Type u ⥤ BisimplicialSet.{u} :=
  (Functor.const Degree : Type u ⥤ SSet.{u}) ⋙ (Functor.const Degree : SSet.{u} ⥤ BisimplicialSet.{u})

/-- The discrete one-point context. -/
abbrev pointContext : BisimplicialSet.{u} := constantSpaceFunctor.obj PUnit.{u + 1}

def pointContextIsTerminal : IsTerminal (pointContext.{u}) :=
  Functor.isTerminalConst _ (Functor.isTerminalConst _ Types.isTerminalPUnit)

abbrev zeroDegree : Degree := op ⦋0⦌

private theorem weightedIdentity (X : BisimplicialSet.{u}) (K : SSet.{u}) :
    horizontalWeightedLimitMap (𝟙 X) K = 𝟙 (horizontalWeightedLimit X K) := by
  ext d a
  change a ≫ whiskerRight (𝟙 X) ((evaluation Degree (Type u)).obj d) = a
  have hid : whiskerRight (𝟙 X) ((evaluation Degree (Type u)).obj d) = 𝟙 (horizontalColumn X d) := by
    ext n x
    rfl
  exact (congrArg (a ≫ ·) hid).trans (Category.comp_id a)

private theorem reedyIdentity (X : BisimplicialSet.{u}) : IsReedyFibration (𝟙 X) := by
  intro n
  let f := horizontalWeightedLimitMap (𝟙 X) (∂Δ[n] : SSet.{u})
  let g := matchingMap X n
  let : IsIso f := by
    dsimp only [f]
    rw [weightedIdentity]
    infer_instance
  let : IsIso (pullback.snd f g) := (IsPullback.of_hasPullback f g).isIso_snd_of_isIso
  have equality : relativeMatchingMap (𝟙 X) n ≫ pullback.snd f g = 𝟙 _ := pullback.lift_snd _ _ _
  let : IsIso (relativeMatchingMap (𝟙 X) n) := IsIso.of_isIso_fac_right equality
  infer_instance

/-- Every identity display has a singleton fiber at every bisimplex. -/
noncomputable def identityDisplay (X : BisimplicialSet.{u}) {κ : Cardinal.{u}} (bound : 1 < κ) :
    SmallReedyDisplay X κ where
  total := X
  proj := 𝟙 X
  reedy := reedyIdentity X
  small b := by
    let equiv : Fiber (𝟙 X) b ≃ PUnit.{u + 1} :=
      ⟨fun _ => PUnit.unit, fun _ => ⟨b, rfl⟩,
        fun y => Subtype.ext y.2.symm, fun y => Subsingleton.elim _ y⟩
    simpa only [Cardinal.mk_congr equiv, Cardinal.mk_punit, Cardinal.lift_id] using bound

/-- Keep a different name for every chosen point of a constant base.
The extension fibers are still singletons. -/
noncomputable def namedIdentity {κ : Cardinal.{u}} (bound : 1 < κ) {P : Type u} (x : P) :
    NamedDisplay κ (pointContext.{u}) :=
  ⟨constantSpaceFunctor.obj P, identityDisplay _ bound, constantSpaceFunctor.map (↾fun _ => x)⟩

theorem namedIdentity_injective {κ : Cardinal.{u}} (bound : 1 < κ) (P : Type u) :
    Function.Injective (namedIdentity (P := P) bound) := by
  intro x y eq
  have names : HEq (namedIdentity bound x).name (namedIdentity bound y).name := by rw [eq]
  have equal : (namedIdentity bound x).name = (namedIdentity bound y).name := eq_of_heq names
  exact congrArg (fun f : pointContext.{u} ⟶ constantSpaceFunctor.obj P =>
    (f.app zeroDegree).app zeroDegree PUnit.unit) equal

private theorem pointSubsingleton (m n : Degree) : Subsingleton (((pointContext.{u}).obj m).obj n) := by
  change Subsingleton PUnit.{u + 1}
  infer_instance

/-- A global point in a bisimplicial set is determined by its value in
bidegree zero. All its other values follow by degeneracy. -/
theorem pointMap_injective (X : BisimplicialSet.{u}) :
    Function.Injective (fun f : pointContext.{u} ⟶ X => (f.app zeroDegree).app zeroDegree PUnit.unit) := by
  intro f g eq
  apply NatTrans.ext
  funext m
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro y
  have hy : y = PUnit.unit := (pointSubsingleton m n).elim _ _
  subst y
  let α : zeroDegree ⟶ m := (SimplexCategory.const m.unop ⦋0⦌ 0).op
  let β : zeroDegree ⟶ n := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  have hf := mapCell_natural f α β PUnit.unit
  have hg := mapCell_natural g α β PUnit.unit
  exact hf.trans ((congrArg (mapCell X α β) eq).trans hg.symm)

/-- Sections over the one-point context use the actual display projection. -/
abbrev PointSection {X : BisimplicialSet.{u}} (p : X ⟶ pointContext.{u}) :=
  { sectionMap : pointContext.{u} ⟶ X // sectionMap ≫ p = 𝟙 pointContext.{u} }

/-- Evaluation remembers a point of the real bidegree-zero projection fiber. -/
def pointSectionFiber {X : BisimplicialSet.{u}} {p : X ⟶ pointContext.{u}} (s : PointSection p) :
    Fiber p (m := zeroDegree) (n := zeroDegree) PUnit.unit :=
  ⟨(s.val.app zeroDegree).app zeroDegree PUnit.unit, (pointSubsingleton zeroDegree zeroDegree).elim _ _⟩

theorem pointSectionFiber_injective {X : BisimplicialSet.{u}} (p : X ⟶ pointContext.{u}) :
    Function.Injective (pointSectionFiber (p := p)) := by
  intro s t eq
  exact Subtype.ext (pointMap_injective X (congrArg Subtype.val eq))

/-- No lower universe that is small at the next level can literally decode
every raw small named display. The proof uses names of singleton fibers,
so an exact decoder on canonical representatives can avoid this obstruction. -/
theorem noExactRawClassifier {κ μ : Cardinal.{u}} (bound : 1 < κ)
    (U : SmallReedyDisplay (pointContext.{u}) μ)
    (Small : NamedDisplay κ (pointContext.{u}) → Prop)
    (tagsSmall : ∀ x : μ.out, Small (namedIdentity bound x))
    (classify : ∀ A, Small A → PointSection U.proj)
    (decode : PointSection U.proj → NamedDisplay κ (pointContext.{u}))
    (roundTrip : ∀ A h, decode (classify A h) = A) : False := by
  let encode := fun x : μ.out => classify (namedIdentity bound x) (tagsSmall x)
  have encodeInjective : Function.Injective encode := by
    intro x y h
    change classify (namedIdentity bound x) _ = classify (namedIdentity bound y) _ at h
    exact namedIdentity_injective bound _ ((roundTrip _ _).symm.trans
      ((congrArg decode h).trans (roundTrip _ _)))
  let codes := pointSectionFiber ∘ encode
  have injective : Function.Injective codes := (pointSectionFiber_injective U.proj).comp encodeInjective
  have enough := Cardinal.mk_le_of_injective injective
  rw [Cardinal.mk_out] at enough
  have small := U.small (m := zeroDegree) (n := zeroDegree) PUnit.unit
  exact (not_lt_of_ge enough) (by simpa only [Cardinal.lift_id] using small)

end RzkBridge
