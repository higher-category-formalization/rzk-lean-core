import NativeYonedaAmbient
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor

/-! Reedy-fibrancy of the actual native Hₐ projection. The boundary is modeled
by the pinned two-point simplicial set of CylinderEndpointInnerFibration;
the argument below runs in bisimplicial sets and uses the ambient Reedy
Leibniz cotensor, not merely a columnwise inner fibration. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace NativeYoneda.Pointed.FatFibration
open Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev P := verticallyDiscrete.obj endpointPair.{u}
abbrev incl : P.{u} ⟶ J.{u} := verticallyDiscrete.map endpointInclusion.{u}
abbrev powP (X : BisimplicialSet.{u}) := (ihom P).obj X

def atB (b : Bool) (T : BisimplicialSet.{u}) : T ⟶ P ⊗ T where
  app n := {
    app d := ↾fun x => (ULift.up b,x)
    naturality := by intros; rfl }
  naturality := by intros; rfl

def assemble {T X : BisimplicialSet.{u}} (f g : T ⟶ X) : P ⊗ T ⟶ X where
  app n := {
    app d := ↾fun x => if x.1.down then (g.app n).app d x.2 else (f.app n).app d x.2
    naturality := by
      intro d e θ
      apply ConcreteCategory.hom_ext; rintro ⟨⟨b⟩,t⟩
      cases b
      · exact (f.app n).naturality_apply θ t
      · exact (g.app n).naturality_apply θ t }
  naturality := by
    intro n m θ
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨b⟩,t⟩
    cases b
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality θ) d) t
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality θ) d) t

theorem atB_natural {T S : BisimplicialSet.{u}} (b : Bool) (r : T ⟶ S) :
    atB b T ≫ P ◁ r = r ≫ atB b S := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl
theorem e0 {T X : BisimplicialSet.{u}} (f g : T ⟶ X) : atB false T ≫ assemble f g = f := rfl
theorem e1 {T X : BisimplicialSet.{u}} (f g : T ⟶ X) : atB true T ≫ assemble f g = g := rfl
theorem endpoints_ext {T X : BisimplicialSet.{u}} {f g : P ⊗ T ⟶ X}
    (l : atB false T ≫ f = atB false T ≫ g) (r : atB true T ≫ f = atB true T ≫ g) : f = g := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
  rintro ⟨⟨b⟩,x⟩; cases b
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app l n) d) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app r n) d) x

def evalB (b : Bool) (X : BisimplicialSet.{u}) : powP X ⟶ X := atB b _ ≫ (ihom.ev P).app X
theorem read {T X : BisimplicialSet.{u}} (b : Bool) (f : T ⟶ powP X) :
    atB b T ≫ uncurry f = f ≫ evalB b X := by
  rw [uncurry_eq,← Category.assoc,atB_natural,Category.assoc,evalB]

def pairIso (X : BisimplicialSet.{u}) : powP X ≅ X ⊗ X where
  hom := lift (evalB false X) (evalB true X)
  inv := curry (assemble (fst X X) (snd X X))
  hom_inv_id := by
    apply uncurry_injective; apply endpoints_ext
    · rw [read,read,Category.id_comp,Category.assoc,← read,uncurry_curry,e0,lift_fst]
    · rw [read,read,Category.id_comp,Category.assoc,← read,uncurry_curry,e1,lift_snd]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,← read,uncurry_curry,e0,Category.id_comp]
    · rw [Category.assoc,lift_snd,← read,uncurry_curry,e1,Category.id_comp]

theorem side (b : Bool) (T : BisimplicialSet.{u}) :
    atB b T ≫ incl ▷ T = entry T (if b then 1 else 0) := by
  cases b <;> apply NatTrans.ext <;> funext n <;> apply NatTrans.ext <;> funext d
            <;> apply ConcreteCategory.hom_ext <;> intro x <;> rfl
theorem face (b : Bool) (X : BisimplicialSet.{u}) :
    (pre incl).app X ≫ evalB b X = endpoint X (if b then 1 else 0) := by
  rw [← read,uncurry_pre,← Category.assoc,side,endpoint,uncurry_eq]
  rfl
theorem endpoint_restriction (X : BisimplicialSet.{u}) :
    endpoints X = (pre incl).app X ≫ (pairIso X).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · change lift _ _ ≫ fst X X = (_ ≫ lift _ _) ≫ fst X X
    rw [Category.assoc,lift_fst,lift_fst,face]; rfl
  · change lift _ _ ≫ snd X X = (_ ≫ lift _ _) ≫ snd X X
    rw [Category.assoc,lift_snd,lift_snd,face]; rfl

theorem endpoints_reedy {X : BisimplicialSet.{u}} (h : IsReedyFibrant X) : IsReedyFibration (endpoints X) := by
  let p := terminal.from X
  have hp := (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal p).2 h
  let sq := Functor.PullbackObjObj.ofIsTerminal internalHom incl p terminalIsTerminal
  have hk : IsReedyFibration ((pre incl).app X) := isReedyFibration_verticallyDiscreteLeibnizCotensor _ hp sq
  rw [endpoint_restriction]
  exact isReedyFibration_comp hk (isReedyFibration_of_isIso _)

/-- This holds before the additional Segal/completeness hypotheses of Yoneda.
It proves Reedy fibrancy over X, *not yet* the left-fibration property. -/
theorem reedy {X : BisimplicialSet.{u}} (h : IsReedyFibrant X) (a : Vertex X) :
    IsReedyFibration (fatProjection X a) :=
  isReedyFibration_of_isPullback (ambient_ordered X a) (endpoints_reedy h)
end
end NativeYoneda.Pointed.FatFibration
#print axioms NativeYoneda.Pointed.FatFibration.endpoint_restriction
#print axioms NativeYoneda.Pointed.FatFibration.endpoints_reedy
#print axioms NativeYoneda.Pointed.FatFibration.reedy
