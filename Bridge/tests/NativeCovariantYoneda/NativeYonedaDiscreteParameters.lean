import NativeYonedaNerveStationary
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace NativeYoneda.Flat
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Simplicial discreteness *on the nose up to isomorphism*: all structure
maps are isomorphisms, not just weak equivalences. -/
def LocallyConstant (D : SSet.{u}) : Prop := ∀ ⦃d e : SimplexCategoryᵒᵖ⦄ (r : d ⟶ e), IsIso (D.map r)
private theorem sd₀ (T : SSet.{u}) : T.σ (0:Fin 1) ≫ T.δ (0:Fin 2) = 𝟙 _ :=
  T.δ_comp_σ_self (i:=(0:Fin 1))
private theorem sd₁ (T : SSet.{u}) : T.σ (0:Fin 1) ≫ T.δ (1:Fin 2) = 𝟙 _ :=
  T.δ_comp_σ_succ (i:=(0:Fin 1))
theorem equal_faces {D : SSet.{u}} (h : LocallyConstant D) :
    D.δ (0:Fin 2) = D.δ (1:Fin 2) := by
  let : IsIso (D.σ (0:Fin 1)) := h _
  apply (cancel_epi (D.σ (0:Fin 1))).1
  rw [sd₀,sd₁]
/-- Products with extra parameters cannot hide variation between the two
ends of an edge if the simplicial target is locally constant. -/
theorem stationary {D I : SSet.{u}} (hD : LocallyConstant D) {s t : I _⦋0⦌}
    (a : SSet.Edge s t) (K M : SSet.{u}) (F : K ⊗ (M ⊗ I) ⟶ D) :
    (K ◁ lift (𝟙 M) (SSet.const s)) ≫ F = (K ◁ lift (𝟙 M) (SSet.const t)) ≫ F := by
  let l : K ⊗ M ⟶ D := K ◁ lift (𝟙 M) (SSet.const s) ≫ F
  let r : K ⊗ M ⟶ D := K ◁ lift (𝟙 M) (SSet.const t) ≫ F
  have vert (x : (K ⊗ M) _⦋0⦌) : l.app _ x = r.app _ x := by
    obtain ⟨k,m⟩ := x
    let w : (K ⊗ (M ⊗ I)) _⦋1⦌ := (K.σ 0 k,(M.σ 0 m,a.edge))
    have q₀ := F.naturality_apply (SimplexCategory.δ (0:Fin 2)).op w
    have q₁ := F.naturality_apply (SimplexCategory.δ (1:Fin 2)).op w
    change F.app _ (K.δ 0 (K.σ 0 k),(M.δ 0 (M.σ 0 m),I.δ 0 a.edge)) = D.δ 0 (F.app _ w) at q₀
    change F.app _ (K.δ 1 (K.σ 0 k),(M.δ 1 (M.σ 0 m),I.δ 1 a.edge)) = D.δ 1 (F.app _ w) at q₁
    simp only [← CategoryTheory.comp_apply, sd₀,sd₁, CategoryTheory.id_apply] at q₀ q₁
    rw [a.tgt_eq] at q₀
    rw [a.src_eq,← equal_faces hD] at q₁
    have hz (x : I _⦋0⦌) : (SSet.const (X:=M) x).app _ m = x := by
      change I.map (⦋0⦌.const ⦋0⦌ 0).op x = x
      have e : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
      simp [e]
    change F.app _ (k,(m,(SSet.const (X:=M) s).app _ m)) = F.app _ (k,(m,(SSet.const (X:=M) t).app _ m))
    rw [hz,hz]; exact q₁.trans q₀.symm
  change l = r
  apply SSet.hom_ext; intro d
  apply ConcreteCategory.hom_ext; intro w
  let θ : d ⟶ op ⦋0⦌ := (⦋0⦌.const d.unop 0).op
  let : IsIso (D.map θ) := hD θ
  apply (mono_iff_injective (D.map θ)).1 inferInstance
  rw [← l.naturality_apply, ← r.naturality_apply]
  exact vert _
end
end NativeYoneda.Flat
#print axioms NativeYoneda.Flat.stationary
