import NativeYonedaNerveRect
open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial
namespace NativeYoneda.NerveRigidity
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
abbrev gen (n : ℕ) : (Δ[n] : SSet.{u}) _⦋n⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
abbrev ct {n : ℕ} (m : ℕ) (i : Fin (n+1)) : (Δ[n] : SSet.{u}) _⦋m⦌ :=
  SSet.stdSimplex.objEquiv.symm (⦋m⦌.const ⦋n⦌ i)
theorem standard {C : Type u} [SmallCategory C] {n : ℕ}
    (P : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ nerve C)
    (hv : ∀ i, ∃ c : C, P.app (op ⦋1⦌) (ct 1 i, gen 1) = (Functor.const _).obj c) :
    P.app (op ⦋n⦌) (gen n,ct n (0:Fin 2)) = P.app _ (gen n,ct n (1:Fin 2)) := by
  let D := SSet.prodStdSimplex.isoNerve.{u} n 1
  let F : Rect.{u} n ⥤ C := (nerveFunctor.preimage (X := Cat.of (Rect.{u} n)) (Y := Cat.of C) (D.inv ≫ P)).toFunctor
  have e : D.hom ≫ nerveMap F = P := by
    change D.hom ≫ nerveFunctor.map (nerveFunctor.preimage (X := Cat.of (Rect.{u} n)) (Y := Cat.of C) (D.inv ≫ P)) = _
    rw [Functor.map_preimage, Iso.hom_inv_id_assoc]
  have eh (i : Fin (n+1)) : ∃ c, line i ⋙ F = (Functor.const _).obj c := by
    obtain ⟨c,hc⟩ := hv i
    refine ⟨c, ?_⟩
    rw [← e] at hc
    exact hc
  rw [← e]
  exact levels_equal F eh

/-- A homotopy into an ordinary nerve that is constant at every vertex
has equal endpoint maps, regardless of parallel arrows or automorphisms. -/
theorem stationary {C : Type u} [SmallCategory C] {T : SSet.{u}}
    (K : T ⊗ Δ[1] ⟶ nerve C)
    (hv : ∀ a : T _⦋0⦌, ∃ c : C, ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ T) ▷ Δ[1]) ≫ K =
      SSet.const (nerveEquiv.symm c)) : SSet.ι₀ ≫ K = SSet.ι₁ ≫ K := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext; intro y
  let z : (Δ[n] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm y
  let P : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ nerve C := (z ▷ Δ[1]) ≫ K
  have hv' (i : Fin (n+1)) : ∃ c : C, P.app (op ⦋1⦌) (ct 1 i,gen 1) = (Functor.const _).obj c := by
    let v : (Δ[n] : SSet.{u}) _⦋0⦌ := ct 0 i
    obtain ⟨c,hc⟩ := hv (z.app _ v)
    refine ⟨c, ?_⟩
    have t : ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ▷ Δ[1]) ≫ P =
        SSet.const (nerveEquiv.symm c) := by
      change _ ≫ (z ▷ _) ≫ K = _
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, SSet.const_comp, hc]
    have q := ConcreteCategory.congr_hom (NatTrans.congr_app t (op ⦋1⦌))
      ((ct 1 (0:Fin 1),gen 1) : ((Δ[0]:SSet.{u}) ⊗ Δ[1]) _⦋1⦌)
    exact q
  have h := standard P hv'
  change K.app _ ((z.app _ (gen n)),ct n (0:Fin 2)) = K.app _ ((z.app _ (gen n)),ct n (1:Fin 2)) at h
  have hz : z.app _ (gen n) = y := SSet.yonedaEquiv.apply_symm_apply _
  rw [hz] at h
  exact h
end
end NativeYoneda.NerveRigidity
#print axioms NativeYoneda.NerveRigidity.stationary
