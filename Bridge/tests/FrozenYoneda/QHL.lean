import QHI
import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
namespace QHL
noncomputable section
abbrev pt : QHI.code _⦋0⦌ := QHI.zero _
abbrev target := SSet.Subcomplex.ofSimplex pt
abbrev φ : (∂Δ[2] : SSet.{0}) ⟶ (target : SSet.{0}) :=
  SSet.const ⟨pt,SSet.Subcomplex.mem_ofSimplex_obj _⟩
abbrev R := SSet.RelativeMorphism (SSet.boundary 2) target φ
def gen : R where
  map := SSet.yonedaEquiv.symm QHI.generator
  comm := by
    apply SSet.boundary.hom_ext; intro i
    apply SSet.yonedaEquiv.injective
    exact (QHI.one_zero _).trans (QHI.one_zero _).symm
def trivial : R := SSet.RelativeMorphism.const
abbrev std2 : (Δ[2] : SSet.{0}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
def invariant (f : R) : ℤ := (f.map.app _ std2).val 0 1 2
abbrev P := (Δ[2] : SSet.{0}) ⊗ Δ[1]
def sx {m d : ℕ} (f : Fin (d+1) → Fin (m+1)) (h : Monotone f) : (Δ[m] : SSet.{0}) _⦋d⦌ :=
  SSet.stdSimplex.objMk ⟨f,h⟩
local macro "finite_mono" : tactic => `(tactic| (intro i j h; fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by revert h; decide)))
def A : P _⦋3⦌ := ⟨sx ![0,0,1,2] (by finite_mono),sx ![0,1,1,1] (by finite_mono)⟩
def B : P _⦋3⦌ := ⟨sx ![0,1,1,2] (by finite_mono),sx ![0,0,1,1] (by finite_mono)⟩
def C : P _⦋3⦌ := ⟨sx ![0,1,2,2] (by finite_mono),sx ![0,0,0,1] (by finite_mono)⟩
local macro "eqtri" : tactic => `(tactic|
  (apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
    apply SimplexCategory.Hom.ext <;> apply OrderHom.ext <;> funext i <;> fin_cases i <;> rfl))
theorem top_eq : P.δ (0 : Fin 4) A = SSet.ι₁.app _ std2 := by eqtri
theorem bot_eq : P.δ (3 : Fin 4) C = SSet.ι₀.app _ std2 := by eqtri
theorem midAB : P.δ (1 : Fin 4) A = P.δ (1 : Fin 4) B := by eqtri
theorem midBC : P.δ (2 : Fin 4) B = P.δ (2 : Fin 4) C := by eqtri
variable {f g : R} (H : SSet.RelativeMorphism.Homotopy f g)
def v (z : P _⦋2⦌) : ℤ := (H.h.app _ z).val 0 1 2
theorem side (z : P _⦋2⦌) (j : Fin 3) (h : ∀ t : Fin 3, z.1 t ≠ j) : v H z = 0 := by
  have hmem : z.1 ∈ (SSet.boundary 2).obj _ :=
    (SSet.mem_boundary_iff_notMem_range _).2 ⟨j,by rintro ⟨a,ha⟩; exact h a ha⟩
  let e : ((∂Δ[2] : SSet.{0}) ⊗ Δ[1]) _⦋2⦌ := ⟨⟨z.1,hmem⟩,z.2⟩
  exact congrArg (fun c : QHI.Cocy (Fin 3) => c.val 0 1 2) (ConcreteCategory.congr_hom (NatTrans.congr_app H.rel _) e)
theorem tet (z : P _⦋3⦌) :
    v H (P.δ 0 z) - v H (P.δ 1 z) + v H (P.δ 2 z) - v H (P.δ 3 z) = 0 := by
  have face (i : Fin 4) : v H (P.δ i z) = (QHI.code.δ i (H.h.app _ z)).val 0 1 2 :=
    congrArg (fun c : QHI.Cocy (Fin 3) => c.val 0 1 2) (NatTrans.naturality_apply H.h (SimplexCategory.δ i).op z)
  simp only [face]; exact QHI.tetra _
include H in
theorem homotopy_invariant : invariant f = invariant g := by
  have eA := tet H A; have eB := tet H B; have eC := tet H C
  have top : v H (SSet.ι₁.app _ std2) = invariant g :=
    congrArg (fun c : QHI.Cocy (Fin 3) => c.val 0 1 2) (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ _) std2)
  have bot : v H (SSet.ι₀.app _ std2) = invariant f :=
    congrArg (fun c : QHI.Cocy (Fin 3) => c.val 0 1 2) (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ _) std2)
  rw [top_eq,top,midAB,side H (P.δ 2 A) 1 (by intro i; fin_cases i <;> decide),side H (P.δ 3 A) 2 (by intro i; fin_cases i <;> decide)] at eA
  rw [side H (P.δ 0 B) 0 (by intro i; fin_cases i <;> decide),midBC,side H (P.δ 3 B) 2 (by intro i; fin_cases i <;> decide)] at eB
  rw [side H (P.δ 0 C) 0 (by intro i; fin_cases i <;> decide),side H (P.δ 1 C) 1 (by intro i; fin_cases i <;> decide),bot_eq,bot] at eC
  omega
def classValue : SSet.RelativeMorphism.HomotopyClass (SSet.boundary 2) target φ → ℤ :=
  Quot.lift invariant (fun _ _ ⟨H⟩ => homotopy_invariant H)
theorem distinct : gen.homotopyClass ≠ trivial.homotopyClass := by
  intro h
  have e := congrArg classValue h
  change (1 : ℤ) = 0 at e
  omega
#print axioms distinct
end
end QHL
