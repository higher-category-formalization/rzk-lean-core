import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Tactic.FinCases
import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism

/-! Explicit alternating integral 2-cocycles; reused from QHI–QHL in FrozenYoneda at da2c23c9. Isolated here from the historical C1 import chain. -/
namespace NativeYoneda.Sphere
open CategoryTheory Opposite
open scoped Simplicial
namespace QHI
/-- Alternating integral 2-cocycles on a finite simplex (all orderings are
stored, with alternating compatibility). There is no quotient by coboundaries
at individual degrees. -/
@[ext] structure Cocy (α : Type) where
  val : α → α → α → ℤ
  swap01 : ∀ i j k, val i j k = -val j i k
  swap12 : ∀ i j k, val i j k = -val i k j
  cocycle : ∀ i j k l, val j k l - val i k l + val i j l - val i j k = 0
def zero (α : Type) : Cocy α := ⟨fun _ _ _ => 0,by simp,by simp,by simp⟩
def reindex {α β : Type} (f : α → β) (x : Cocy β) : Cocy α :=
  ⟨fun i j k => x.val (f i) (f j) (f k),fun i j k => x.swap01 (f i) (f j) (f k),
    fun i j k => x.swap12 (f i) (f j) (f k),fun i j k l => x.cocycle (f i) (f j) (f k) (f l)⟩
def code : SSet.{0} where
  obj n := Cocy (Fin (n.unop.len+1))
  map f := ↾fun s => reindex f.unop.toOrderHom s
  map_id _ := by apply ConcreteCategory.hom_ext; intro s; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro s; rfl
def cob {α : Type} (b : α → α → ℤ) (skew : ∀ i j, b i j = -b j i) : Cocy α where
  val i j k := b j k - b i k + b i j
  swap01 i j k := by have := skew i j; omega
  swap12 i j k := by have := skew j k; omega
  cocycle i j k l := by omega
def edge (i j : Fin 3) : ℤ :=
  if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0
def generator : code _⦋2⦌ :=
  cob edge (by intro i j; fin_cases i <;> fin_cases j <;> decide)
theorem unit_value : generator.val 0 1 2 = 1 := rfl
theorem repeat01 {α : Type} (s : Cocy α) (i k) : s.val i i k = 0 := by
  have := s.swap01 i i k; omega
theorem repeat12 {α : Type} (s : Cocy α) (i k) : s.val i k k = 0 := by
  have := s.swap12 i k k; omega
theorem repeat02 {α : Type} (s : Cocy α) (i k) : s.val i k i = 0 := by
  have := s.swap01 i k i; have := repeat12 s k i; omega
theorem one_zero (x : code _⦋1⦌) : x = zero _ := by
  apply Cocy.ext; funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | apply repeat01 | apply repeat12 | apply repeat02
theorem faces (i : Fin 3) : code.δ i generator = zero _ := one_zero _
/-- The cocycle equation is the signed sum on the *actual* four simplicial
faces. This obstructs a tetrahedron with just one generator as face. -/
theorem tetra (x : code _⦋3⦌) :
    (code.δ (0 : Fin 4) x).val 0 1 2 - (code.δ (1 : Fin 4) x).val 0 1 2 +
    (code.δ (2 : Fin 4) x).val 0 1 2 - (code.δ (3 : Fin 4) x).val 0 1 2 = 0 :=
  x.cocycle 0 1 2 3
theorem no_tetra (s : code _⦋3⦌)
    (h0 : code.δ (0 : Fin 4) s = generator) (h1 : code.δ (1 : Fin 4) s = zero _)
    (h2 : code.δ (2 : Fin 4) s = zero _) (h3 : code.δ (3 : Fin 4) s = zero _) : False := by
  have h := tetra s
  rw [h0,h1,h2,h3,unit_value] at h
  change (1 : ℤ) = 0 at h
  omega
end QHI

open CategoryTheory Opposite
open scoped Simplicial
namespace QHJ
variable {n : ℕ}
abbrev I (n : ℕ) := Fin (n+1)
private def lower (s : Finset (I n)) (i : I n) := s.filter (· ≤ i)
def floorVal (s : Finset (I n)) (hs : s.Nonempty) (i : I n) : I n :=
  if h : (lower s i).Nonempty then (lower s i).max' h else s.min' hs
theorem floor_mem (s : Finset (I n)) (hs : s.Nonempty) (i : I n) : floorVal s hs i ∈ s := by
  unfold floorVal; split
  next h => exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  next => exact Finset.min'_mem _ _
theorem floor_fix (s : Finset (I n)) (hs : s.Nonempty) {i : I n} (hi : i ∈ s) : floorVal s hs i = i := by
  have hmem : i ∈ lower s i := Finset.mem_filter.mpr ⟨hi,le_rfl⟩
  rw [floorVal,dite_eq_left ⟨i,hmem⟩]
  exact le_antisymm (Finset.mem_filter.mp (Finset.max'_mem (lower s i) ⟨i,hmem⟩)).2 (Finset.le_max' _ _ hmem)
theorem floor_mono (s : Finset (I n)) (hs : s.Nonempty) : Monotone (floorVal s hs) := by
  intro i j hij
  by_cases h : (lower s i).Nonempty
  · obtain ⟨a,ha⟩ := h
    have hinc : lower s i ⊆ lower s j := fun z hz =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans hij⟩
    rw [floorVal,dite_eq_left ⟨a,ha⟩,floorVal,dite_eq_left ⟨a,hinc ha⟩]
    exact Finset.le_max' _ _ (hinc (Finset.max'_mem _ _))
  · rw [floorVal,dite_eq_right h]
    exact Finset.min'_le _ _ (floor_mem _ _ _)
def retract (s : Finset (I n)) (hs : s.Nonempty) : I n →o I n := ⟨floorVal s hs,floor_mono s hs⟩
def admits (k : I n) (s : Finset (I n)) := ∃ j : I n, j ≠ k ∧ j ∉ s
def test (k : I n) (s : Finset (I n)) (hs : s.Nonempty) (h : admits k s) : (Λ[n,k] : SSet.{0}) _⦋n⦌ :=
  ⟨SSet.stdSimplex.objMk (retract s hs),by
    apply (SSet.mem_horn_iff_notMem_range _ k).2
    obtain ⟨j,hj1,hj2⟩ := h
    refine ⟨j,hj1,?_⟩
    rintro ⟨i,rfl⟩
    exact hj2 (floor_mem s hs i)⟩
theorem recover {k : I n} (g : (Λ[n,k] : SSet.{0}) ⟶ QHI.code)
    (s : Finset (I n)) (hs : s.Nonempty) (h : admits k s)
    {d : ℕ} (x : (Λ[n,k] : SSet.{0}) _⦋d⦌) (hx : ∀ i : I d, x.val i ∈ s) :
    g.app _ x = QHI.reindex (SSet.stdSimplex.asOrderHom x.val) (g.app _ (test k s hs h)) := by
  let θ := (SSet.stdSimplex.objEquiv x.val).op
  have hmap : (Λ[n,k] : SSet.{0}).map θ (test k s hs h) = x := by
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact floor_fix s hs (hx i)
  have e := NatTrans.naturality_apply g θ (test k s hs h)
  rw [hmap] at e
  exact e
end QHJ

open CategoryTheory Opposite
open scoped Simplicial
namespace QHK
set_option backward.isDefEq.respectTransparency false
open QHJ
noncomputable section
variable {n : ℕ} {k : I n} (g : (Λ[n,k] : SSet.{0}) ⟶ QHI.code)
def sample (s : Finset (I n)) (hs : s.Nonempty) : QHI.Cocy (I n) := by
  classical
  exact if h : admits k s then g.app _ (test k s hs h) else QHI.zero _
def vertices (k x y : I n) : Finset (I n) := {k,x,y}
theorem k_mem (k x y : I n) : k ∈ vertices k x y := by simp [vertices]
theorem x_mem (k x y : I n) : x ∈ vertices k x y := by simp [vertices]
theorem y_mem (k x y : I n) : y ∈ vertices k x y := by simp [vertices]
def potential (x y : I n) : ℤ :=
  (sample g (vertices k x y) ⟨k,k_mem _ _ _⟩).val k x y
theorem skew (x y : I n) : potential g x y = -potential g y x := by
  have hh : vertices k x y = vertices k y x := by ext a; simp [vertices,or_comm]
  unfold potential
  simp only [hh]
  apply QHI.Cocy.swap12
theorem within (T : Finset (I n)) (hk : k ∈ T) (hT : admits k T)
    (x y : I n) (hx : x ∈ T) (hy : y ∈ T) :
    potential g x y = (g.app _ (test k T ⟨k,hk⟩ hT)).val k x y := by
  let s := vertices k x y
  have sub : s ⊆ T := by
    intro a ha; simp only [s,vertices,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hs : s.Nonempty := ⟨k,k_mem _ _ _⟩
  have adm : admits k s := by
    obtain ⟨j,hjk,hj⟩ := hT; exact ⟨j,hjk,fun hj' => hj (sub hj')⟩
  have e := recover g T ⟨k,hk⟩ hT (test k s hs adm) (fun i => sub (floor_mem s hs i))
  change (sample g s hs).val k x y = _
  unfold sample
  split
  swap
  · exact (‹¬ admits k s› adm).elim
  have eqv := congrArg (fun z : QHI.Cocy (I n) => z.val k x y) e
  change _ = (g.app _ (test k T ⟨k,hk⟩ hT)).val (floorVal s hs k) (floorVal s hs x) (floorVal s hs y) at eqv
  rw [floor_fix s hs (k_mem k x y),floor_fix s hs (x_mem k x y),floor_fix s hs (y_mem k x y)] at eqv
  exact eqv
def filler : QHI.code _⦋n⦌ := QHI.cob (potential g) (skew g)
theorem restrict {d : ℕ} (t : (Λ[n,k] : SSet.{0}) _⦋d⦌) :
    QHI.reindex (SSet.stdSimplex.asOrderHom t.val) (filler g) = g.app _ t := by
  obtain ⟨j,hjk,hj⟩ := (SSet.mem_horn_iff_notMem_range t.val k).1 t.property
  let T : Finset (I n) := Finset.univ.erase j
  have hk : k ∈ T := Finset.mem_erase.mpr ⟨hjk.symm,Finset.mem_univ _⟩
  have hT : admits k T := ⟨j,hjk,Finset.notMem_erase _ _⟩
  have ht (i : I d) : t.val i ∈ T := Finset.mem_erase.mpr ⟨fun e => hj ⟨i,e⟩,Finset.mem_univ _⟩
  rw [recover g T ⟨k,hk⟩ hT t ht]
  apply QHI.Cocy.ext; funext a b c
  change potential g (t.val b) (t.val c) - potential g (t.val a) (t.val c) +
    potential g (t.val a) (t.val b) = _
  rw [within g T hk hT _ _ (ht b) (ht c),within g T hk hT _ _ (ht a) (ht c),
    within g T hk hT _ _ (ht a) (ht b)]
  have e := (g.app _ (test k T ⟨k,hk⟩ hT)).cocycle k (t.val a) (t.val b) (t.val c)
  change _ = (g.app _ (test k T ⟨k,hk⟩ hT)).val (t.val a) (t.val b) (t.val c)
  omega
theorem extension_eq : (Λ[n,k]).ι ≫ SSet.yonedaEquiv.symm (filler g) = g := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
  exact restrict g t
open SSet.modelCategoryQuillen HomotopicalAlgebra CategoryTheory.Limits in
theorem kan : QHI.code.KanComplex := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J,MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨k⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  exact ⟨⟨{
    l := SSet.yonedaEquiv.symm (filler t)
    fac_left := extension_eq t
    fac_right := by subsingleton }⟩⟩
end
end QHK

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
end
end QHL
end NativeYoneda.Sphere
