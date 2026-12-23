import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Tactic.FinCases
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
#print axioms faces
#print axioms no_tetra
end QHI
