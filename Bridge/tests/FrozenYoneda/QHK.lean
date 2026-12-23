import QHJ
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
#print axioms kan
end
end QHK
