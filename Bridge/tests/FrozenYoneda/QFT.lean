import QFN
open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFT
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev X (m : Nat) := verticallyDiscrete.obj (Δ[m] : SSet.{0})
abbrev root (m : Nat) : Vertex (X m) := SSet.stdSimplex.obj₀Equiv.symm 0
def cone {m n : Nat} (s : (Δ[m] : SSet.{0}) _⦋n⦌) : (Δ[m] : SSet.{0}) _⦋n+1⦌ :=
  SSet.stdSimplex.objMk ⟨Fin.cons 0 (SSet.stdSimplex.asOrderHom s),by
    intro i j
    refine Fin.cases (fun _ => Fin.zero_le _) (fun k => ?_) i
    refine Fin.cases (fun h => False.elim ((not_lt_of_ge h) (Fin.succ_pos k))) (fun l => ?_) j
    intro h
    exact (SSet.stdSimplex.asOrderHom s).monotone ((Fin.succ_le_succ_iff).mp h)⟩
theorem cone_succ {m n : Nat} (s : (Δ[m] : SSet.{0}) _⦋n⦌) (k : Fin (n+1)) :
    SSet.stdSimplex.asOrderHom (cone s) k.succ = SSet.stdSimplex.asOrderHom s k :=
  by change Fin.cons (α := fun _ => Fin (m+1)) 0 (fun i => SSet.stdSimplex.asOrderHom s i) k.succ = _; simp
theorem raw_face {m n : Nat} (s : (Δ[m] : SSet.{0}) _⦋n+1⦌) (k : Fin (n+1)) :
    SSet.stdSimplex.asOrderHom ((Δ[m] : SSet.{0}).δ (0 : Fin (n+2)) s) k = SSet.stdSimplex.asOrderHom s k.succ := by
  change SSet.stdSimplex.asOrderHom s ((0 : Fin (n+2)).succAbove k) = _
  simp
theorem strip_cone {m n : Nat} (s : (Δ[m] : SSet.{0}) _⦋n⦌) :
    (Δ[m] : SSet.{0}).δ (0 : Fin (n+2)) (cone s) = s := by
  apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
  exact raw_face (cone s) k |>.trans (cone_succ s k)
theorem cone_strip {m n : Nat} (s : (Δ[m] : SSet.{0}) _⦋n+1⦌)
    (h : SSet.stdSimplex.asOrderHom s 0 = 0) : cone ((Δ[m] : SSet.{0}).δ (0 : Fin (n+2)) s) = s := by
  apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
  refine Fin.cases h.symm (fun j => ?_) k
  exact (cone_succ _ j).trans (raw_face s j)
theorem projection_iso (m : Nat) : IsIso (QFH.π (X m) (root m)) := by
  apply (NatTrans.isIso_iff_isIso_app _).2; intro b
  apply (NatTrans.isIso_iff_isIso_app _).2; intro d
  apply (isIso_iff_bijective _).2
  let n := b.unop.len
  let c := covariantRepresentableObjEquiv (X m) (root m) n d
  have at0 (s : ((QFH.rep (X m) (root m)).obj b).obj d) : SSet.stdSimplex.asOrderHom (c s).val 0 = 0 :=
    congrArg (fun x => SSet.stdSimplex.asOrderHom x 0) (c s).property
  have face (s : ((QFH.rep (X m) (root m)).obj b).obj d) : ((QFH.π (X m) (root m)).app b).app d s =
      (Δ[m] : SSet.{0}).δ (0 : Fin (n+2)) (c s).val := covariantRepresentableProjection_objEquiv (X m) (root m) n d s
  constructor
  · intro s t e
    apply c.injective; apply Subtype.ext
    rw [← cone_strip (c s).val (at0 s),← face, e,face,cone_strip _ (at0 t)]
  · intro t
    let x : {s : (QFH.row (X m) (n+1)).obj d // ((X m).map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op).app d s = vertexInColumn (X m) (root m) d} := ⟨cone t,by
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      rfl⟩
    refine ⟨c.symm x,?_⟩
    rw [face,Equiv.apply_symm_apply]
    exact strip_cone t
#print axioms cone_strip
#print axioms strip_cone
#print axioms projection_iso
end
end QFT
