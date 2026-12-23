import QHS
import QGZ
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHT
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (l m : ℕ)
abbrev F := QFN.Fiber p a
abbrev R := QFH.row (QFH.rep X a) 0
abbrev B := F p a ⊗ R a
abbrev z : B p a ⟶ QFH.row X 0 := snd _ _ ≫ (QFH.π X a).app (op ⦋0⦌)
abbrev obj : QFH.Sections X a (B p a) (z p a) := ⟨snd _ _,rfl⟩
abbrev arg := (QFH.domainEquiv l a (z p a)).symm (obj p a)
abbrev φ (s₀ : F p a ⟶ QGZ.A p a) : QFL.Fam p a (B p a) := fst _ _ ≫ s₀
abbrev e := QGZ.denote p a (QGZ.original l m)
theorem e_eq : e p a l m = covariantYonedaEvaluation p a := QGZ.original_map p a l m
/-- A *single* coherent path on the parameter object of **all pairs** (value u,
varying representable arrow f). It compares the endpoint of normalized covariant
transport along f with the actual moving-arrow component of a coherent inverse
family to the frozen lambda. The parameter includes all vertical simplices;
this does not rectify the chosen transport into a horizontally strict family. -/
theorem universal (hp : IsReedyLeftFibration p) (c : QHR.Choice p) :
    ∃ (s₀ : F p a ⟶ QGZ.A p a) (b : B p a ⟶ QHR.D p)
      (J : B p a ⊗ SSet.coherentIso.{u} ⟶ QFH.row E 0),
      s₀ ≫ e p a l m = 𝟙 _ ∧
      b ≫ pullback.fst _ _ = snd _ _ ≫ QFH.forgetJoin X a 0 ∧
      b ≫ pullback.snd _ _ = fst _ _ ≫ pullback.fst _ _ ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ J = b ≫ QHR.transport p c ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ J =
        (QFH.applyAt p a (z p a) (φ p a s₀) (obj p a)).val ∧
      J ≫ p.app (op ⦋0⦌) = fst _ _ ≫ z p a := by
  obtain ⟨s₀,_,hs,_,_,_⟩ := QGW.inverse p hp a l m
  rw [QFG.map_eq] at hs
  let P := φ p a s₀
  let t := arg p a l
  let b := QHS.input p a (z p a) P l t
  obtain ⟨J,h₀,h₁,hz⟩ := QHS.dependent_transport p a (z p a) P l m t hp c
  refine ⟨s₀,b,J,by rw [e_eq,hs],?_,?_,h₀,?_,hz⟩
  · rw [show b ≫ pullback.fst _ _ = _ from QHS.input_edge p a (z p a) P l t]
    dsimp only [QHS.edge,QHS.s,t,arg]
    rw [Equiv.apply_symm_apply]; rfl
  · rw [show b ≫ pullback.snd _ _ = _ from QHS.input_source p a (z p a) P l m t,QFG.output_eq]
    change ((fst _ _ ≫ s₀) ≫ covariantYonedaEvaluation p a) ≫ _ = _
    simp only [Category.assoc, reassoc_of% hs]
  · rw [h₁]; dsimp only [QHS.out,QFH.interpretedArrow,t,arg]
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
#print axioms universal
end
end QHT
