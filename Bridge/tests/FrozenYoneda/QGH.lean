import QGG
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGH
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
abbrev I := verticallyDiscrete.obj (Δ[1] : SSet.{u})
abbrev R (X : BisimplicialSet.{u}) (a : Vertex X) := QFH.rep X a

def evaluate (J : Type u) (E : SSet.{u}) (F : J → (E ⟶ E)) :
    (Functor.const SimplexCategoryᵒᵖ).obj J ⊗ E ⟶ E where
  app d := ↾fun p => (F p.1).app d p.2
  naturality _ _ r := ConcreteCategory.hom_ext _ _ (fun p => (F p.1).naturality_apply r p.2)
def rowH (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    (I ⊗ R X a).obj (op ⦋n⦌) ⟶ (R X a).obj (op ⦋n⦌) :=
  evaluate ((Δ[1] : SSet.{u}) _⦋n⦌) ((R X a).obj (op ⦋n⦌))
    (fun t => QGG.slide X a n (SSet.stdSimplex.objEquiv t))

/-- Actual horizontal cylinder on the full bisimplicial representable. -/
def H (X : BisimplicialSet.{u}) (a : Vertex X) : I ⊗ R X a ⟶ R X a where
  app b := rowH X a b.unop.len
  naturality b c f := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨t,s⟩
    let θ := f.unop
    have q := congrArg (fun g : (R X a).obj b ⟶ (R X a).obj c => g.app d s)
      (QGG.slide_nat X a θ (SSet.stdSimplex.objEquiv t))
    exact q.symm

abbrev endpoint (i : Fin 2) : vertexObject.{u} ⟶ I :=
  verticallyDiscrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
def atEnd (Y : BisimplicialSet.{u}) (i : Fin 2) : Y ⟶ I ⊗ Y :=
  CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from Y ≫ endpoint i) (𝟙 _)
theorem selected (Y : BisimplicialSet.{u}) (n : Nat) (d : SimplexCategoryᵒᵖ) (s : (Y.obj (op ⦋n⦌)).obj d) (i : Fin 2) :
    SSet.stdSimplex.objEquiv ((((atEnd Y i).app (op ⦋n⦌)).app d s).1) = SimplexCategory.const ⦋n⦌ ⦋1⦌ i := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl
theorem H_endpoint (X : BisimplicialSet.{u}) (a : Vertex X) (i : Fin 2) (n : Nat) :
    (atEnd (R X a) i ≫ H X a).app (op ⦋n⦌) = QGG.slide X a n (SimplexCategory.const ⦋n⦌ ⦋1⦌ i) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
  change (QGG.slide _ _ _ (SSet.stdSimplex.objEquiv ((((atEnd _ i).app _).app d s).1))).app d s = _
  rw [selected]
theorem H_one (X : BisimplicialSet.{u}) (a : Vertex X) : atEnd (R X a) 1 ≫ H X a = 𝟙 _ := by
  apply NatTrans.ext; funext b; exact (H_endpoint X a 1 b.unop.len).trans (QGG.slide_one X a b.unop.len)
theorem H_zero_chart (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    (atEnd (R X a) 0 ≫ H X a).app (op ⦋n⦌) ≫ QFH.forgetJoin X a n =
       SSet.const a ≫ X.map (SimplexCategory.isTerminalZero.from ⦋n+1⦌).op := by
  rw [H_endpoint,QGG.slide_initial_chart]

/-- Duplicating the fixed source gives, under the actual projection, the
original unforgotten simplex. Thus this horizontal deformation moves its base. -/
theorem extra_projects (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    QGE.extra X a n ≫ (QFH.π X a).app (op ⦋n+1⦌) = QFH.forgetJoin X a n := by
  rw [← QFN.forget_proj,← Category.assoc,QGE.extra_forget,Category.assoc]
  change _ ≫ (X.σ (0 : Fin (n+2)) ≫ X.δ (0 : Fin (n+3))) = _
  rw [SimplicialObject.δ_comp_σ_self' X (show (0 : Fin (n+3)) = (0 : Fin (n+2)).castSucc from rfl),Category.comp_id]
#print axioms H
#print axioms H_one
#print axioms H_zero_chart
#print axioms extra_projects
end
end QGH
