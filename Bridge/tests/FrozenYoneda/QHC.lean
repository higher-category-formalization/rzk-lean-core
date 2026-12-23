import QGZ
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHC
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : BisimplicialSet.{u}}
/-- Strict fibers of a functor evaluated in the slice; all structure maps are actual pullback maps. -/
def fibersAt (G : BisimplicialSet.{u} ⥤ SSet.{u}) {K : SSet.{u}} (b : K ⟶ G.obj X) :
    Over X ⥤ SSet.{u} where
  obj p := pullback (G.map p.hom) b
  map {p q} f := pullback.lift (pullback.fst _ _ ≫ G.map f.left) (pullback.snd _ _) (by
    rw [Category.assoc,← G.map_comp,Over.w f,pullback.condition])
  map_id p := by apply pullback.hom_ext <;> simp
  map_comp f g := by apply pullback.hom_ext <;> simp
abbrev row : BisimplicialSet.{u} ⥤ SSet.{u} := (evaluation _ _).obj (op ⦋0⦌)
abbrev families (a : Vertex X) : Over X ⥤ SSet.{u} :=
  fibersAt (ihom (QFH.rep X a) ⋙ row) (verticalDiagramPoint (QFH.π X a))
abbrev values (a : Vertex X) : Over X ⥤ SSet.{u} :=
  fibersAt row (SSet.const (X := (Δ[0] : SSet.{u})) a)
private theorem fstCast {E B : SSet.{u}} (p : E ⟶ B) {v w : (Δ[0] : SSet.{u}) ⟶ B} (h : v = w) :
    eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ B => pullback p z) h) ≫ pullback.fst p w =
      pullback.fst p v := by cases h; simp
@[reassoc] theorem evaluation_fst {E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    covariantYonedaEvaluation p a ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (evaluationAtPoint (covariantRepresentableIdentityMap X a) E).app (op ⦋0⦌) := by
  rw [covariantYonedaEvaluation,Category.assoc,fstCast _ (covariantRepresentableIdentityMap_projection X a),verticalSlicePointEvaluation,pullback.lift_fst]
@[reassoc] theorem fibersAt_map_fst (G : BisimplicialSet.{u} ⥤ SSet.{u}) {K : SSet.{u}} (b : K ⟶ G.obj X)
    {P Q : Over X} (f : P ⟶ Q) :
    (fibersAt G b).map f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ G.map f.left :=
  pullback.lift_fst _ _ _
/-- The literal original lambda is natural in every coefficient over the fixed base,
without fibrancy or any assumption of a functorial inverse. -/
def frozenEvaluation (a : Vertex X) (l m : Nat) : families a ⟶ values a where
  app p := QGZ.denote p.hom a (QGZ.original l m)
  naturality {P Q} f := by
    rw [QGZ.original_map,QGZ.original_map]
    apply pullback.hom_ext
    · let A := QFH.rep X a
      let i := covariantRepresentableIdentityMap X a
      let p := P.hom
      let q := Q.hom
      let F (R : Over X) := pullback.fst (((ihom A).map R.hom).app (op ⦋0⦌))
        (verticalDiagramPoint (QFH.π X a))
      let V (R : Over X) := pullback.fst (R.hom.app (op ⦋0⦌)) (SSet.const (X := (Δ[0] : SSet.{u})) a)
      have fs : (families a).map f ≫ F Q = F P ≫ ((ihom A).map f.left).app (op ⦋0⦌) := pullback.lift_fst _ _ _
      have vs : (values a).map f ≫ V Q = V P ≫ f.left.app (op ⦋0⦌) := pullback.lift_fst _ _ _
      have eP : covariantYonedaEvaluation p a ≫ V P = F P ≫ (evaluationAtPoint i P.left).app (op ⦋0⦌) := evaluation_fst p a
      have eQ : covariantYonedaEvaluation q a ≫ V Q = F Q ≫ (evaluationAtPoint i Q.left).app (op ⦋0⦌) := evaluation_fst q a
      change ((families a).map f ≫ covariantYonedaEvaluation q a) ≫ V Q =
        (covariantYonedaEvaluation p a ≫ (values a).map f) ≫ V Q
      simp only [Category.assoc, eQ, reassoc_of% fs, vs, reassoc_of% eP]
      exact congrArg (F P ≫ ·) (NatTrans.congr_app (evaluationAtPoint_natural i f.left) (op ⦋0⦌))
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
#print axioms frozenEvaluation
end
end QHC
