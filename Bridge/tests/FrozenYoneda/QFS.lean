import QFSglue
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace QFS
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
theorem unc_pre {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (φ : QFL.Fam p a L) :
    QFL.unc (p := p) (a := a) (r ≫ φ) = QFM.repTest X a r ≫ QFL.unc φ := by
  let A := QFH.rep X a
  let Z := (ihom A).obj E
  let f := φ ≫ pullback.fst _ _
  let g := (verticalParameterHomEquiv L Z).symm f
  have nat : (verticalParameterHomEquiv K Z).symm (r ≫ f) = QFM.vreindex r ≫ g := by
    apply (verticalParameterHomEquiv K Z).injective
    rw [Equiv.apply_symm_apply]
    change r ≫ f = r ≫ g.app (op ⦋0⦌)
    rw [show g.app (op ⦋0⦌) = f from (verticalParameterHomEquiv L Z).apply_symm_apply f]
  change uncurry ((verticalParameterHomEquiv K Z).symm ((r ≫ φ) ≫ pullback.fst _ _)) = _ ≫ uncurry g
  rw [Category.assoc]
  change uncurry ((verticalParameterHomEquiv K Z).symm (r ≫ f)) = _
  rw [nat,uncurry_natural_left]
  congr 1
theorem vext {K : SSet.{u}} {E : BisimplicialSet.{u}} {f g : verticalParameter K ⟶ E}
    (e : f.app (op ⦋0⦌) = g.app (op ⦋0⦌)) : f = g :=
  (verticalParameterHomEquiv K E).injective e
theorem gluing_eq {C : Type*} [Category C] {K L S T Z : C}
    {r : K ⟶ L} {φ : K ⟶ S} {e : S ⟶ T} {y : L ⟶ T} (sq : CommSq φ r e y)
    (proj : T ⟶ Z) {a : K ⟶ Z} {b : L ⟶ Z}
    (ha : a = (φ ≫ e) ≫ proj) (hb : b = y ≫ proj) : a = r ≫ b := by
  rw [ha,sq.w,Category.assoc,hb]
theorem agree {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (φ : QFL.Fam p a K) (y : L ⟶ QFN.Fiber p a) (sq : CommSq φ r (QFQ.ev p a) y) :
    QFK.inc X a K ≫ QFL.unc φ = QFM.vreindex r ≫ QFQ.liftPoint p a y := by
  apply vext
  simp only [NatTrans.comp_app]
  exact gluing_eq sq (pullback.fst _ _) (QFM.identityLift p a φ) (QFQ.liftPoint_zero p a y)
theorem over {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) (φ : QFL.Fam p a K) :
    QFL.unc φ ≫ p = QFM.repTest X a r ≫ QFM.xf X a L := by
  have e := (verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K φ).property
  change QFL.unc φ ≫ p = QFM.xf X a K at e
  exact e.trans (by simp [QFM.repTest,QFM.xf])
set_option maxHeartbeats 750000 in
theorem raw_lift {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (h : HasLiftingProperty (QFR.unionMap a r) p)
    (φ : QFL.Fam p a K) (y : L ⟶ QFN.Fiber p a) (sq : CommSq φ r (QFQ.ev p a) y) :
    ∃ l : QFK.P X a L ⟶ E, l ≫ p = QFM.xf X a L ∧ QFM.repTest X a r ≫ l = QFL.unc φ ∧
      QFK.inc X a L ≫ l = QFQ.liftPoint p a y := by
  exact QFSglue.joint (QFK.inc X a K) (QFM.vreindex r) (QFM.repTest X a r) (QFK.inc X a L)
    (QFM.commute_id X a r) p (QFM.xf X a L) (QFL.unc φ) (QFQ.liftPoint p a y)
    (agree p a r φ y sq) (over p a r φ) (QFQ.overPoint p a y).w h
theorem repack {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (φ : QFL.Fam p a K) (y : L ⟶ QFN.Fiber p a)
    (l : QFK.P X a L ⟶ E) (lp : l ≫ p = QFM.xf X a L)
    (left : QFM.repTest X a r ≫ l = QFL.unc φ) (right : QFK.inc X a L ≫ l = QFQ.liftPoint p a y) :
    ∃ fam : QFL.Fam p a L, r ≫ fam = φ ∧ fam ≫ QFQ.ev p a = y := by
  let G : {q : QFK.P X a L ⟶ E // q ≫ p = QFM.xf X a L} := ⟨l,lp⟩
  let fam := (verticalSliceMappingSpaceHomEquiv p (QFH.π X a) L).symm G
  have ul : QFL.unc fam = l := congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv p (QFH.π X a) L).apply_symm_apply G)
  refine ⟨fam,?_,?_⟩
  · apply (verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K).injective
    apply Subtype.ext
    change QFL.unc (p := p) (a := a) (r ≫ fam) = QFL.unc φ
    rw [unc_pre,ul,left]
  · apply pullback.hom_ext
    · rw [← QFM.identityLift,ul]
      exact (NatTrans.congr_app right (op ⦋0⦌)).trans (QFQ.liftPoint_zero p a y)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
theorem actual_lifting {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (h : HasLiftingProperty (QFR.unionMap a r) p) : HasLiftingProperty r (QFQ.ev p a) := by
  constructor
  intro φ y sq
  obtain ⟨l,lp,left,right⟩ := raw_lift p a r h φ y sq
  obtain ⟨fam,le,ri⟩ := repack p a r φ y l lp left right
  exact ⟨⟨fam,le,ri⟩⟩
theorem trivial_eval {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyTrivialFibration p) (a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (QFQ.ev p a) := by
  intro K L r hr
  have : Mono r := hr
  exact actual_lifting p a r (QFR.lifting a r p hp)
#print axioms unc_pre
#print axioms actual_lifting
#print axioms trivial_eval
end
end QFS
