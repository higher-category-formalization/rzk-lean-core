import NativeYonedaC
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-! Native simplicial proof of the covariant Yoneda evaluation lifting property. -/
namespace NativeYoneda

section
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QIM
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Geometry
abbrev row (X : BisimplicialSet.{u}) (n : Nat) := X.obj (op ⦋n⦌)
noncomputable abbrev rep (X : BisimplicialSet.{u}) (a : Vertex X) := covariantRepresentable X a
noncomputable abbrev π (X : BisimplicialSet.{u}) (a : Vertex X) := covariantRepresentableProjection X a

theorem chart_nat (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat)
    {d e : SimplexCategoryᵒᵖ} (r : d ⟶ e) (s : (row (rep X a) n).obj d) :
    ((covariantRepresentableObjEquiv X a n e) ((row (rep X a) n).map r s)).val =
    (row X (n+1)).map r ((covariantRepresentableObjEquiv X a n d s).val) := by
  let f := (pointedColumns X a).map r
  let z : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[n] ⟶ (pointedColumns X a).obj d := s
  change SSet.yonedaEquiv ((prefixPointJoinStdIso n).inv ≫ z.right ≫ f.right) =
    f.right.app (op ⦋n+1⦌) (SSet.yonedaEquiv ((prefixPointJoinStdIso n).inv ≫ z.right))
  rw [← Category.assoc,SSet.yonedaEquiv_comp]

noncomputable def forgetJoin (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    row (rep X a) n ⟶ row X (n+1) where
  app d := ↾fun s => (covariantRepresentableObjEquiv X a n d s).val
  naturality _ _ r := ConcreteCategory.hom_ext _ _ (chart_nat X a n r)

abbrev start (X : BisimplicialSet.{u}) (n : Nat) :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op
theorem forget_start (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    forgetJoin X a n ≫ start X n = SSet.const a := by
  ext d s
  exact (covariantRepresentableObjEquiv X a n _ s).property
theorem forget_target (X : BisimplicialSet.{u}) (a : Vertex X) :
    forgetJoin X a 0 ≫ X.δ 0 = (π X a).app (op ⦋0⦌) := by
  ext d s
  exact (covariantRepresentableProjection_objEquiv X a 0 _ s).symm
theorem start_eq (X : BisimplicialSet.{u}) : start X 0 = X.δ (1 : Fin 2) := by
  change X.map _ = X.map _
  congr 2
  apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl

noncomputable def rebuild (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) (K : SSet.{u})
    (f : K ⟶ row X (n+1)) (h : f ≫ start X n = SSet.const a) : K ⟶ row (rep X a) n where
  app d := ↾fun k => (covariantRepresentableObjEquiv X a n d).symm
    ⟨f.app d k, congrArg (fun m : K ⟶ row X 0 => m.app d k) h⟩
  naturality d e r := by
    apply ConcreteCategory.hom_ext; intro k
    apply (covariantRepresentableObjEquiv X a n e).injective
    apply Subtype.ext
    change ((covariantRepresentableObjEquiv X a n e) ((covariantRepresentableObjEquiv X a n e).symm _)).val =
      ((covariantRepresentableObjEquiv X a n e) ((row (rep X a) n).map r
        ((covariantRepresentableObjEquiv X a n d).symm _))).val
    rw [Equiv.apply_symm_apply,chart_nat,Equiv.apply_symm_apply]
    exact f.naturality_apply r k

theorem rebuild_forget (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) (K : SSet.{u})
    (f : K ⟶ row X (n+1)) (h : f ≫ start X n = SSet.const a) :
    rebuild X a n K f h ≫ forgetJoin X a n = f := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro k
  let c := covariantRepresentableObjEquiv X a n d
  let e : {s : (row X (n+1)).obj d // (start X n).app d s = vertexInColumn X a d} := ⟨f.app d k,congrArg (fun m : K ⟶ row X 0 => m.app d k) h⟩
  exact congrArg Subtype.val (c.apply_symm_apply e)
theorem cancel_forget (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) {K : SSet.{u}}
    {f g : K ⟶ row (rep X a) n} (h : f ≫ forgetJoin X a n = g ≫ forgetJoin X a n) : f = g := by
  ext d k
  apply (covariantRepresentableObjEquiv X a n _).injective
  apply Subtype.ext
  exact congrArg (fun m : K ⟶ row X (n+1) => m.app d k) h

abbrev one {U : SSet.{u}} := SSet.stdSimplex.isTerminalObj₀.from U
theorem match_iff (V : SSet.{u}) (X : BisimplicialSet.{u}) (x y : Vertex X) (g : V ⟶ row X 1) :
    g ≫ matchingMap X 1 = one ≫ orderedBoundaryPoint X x y ↔
      g ≫ X.δ 1 = SSet.const x ∧ g ≫ X.δ 0 = SSet.const y := by
  constructor
  · intro e
    constructor
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      exact ((matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mp (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a)).1
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      exact ((matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mp (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a)).2
  · rintro ⟨hs,ht⟩
    ext d a
    apply (matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mpr
    exact ⟨ConcreteCategory.congr_hom (NatTrans.congr_app hs d) a,
      ConcreteCategory.congr_hom (NatTrans.congr_app ht d) a⟩

end Geometry
variable (X : BisimplicialSet.{u}) (b a : Vertex X)
abbrev F := pullback ((Geometry.π X b).app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
abbrev O := orderedMappingSpace X b a
abbrev J := Geometry.forgetJoin X b 0
abbrev fp := pullback.fst ((Geometry.π X b).app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
abbrev opj := pullback.fst (matchingMap X 1) (orderedBoundaryPoint X b a)
private theorem srcF : (fp X b a ≫ J X b) ≫ X.δ 1 = SSet.const b := by
  rw [Category.assoc,← Geometry.start_eq,Geometry.forget_start,SSet.comp_const]
private theorem tgtF : (fp X b a ≫ J X b) ≫ X.δ 0 = SSet.const a := by
  rw [Category.assoc,Geometry.forget_target,pullback.condition,SSet.comp_const]
def toOrdered : F X b a ⟶ O X b a :=
  pullback.lift (fp X b a ≫ J X b) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((Geometry.match_iff _ X b a _).2 ⟨srcF X b a,tgtF X b a⟩)
theorem to_projection : toOrdered X b a ≫ opj X b a = fp X b a ≫ J X b := pullback.lift_fst _ _ _
private theorem ordFaces : (opj X b a ≫ X.δ 1 = SSet.const b ∧ opj X b a ≫ X.δ 0 = SSet.const a) := by
  apply (Geometry.match_iff _ X b a _).1
  rw [pullback.condition]
  congr 1
  apply SSet.stdSimplex.isTerminalObj₀.hom_ext
def under : O X b a ⟶ Geometry.row (Geometry.rep X b) 0 :=
  Geometry.rebuild X b 0 _ (opj X b a) (by rw [Geometry.start_eq]; exact (ordFaces X b a).1)
theorem under_forget : under X b a ≫ J X b = opj X b a := Geometry.rebuild_forget _ _ _ _ _ _
def fromOrdered : O X b a ⟶ F X b a :=
  pullback.lift (under X b a) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [← Geometry.forget_target,← Category.assoc,under_forget,(ordFaces X b a).2,SSet.comp_const])
theorem from_projection : fromOrdered X b a ≫ fp X b a = under X b a := pullback.lift_fst _ _ _
def fiberIso : F X b a ≅ O X b a where
  hom := toOrdered X b a
  inv := fromOrdered X b a
  hom_inv_id := by
    apply pullback.hom_ext
    · apply Geometry.cancel_forget X b 0
      simp only [Category.assoc,Category.id_comp]
      rw [← Category.assoc (fromOrdered X b a) (fp X b a) _,from_projection,under_forget,to_projection]
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,to_projection,← Category.assoc,from_projection,under_forget,Category.id_comp]
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
def evaluation := covariantYonedaEvaluation (Geometry.π X b) a ≫ (fiberIso X b a).hom
end
end QIM
end

section
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QIN
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (X : BisimplicialSet.{u}) (b a : Vertex X)
theorem actual_edge :
    QIM.evaluation X b a ≫ QIM.opj X b a =
      covariantYonedaEvaluation (QFH.π X b) a ≫ QIM.fp X b a ≫ QIM.J X b := by
  change (_ ≫ QIM.toOrdered X b a) ≫ _ = _
  rw [Category.assoc,QIM.to_projection]
theorem identity :
    (covariantRepresentableIdentitySection X a ≫ QIM.evaluation X a a) ≫ QIM.opj X a a =
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) ≫ X.σ 0 := by
  rw [Category.assoc,actual_edge,← Category.assoc (covariantYonedaEvaluation _ _) _ _,
    ← Category.assoc,covariantYonedaEvaluation_identity]
  have idpoint : verticalPoint (covariantRepresentableIdentityMap X a) =
      (SSet.const (covariantRepresentableIdentity X a) : (Δ[0] : SSet.{u}) ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    rw [verticalPoint,SSet.yonedaEquiv_comp,SSet.yonedaEquiv_const,← vertexMapEquiv_eq_app,
       covariantRepresentableIdentityMap,Equiv.apply_symm_apply]
  rw [idpoint,SSet.const_comp,SSet.const_comp]
  congr 1
  change ((covariantRepresentableObjEquiv X a 0 _) (covariantRepresentableIdentity X a)).val = _
  rw [← QFE.columnId_zero,QFE.columnId_read,vertexInColumn_zero]
namespace Walking
abbrev W := QFT.X 1
abbrev v (i : Fin 2) : Vertex W := SSet.stdSimplex.obj₀Equiv.symm i
abbrev Fams (i j : Fin 2) := verticalSliceMappingSpace (QFH.π W (v j)) (QFH.π W (v i))

def good : (Δ[0] : SSet.{0}) ⟶ Fams 1 0 := by
  let proj := QFH.π W (v 0)
  let : IsIso proj := QFT.projection_iso 1
  refine (verticalSliceMappingSpaceHomEquiv proj (QFH.π W (v 1)) (Δ[0] : SSet.{0})).symm ?_
  exact ⟨CartesianMonoidalCategory.fst _ _ ≫ QFH.π W (v 1) ≫ inv proj, by
    rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩

theorem reject (u : (Δ[0] : SSet.{0}) ⟶ Fams 0 1) : False := by
  let h := u ≫ QIM.evaluation W (v 1) (v 0)
  let t := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let d := (op ⦋0⦌)
  let s := orderedMappingSpaceObjEquiv W (v 1) (v 0) d t (h.app d t)
  have l : SSet.stdSimplex.asOrderHom s.val 0 = 1 :=
    congrArg SSet.stdSimplex.obj₀Equiv s.property.1
  have r : SSet.stdSimplex.asOrderHom s.val 1 = 0 :=
    congrArg SSet.stdSimplex.obj₀Equiv s.property.2
  have q := (SSet.stdSimplex.asOrderHom s.val).monotone (show (0 : Fin 2) ≤ 1 by decide)
  have impossible : (1 : Fin 2) ≤ 0 := by simpa only [l,r] using q
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) impossible
end Walking
end
end QIN
end

section
open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QIO
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem vpost {T U : BisimplicialSet.{u}} {K : SSet.{u}} (g : verticalParameter K ⟶ T) (f : T ⟶ U) :
    verticalParameterHomEquiv K U (g ≫ f) = verticalParameterHomEquiv K T g ≫ f.app (op ⦋0⦌) :=
  verticallyDiscreteAdjRowZero.homEquiv_naturality_right (horizontalColumnFunctors.flip.map g) (horizontalColumnFunctors.flip.map f)

private theorem specializeFamily {A E : BisimplicialSet.{u}} (K : SSet.{u}) (i : vertexObject ⟶ A)
    (g : K ⟶ verticalMappingObject A E) :
    verticalParameterHomEquiv K E
      (CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from (verticalParameter K) ≫ i)
        (𝟙 (verticalParameter K)) ≫ verticalMappingFamilyEquiv A E K g) =
        g ≫ (evaluationAtPoint i E).app (op ⦋0⦌) := by
  let T := verticalParameter K
  let f := (verticalParameterHomEquiv K ((ihom A).obj E)).symm g
  change verticalParameterHomEquiv K E (CartesianMonoidalCategory.lift _ (𝟙 T) ≫ uncurry f) = _
  have h : CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from T ≫ i) (𝟙 T) ≫ uncurry f =
      f ≫ evaluationAtPoint i E := by
    rw [uncurry_eq,evaluationAtPoint,← Category.assoc,← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,CartesianMonoidalCategory.lift_fst]
      simp [← Category.assoc,vertexObjectIsTerminal.hom_ext (f ≫ vertexObjectIsTerminal.from _) (vertexObjectIsTerminal.from T)]
    · simp
  rw [h,vpost,Equiv.apply_symm_apply]

private theorem zeroComp {K : SSet.{u}} {A E : BisimplicialSet.{u}} (f : verticalParameter K ⟶ A) (g : A ⟶ E) :
    f.app (op ⦋0⦌) ≫ g.app (op ⦋0⦌) = verticalParameterHomEquiv K E (f ≫ g) := rfl
private theorem unc_eq {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K : SSet.{u}} (φ : QFL.Fam p a K) :
    QFL.unc φ = verticalMappingFamilyEquiv _ _ K (φ ≫ pullback.fst _ _) := rfl
theorem atIdentity {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K : SSet.{u}} (φ : QFL.Fam p a K) :
    (QFK.inc X a K).app (op ⦋0⦌) ≫ (QFL.unc φ).app (op ⦋0⦌) =
      (φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ := by
  rw [Category.assoc,QHC.evaluation_fst,← Category.assoc,zeroComp,unc_eq,QFK.inc]
  exact specializeFamily K (covariantRepresentableIdentityMap X a) (φ ≫ pullback.fst _ _)
theorem agree {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (φ : QFL.Fam p a K) (y : L ⟶ QFN.Fiber p a) (sq : CommSq φ r (QFQ.ev p a) y) :
    QFK.inc X a K ≫ QFL.unc φ = QFM.vreindex r ≫ QFQ.liftPoint p a y := by
  apply QFS.vext
  simp only [NatTrans.comp_app]
  exact QFS.gluing_eq sq (pullback.fst _ _) (atIdentity p a φ) (QFQ.liftPoint_zero p a y)
set_option maxHeartbeats 750000 in
theorem raw_lift {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (h : HasLiftingProperty (QFR.unionMap a r) p)
    (φ : QFL.Fam p a K) (y : L ⟶ QFN.Fiber p a) (sq : CommSq φ r (QFQ.ev p a) y) :
    ∃ l : QFK.P X a L ⟶ E, l ≫ p = QFM.xf X a L ∧ QFM.repTest X a r ≫ l = QFL.unc φ ∧
      QFK.inc X a L ≫ l = QFQ.liftPoint p a y := by
  exact QFSglue.joint (QFK.inc X a K) (QFM.vreindex r) (QFM.repTest X a r) (QFK.inc X a L)
    (QFM.commute_id X a r) p (QFM.xf X a L) (QFL.unc φ) (QFQ.liftPoint p a y)
    (agree p a r φ y sq) (QFS.over p a r φ) (QFQ.overPoint p a y).w h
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
    rw [QFS.unc_pre,ul,left]
  · apply pullback.hom_ext
    · rw [← atIdentity,ul]
      exact (NatTrans.congr_app right (op ⦋0⦌)).trans (QFQ.liftPoint_zero p a y)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
theorem actual_lifting {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (h : HasLiftingProperty (QFR.unionMap a r) p) : HasLiftingProperty r (QFQ.ev p a) := by
  constructor
  intro φ y sq
  obtain ⟨l,lp,left,right⟩ := raw_lift p a r h φ y sq
  obtain ⟨fam,le,ri⟩ := repack p a r φ y l lp left right
  exact ⟨⟨fam,le,ri⟩⟩
theorem evaluation {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (covariantYonedaEvaluation p a) := by
  let i := horizontalInitialVertex.{u} 1
  have hi : leftAnodyneExtensions i := by simpa only [i,QGO.initial_edge] using leftAnodyneExtensions_initialEndpoint.{u}
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (verticallyDiscrete.map i) p
  have hq := QGU.cylinder_weight i hi p hp q
  intro K L r hr
  let : Mono r := hr
  apply actual_lifting p a r
  suffices h : HasLiftingProperty ((Arrow.mk (QGH.endpoint 0) □ Arrow.mk (QFR.unionMap a r)).hom) p by
    let := h
    exact (QGK.cylinderRetract a r).leftLiftingProperty p
  apply (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (verticallyDiscrete.map i)
      (QFR.unionMap a r)) q).2
  exact (isReedyTrivialFibration_iff_rlp_monomorphisms _).1 hq _ (QFR.mono a r)
end
end QIO
end

end NativeYoneda

namespace NativeYoneda
open CategoryTheory Opposite MorphismProperty LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace QIN
universe u
variable (X : BisimplicialSet.{u}) (b a : Vertex X)
theorem all_monos (hX : IsSegalSpace X) :
    (monomorphisms SSet.{u}).rlp (QIM.evaluation X b a) :=
  (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (QIO.evaluation _ (isReedyLeftFibration_covariantRepresentableProjection hX b) a)
    (rlp_of_isIso _ (QIM.fiberIso X b a).hom)
theorem spaces (hX : IsSegalSpace X) :
    IsIso (toKanHomotopyCategory.map (QIM.evaluation X b a)) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (all_monos X b a hX))

end QIN
end NativeYoneda
namespace NativeYoneda
open CategoryTheory Limits Opposite MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
universe u

/-- Evaluation at the distinguished identity lifts against every simplicial monomorphism.
The map is the existing Shared map, not a chosen weakly equivalent surrogate. -/
theorem evaluation_rlp {E X : BisimplicialSet.{u}} (p : E ⟶ X)
    (hp : IsReedyLeftFibration p) (a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (covariantYonedaEvaluation p a) :=
  QIO.evaluation p hp a

/-- The strict fiber of the covariant representable at `b`, evaluated at `a`,
is the native ordered mapping space with direction `b ⟶ a`. -/
noncomputable def representableFiberIso (X : BisimplicialSet.{u}) (b a : Vertex X) :=
  QIM.fiberIso X b a

/-- The contravariant representable evaluation, valued in the ordered mapping space. -/
noncomputable abbrev representableEvaluation (X : BisimplicialSet.{u}) (b a : Vertex X) :=
  QIM.evaluation X b a

/-- For a Segal base, the actual comparison for the represented pair lifts against every mono. -/
theorem representableEvaluation_rlp (X : BisimplicialSet.{u}) (hX : IsSegalSpace X) (b a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (representableEvaluation X b a) := QIN.all_monos X b a hX

/-- Consequently the representable comparison becomes an isomorphism in Ho(Spaces). -/
theorem representableEvaluation_spaces (X : BisimplicialSet.{u}) (hX : IsSegalSpace X) (b a : Vertex X) :
    IsIso (toKanHomotopyCategory.map (representableEvaluation X b a)) := QIN.spaces X b a hX
end NativeYoneda

#print axioms NativeYoneda.evaluation_rlp
#print axioms NativeYoneda.representableFiberIso
#print axioms NativeYoneda.representableEvaluation_rlp
#print axioms NativeYoneda.representableEvaluation_spaces
#print axioms NativeYoneda.QIN.identity
#print axioms NativeYoneda.QIN.Walking.good
#print axioms NativeYoneda.QIN.Walking.reject
