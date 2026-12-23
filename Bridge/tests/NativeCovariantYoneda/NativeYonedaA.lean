import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
import LeanFormalizations.CompleteSegalSpaces.Finality
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestrictionTranspose
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.LeftRightFibrations
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor

/-! Native simplicial proof of the covariant Yoneda evaluation lifting property. -/
namespace NativeYoneda

section
open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFE
universe u
end QFE
namespace QFE
set_option backward.isDefEq.respectTransparency false
universe u
theorem joinedIdentity_read {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.yonedaEquiv ((prefixPointJoinStdIso 0).inv ≫
      ((joinExtensionsSimplexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⦋0⦌)
        (pointUndercategoryIdentity x)).val) = C.σ 0 x := by
  rw [pointUndercategoryIdentity, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((prefixPointJoinStdIso 0).inv ≫ SSet.const x) =
    C.map (SimplexCategory.σ 0).op x
  rw [SSet.comp_const, ← SSet.yonedaEquiv_const x, SSet.yonedaEquiv_naturality]
  simp only [SSet.comp_const, SSet.yonedaEquiv_const]

noncomputable def columnId (X : BisimplicialSet.{u}) (a : Vertex X) (d : SimplexCategoryᵒᵖ) :
    ((covariantRepresentable X a).obj (op ⦋0⦌)).obj d :=
  pointUndercategoryIdentity (vertexInColumn X a d)
theorem columnId_zero (X : BisimplicialSet.{u}) (a : Vertex X) :
    columnId X a (op ⦋0⦌) = covariantRepresentableIdentity X a := rfl
theorem columnId_read (X : BisimplicialSet.{u}) (a : Vertex X) (d : SimplexCategoryᵒᵖ) :
    ((covariantRepresentableObjEquiv X a 0 d) (columnId X a d)).val =
      (X.σ 0).app d (vertexInColumn X a d) :=
  joinedIdentity_read (C := horizontalColumn X d) _
end QFE
namespace QFE
universe u
set_option backward.isDefEq.respectTransparency false
namespace Control
end Control
end QFE
namespace QFE
end QFE
end

section
open CategoryTheory Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFH
universe u
set_option backward.isDefEq.respectTransparency false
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

abbrev Sections (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) (z : K ⟶ row X 0) :=
  {s : K ⟶ row (rep X a) 0 // s ≫ (π X a).app (op ⦋0⦌) = z}
private theorem vpost {T U : BisimplicialSet.{u}} {K : SSet.{u}} (g : verticalParameter K ⟶ T) (f : T ⟶ U) :
    verticalParameterHomEquiv K U (g ≫ f) = verticalParameterHomEquiv K T g ≫ f.app (op ⦋0⦌) :=
  verticallyDiscreteAdjRowZero.homEquiv_naturality_right (horizontalColumnFunctors.flip.map g) (horizontalColumnFunctors.flip.map f)

private theorem vconst {A : BisimplicialSet.{u}} (K : SSet.{u}) (i : vertexObject ⟶ A) :
    verticalParameterHomEquiv K A (vertexObjectIsTerminal.from (verticalParameter K) ≫ i) =
      SSet.stdSimplex.isTerminalObj₀.from K ≫ verticalPoint i := by
  rw [vpost]
  change _ = _ ≫ verticalPointIso.hom ≫ i.app (op ⦋0⦌)
  rw [← Category.assoc]
  congr 1
  exact (SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _

noncomputable def idSection {X : BisimplicialSet.{u}} (a : Vertex X) (K : SSet.{u}) :
    Sections X a K (SSet.const a) :=
  ⟨verticalParameterHomEquiv K (rep X a) (vertexObjectIsTerminal.from _ ≫ covariantRepresentableIdentityMap X a),by
    rw [vconst,Category.assoc,verticalPoint_comp,covariantRepresentableIdentityMap_projection,SSet.comp_const]⟩

namespace Control
end Control
end QFH
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open AugmentedSimplexCategory
namespace QFK
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section
abbrev P (X : BisimplicialSet.{u}) (a : Vertex X) (T : SSet.{u}) :=
  QFH.rep X a ⊗ verticalParameter T
def inc (X : BisimplicialSet.{u}) (a : Vertex X) (T : SSet.{u}) : verticalParameter T ⟶ P X a T :=
  CartesianMonoidalCategory.lift
    (vertexObjectIsTerminal.from _ ≫ covariantRepresentableIdentityMap X a) (𝟙 _)
abbrev forget (X : BisimplicialSet.{u}) (a : Vertex X) (T : SSet.{u}) :
    P X a T ⟶ verticalParameter T := CartesianMonoidalCategory.snd _ _

theorem inc_row (X : BisimplicialSet.{u}) (a : Vertex X) (T : SSet.{u}) :
    (inc X a T).app (op ⦋0⦌) = CartesianMonoidalCategory.lift (QFH.idSection a T).val (𝟙 T) := by
  rfl

end
end QFK
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFL
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section
abbrev Fam {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u}) :=
  K ⟶ verticalSliceMappingSpace p (QFH.π X a)
noncomputable abbrev unc {X E : BisimplicialSet.{u}} {p : E ⟶ X} {a : Vertex X} {K : SSet.{u}} (φ : Fam p a K) :=
  (verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K φ).val
end
end QFL
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFM
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
def vreindex {K L : SSet.{u}} (r : L ⟶ K) : verticalParameter L ⟶ verticalParameter K where
  app _ := r
  naturality _ _ _ := by change 𝟙 _ ≫ r = r ≫ 𝟙 _; simp
def repTest (X : BisimplicialSet.{u}) (a : Vertex X) {K L : SSet.{u}} (r : L ⟶ K) :
    QFK.P X a L ⟶ QFK.P X a K :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
    (CartesianMonoidalCategory.snd _ _ ≫ vreindex r)

abbrev xf (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :=
  CartesianMonoidalCategory.fst (QFH.rep X a) (verticalParameter K) ≫ QFH.π X a
theorem commute_id (X : BisimplicialSet.{u}) (a : Vertex X) {K L : SSet.{u}} (r : L ⟶ K) :
    QFK.inc X a L ≫ repTest X a r = vreindex r ≫ QFK.inc X a K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [QFK.inc,repTest,← Category.assoc,vertexObjectIsTerminal.hom_ext
      (vreindex r ≫ vertexObjectIsTerminal.from _) (vertexObjectIsTerminal.from _)]
  · simp [QFK.inc,repTest]

end
end QFM
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open AugmentedSimplexCategory
namespace QFN
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
def shiftMap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m+1⦌ ⟶ ⦋n+1⦌ :=
  (prefixPointOrdinalIso m).inv ≫ tensorHomOf (𝟙 ⦋0⦌) θ ≫ (prefixPointOrdinalIso n).hom
abbrev joinMap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.map θ)
theorem joinPrefix {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : joinMap.{u} θ ≫ (prefixPointJoinStdIso n).hom =
    (prefixPointJoinStdIso m).hom ≫ SSet.stdSimplex.map (shiftMap θ) := by
  have w : joinMap.{u} θ ≫ (simplicialJoinStdIso 0 n).hom =
      (simplicialJoinStdIso 0 m).hom ≫ SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋0⦌) θ) := by
    have hi : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 Δ[0] := SSet.stdSimplex.map_id ⦋0⦌
    unfold joinMap
    rw [← hi]
    exact simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) θ
  simp only [prefixPointJoinStdIso,Iso.trans_hom,Functor.mapIso_hom,← Category.assoc,w]
  simp [shiftMap,Category.assoc]

abbrev first (n : Nat) := SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0
abbrev rest (n : Nat) := SimplexCategory.δ (0 : Fin (n+2))
theorem first_prefix {m n : Nat} (θ : ⦋m⦌ ⟶ ⦋n⦌) : first m ≫ shiftMap θ = first n := by
  apply SSet.stdSimplex.{0}.map_injective
  rw [Functor.map_comp,← prefixPointJoinStdIso_point,← prefixPointJoinStdIso_point]
  rw [Category.assoc,← joinPrefix,← Category.assoc]
  change (simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map _) ≫ _ = _
  rw [simplicialJoinInl_naturality,Category.id_comp]

theorem rest_prefix {m n : Nat} (θ : ⦋m⦌ ⟶ ⦋n⦌) : rest m ≫ shiftMap θ = θ ≫ rest n := by
  apply SSet.stdSimplex.{0}.map_injective
  rw [Functor.map_comp,Functor.map_comp]
  change SSet.stdSimplex.δ (0 : Fin (m+2)) ≫ _ = _ ≫ SSet.stdSimplex.δ (0 : Fin (n+2))
  rw [← prefixPointJoinStdIso_base,← prefixPointJoinStdIso_base]
  rw [Category.assoc,← joinPrefix,← Category.assoc]
  change (simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map _) ≫ _ = _
  rw [simplicialJoinInr_naturality,Category.assoc]

theorem chart (X : BisimplicialSet.{u}) (a : Vertex X) {m n : Nat} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (QFH.rep X a).map θ.op ≫ QFH.forgetJoin X a m = QFH.forgetJoin X a n ≫ X.map (shiftMap θ).op := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
  let C := horizontalColumn X d
  let z : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[n] ⟶ (pointedColumns X a).obj d := s
  let e := prefixPointJoinStdIso.{u} m
  let e' := prefixPointJoinStdIso.{u} n
  have he : e.inv ≫ joinMap θ = SSet.stdSimplex.map (shiftMap θ) ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc,joinPrefix,← Category.assoc,Iso.inv_hom_id,Category.id_comp,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change SSet.yonedaEquiv (X := C) (e.inv ≫ joinMap θ ≫ z.right) =
    C.map (shiftMap θ).op (SSet.yonedaEquiv (X := C) (e'.inv ≫ z.right))
  rw [SSet.yonedaEquiv_naturality,← Category.assoc,he,Category.assoc]

abbrev Fiber {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :=
  pullback (p.app (op ⦋0⦌)) (SSet.const (X := (Δ[0] : SSet.{u})) a)
end
end QFN
end

section
open CategoryTheory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFQ
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
abbrev ev {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) := covariantYonedaEvaluation p a
def liftPoint {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (y : K ⟶ QFN.Fiber p a) := (verticalParameterHomEquiv K E).symm (y ≫ pullback.fst _ _)
theorem liftPoint_zero {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (y : K ⟶ QFN.Fiber p a) : (liftPoint p a y).app (op ⦋0⦌) = y ≫ pullback.fst _ _ :=
  (verticalParameterHomEquiv K E).apply_symm_apply _
theorem inc_mono (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) : Mono (QFK.inc X a K) := by
  have h : QFK.inc X a K ≫ QFK.forget X a K = 𝟙 _ := CartesianMonoidalCategory.lift_snd _ _
  have : IsSplitMono (QFK.inc X a K) := ⟨⟨QFK.forget X a K,h⟩⟩
  infer_instance
theorem overPoint {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (y : K ⟶ QFN.Fiber p a) : CommSq (liftPoint p a y) (QFK.inc X a K) p (QFM.xf X a K) := by
  constructor
  apply (verticalParameterHomEquiv K X).injective
  change (liftPoint p a y).app (op ⦋0⦌) ≫ p.app _ = (QFK.inc X a K).app (op ⦋0⦌) ≫ (QFM.xf X a K).app _
  rw [liftPoint_zero,Category.assoc,pullback.condition,QFK.inc_row]
  change y ≫ pullback.snd _ _ ≫ SSet.const a = CartesianMonoidalCategory.lift (QFH.idSection a K).val (𝟙 _) ≫ CartesianMonoidalCategory.fst _ _ ≫ (QFH.π X a).app _
  rw [CartesianMonoidalCategory.lift_fst_assoc,(QFH.idSection a K).property]
  simp [SSet.comp_const]
end
end QFQ
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFR
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L)
theorem cut : IsPullback (QFK.inc X a K) (QFM.vreindex r) (QFM.repTest X a r) (QFK.inc X a L) := by
  apply IsPullback.mk' (QFM.commute_id X a r)
  · intro T f g h _
    have := QFQ.inc_mono X a K
    exact (cancel_mono _).mp h
  · intro T f g h
    let s := f ≫ QFK.forget X a K
    have hs : s ≫ QFM.vreindex r = g := by
      have e := h =≫ QFK.forget X a L
      simpa [s,QFK.forget,QFK.inc,QFM.repTest,Category.assoc] using e
    refine ⟨s,?_,hs⟩
    apply CartesianMonoidalCategory.hom_ext
    · have e := h =≫ CartesianMonoidalCategory.fst (QFH.rep X a) (verticalParameter L)
      have d : s ≫ vertexObjectIsTerminal.from _ = g ≫ vertexObjectIsTerminal.from _ := vertexObjectIsTerminal.hom_ext _ _
      simp only [QFM.repTest,QFK.inc,Category.assoc,CartesianMonoidalCategory.lift_fst] at e ⊢
      rw [← Category.assoc,d,Category.assoc,← e]
    · change s ≫ QFK.inc X a K ≫ QFK.forget X a K = _
      simp [s,QFK.forget,QFK.inc]
theorem param_mono [Mono r] : Mono (QFM.vreindex r) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro n
  exact inferInstanceAs (Mono r)
theorem rep_mono [Mono r] : Mono (QFM.repTest X a r) := by
  have hr := param_mono r
  constructor
  intro T f g h
  apply CartesianMonoidalCategory.hom_ext
  · simpa [QFM.repTest,Category.assoc] using h =≫ CartesianMonoidalCategory.fst (QFH.rep X a) (verticalParameter L)
  · apply (cancel_mono (QFM.vreindex r)).mp
    simpa [QFM.repTest,Category.assoc] using h =≫ QFK.forget X a L
abbrev bd := pushout (QFK.inc X a K) (QFM.vreindex r)
abbrev unionMap : bd a r ⟶ QFK.P X a L := (IsPushout.of_hasPushout (QFK.inc X a K) (QFM.vreindex r)).desc (QFM.repTest X a r) (QFK.inc X a L) (QFM.commute_id X a r)
theorem mono [Mono r] : Mono (unionMap a r) := by
  have := QFQ.inc_mono X a L
  have := rep_mono a r
  apply (NatTrans.mono_iff_mono_app _).2; intro n
  apply (NatTrans.mono_iff_mono_app _).2; intro d
  let F := ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj n) ⋙ ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
  let sq := IsPushout.of_hasPushout (QFK.inc X a K) (QFM.vreindex r)
  change Mono (F.map (unionMap a r))
  apply Types.mono_of_isPushout_of_isPullback (F.map_isPushout sq) (F.map_isPullback (cut a r))
  · rw [← F.map_comp]; exact congrArg F.map (sq.inl_desc _ _ _)
  · rw [← F.map_comp]; exact congrArg F.map (sq.inr_desc _ _ _)
  · intro x y _ _ h
    exact (CategoryTheory.mono_iff_injective (F.map (QFK.inc X a L))).1 inferInstance h
end
end QFR
end

section
open CategoryTheory Limits
universe v u
namespace QFSglue
theorem joint {C : Type u} [Category.{v} C] {O D A B E X : C}
    (i : O ⟶ D) (v : O ⟶ A) [HasPushout i v] (m : D ⟶ B) (j : A ⟶ B) (comm : i ≫ m = v ≫ j)
    (p : E ⟶ X) (bot : B ⟶ X) (F : D ⟶ E) (g : A ⟶ E)
    (agree : i ≫ F = v ≫ g) (fbase : F ≫ p = m ≫ bot) (gbase : g ≫ p = j ≫ bot)
    (h : HasLiftingProperty ((IsPushout.of_hasPushout i v).desc m j comm) p) :
    ∃ l : B ⟶ E, l ≫ p = bot ∧ m ≫ l = F ∧ j ≫ l = g := by
  let b := IsPushout.of_hasPushout i v
  let w := b.desc F g agree
  let t := b.desc m j comm
  have sq : CommSq w t p bot := by
    constructor
    apply b.hom_ext
    · simpa only [w,t,b.inl_desc_assoc] using fbase
    · simpa only [w,t,b.inr_desc_assoc] using gbase
  refine ⟨sq.lift,sq.fac_right,?_,?_⟩
  · calc m ≫ sq.lift = (pushout.inl i v ≫ t) ≫ sq.lift := by rw [show pushout.inl i v ≫ t = m from b.inl_desc _ _ _]
         _ = F := by rw [Category.assoc,sq.fac_left]; exact b.inl_desc _ _ _
  · calc j ≫ sq.lift = (pushout.inr i v ≫ t) ≫ sq.lift := by rw [show pushout.inr i v ≫ t = j from b.inr_desc _ _ _]
         _ = g := by rw [Category.assoc,sq.fac_left]; exact b.inr_desc _ _ _
end QFSglue
end

section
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
theorem over {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) (φ : QFL.Fam p a K) :
    QFL.unc φ ≫ p = QFM.repTest X a r ≫ QFM.xf X a L := by
  have e := (verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K φ).property
  change QFL.unc φ ≫ p = QFM.xf X a K at e
  exact e.trans (by simp [QFM.repTest,QFM.xf])
end
end QFS
end

section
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
end
end QFT
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories AugmentedSimplexCategory
namespace QGF
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem shift_zero {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (QFN.shiftMap θ).toOrderHom 0 = 0 :=
  congrArg (fun f : ⦋0⦌ ⟶ ⦋n+1⦌ => f.toOrderHom 0) (QFN.first_prefix θ)
theorem shift_succ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m+1)) :
    (QFN.shiftMap θ).toOrderHom j.succ = (θ.toOrderHom j).succ := by
  have h := congrArg (fun f : ⦋m⦌ ⟶ ⦋n+1⦌ => f.toOrderHom j) (QFN.rest_prefix θ)
  change (QFN.shiftMap θ).toOrderHom ((0 : Fin (m+2)).succAbove j) =
    (0 : Fin (n+2)).succAbove (θ.toOrderHom j) at h
  simpa only [Fin.succAbove_zero] using h
end
end QGF
end

end NativeYoneda
