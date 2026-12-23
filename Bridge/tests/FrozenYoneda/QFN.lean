import QFM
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

theorem raw_initial (X : BisimplicialSet.{u}) {m n : Nat} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    X.map (shiftMap θ).op ≫ X.map (first m).op = X.map (first n).op := by
  rw [← X.map_comp,← op_comp,first_prefix]

theorem raw_rest (X : BisimplicialSet.{u}) {m n : Nat} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    X.map (shiftMap θ).op ≫ X.map (rest m).op = X.map (rest n).op ≫ X.map θ.op := by
  rw [← X.map_comp,← X.map_comp,← op_comp,← op_comp,rest_prefix]

def Cartesian {X E : BisimplicialSet.{u}} (p : E ⟶ X) :=
  ∀ n, IsPullback (p.app (op n)) (QFM.initial E n) (QFM.initial X n) (p.app (op ⦋0⦌))
abbrev Fiber {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :=
  pullback (p.app (op ⦋0⦌)) (SSet.const (X := (Δ[0] : SSet.{u})) a)
abbrev f {X : BisimplicialSet.{u}} (a : Vertex X) (K : SSet.{u}) (n : Nat) :
    QFH.row (QFK.P X a K) n ⟶ QFH.row (QFH.rep X a) n :=
  (CartesianMonoidalCategory.fst (QFH.rep X a) (verticalParameter K)).app (op ⦋n⦌)
abbrev t {X : BisimplicialSet.{u}} (a : Vertex X) (K : SSet.{u}) (n : Nat) :
    QFH.row (QFK.P X a K) n ⟶ K := (QFK.forget X a K).app (op ⦋n⦌)
def root {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) (n : Nat) :
    QFH.row (QFK.P X a K) n ⟶ QFH.row E (n+1) :=
  (hp ⦋n+1⦌).lift (f a K n ≫ QFH.forgetJoin X a n) (t a K n ≫ y ≫ pullback.fst _ _) (by
    change (f a K n ≫ QFH.forgetJoin X a n) ≫ QFH.start X n = (t a K n ≫ y ≫ pullback.fst _ _) ≫ _
    rw [Category.assoc,QFH.forget_start,Category.assoc,Category.assoc,pullback.condition]
    simp [SSet.comp_const])
theorem proj {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) (n : Nat) :
    root p hp a K y n ≫ p.app (op ⦋n+1⦌) = f a K n ≫ QFH.forgetJoin X a n :=
  (hp ⦋n+1⦌).lift_fst _ _ _
theorem ini {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) (n : Nat) :
    root p hp a K y n ≫ E.map (first n).op = t a K n ≫ y ≫ pullback.fst _ _ :=
  (hp ⦋n+1⦌).lift_snd _ _ _

theorem root_nat {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) {m n : Nat} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (QFK.P X a K).map θ.op ≫ root p hp a K y m = root p hp a K y n ≫ E.map (shiftMap θ).op := by
  apply (hp ⦋m+1⦌).hom_ext
  · rw [Category.assoc,proj,Category.assoc,p.naturality,← Category.assoc (root _ _ _ _ _ _),proj,
      Category.assoc,← chart,← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ QFH.forgetJoin X a m) ((CartesianMonoidalCategory.fst (QFH.rep X a) (verticalParameter K)).naturality θ.op)
  · change _ ≫ E.map (first m).op = _ ≫ E.map (first m).op
    rw [Category.assoc,ini,Category.assoc,raw_initial,ini,← Category.assoc,← Category.assoc]
    have h : (QFK.P X a K).map θ.op ≫ t a K m = t a K n := by
      exact (QFK.forget X a K).naturality θ.op |>.trans (Category.comp_id _)
    rw [h,Category.assoc]

def family {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) : QFK.P X a K ⟶ E where
  app n := root p hp a K y n.unop.len ≫ E.map (rest n.unop.len).op
  naturality n m θ := by
    change (QFK.P X a K).map θ.unop.op ≫ root p hp a K y m.unop.len ≫ E.map (rest m.unop.len).op =
      (root p hp a K y n.unop.len ≫ E.map (rest n.unop.len).op) ≫ E.map θ.unop.op
    rw [← Category.assoc,root_nat p hp a K y θ.unop,Category.assoc,raw_rest,Category.assoc]

theorem forget_proj (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    QFH.forgetJoin X a n ≫ X.map (rest n).op = (QFH.π X a).app (op ⦋n⦌) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
  exact (covariantRepresentableProjection_objEquiv X a n d s).symm

theorem family_over {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) : family p hp a K y ≫ p = QFM.xf X a K := by
  apply NatTrans.ext; funext n
  change (root p hp a K y n.unop.len ≫ E.map (rest n.unop.len).op) ≫ p.app n =
    f a K n.unop.len ≫ (QFH.π X a).app n
  rw [Category.assoc,p.naturality,← Category.assoc,proj,Category.assoc,forget_proj]

def extend {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) : QFL.Fam p a K :=
  (verticalSliceMappingSpaceHomEquiv _ _ _).symm ⟨family p hp a K y,family_over p hp a K y⟩
theorem unc_ext {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) : QFL.unc (extend p hp a K y) = family p hp a K y := by
  unfold QFL.unc extend; rw [Equiv.apply_symm_apply]

theorem inc_root {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) : (QFK.inc X a K).app (op ⦋0⦌) ≫ root p hp a K y 0 =
    (y ≫ pullback.fst _ _) ≫ E.σ (0 : Fin 1) := by
  apply (hp ⦋1⦌).hom_ext
  · rw [Category.assoc,proj,Category.assoc]
    have h : E.σ 0 ≫ p.app (op ⦋1⦌) = p.app (op ⦋0⦌) ≫ X.σ 0 := p.naturality _
    rw [h,QFK.inc_row,← Category.assoc (CartesianMonoidalCategory.lift _ _) (f a K 0)]
    change (CartesianMonoidalCategory.lift _ (𝟙 K) ≫ CartesianMonoidalCategory.fst _ _) ≫ _ = _
    rw [CartesianMonoidalCategory.lift_fst]
    have b : (QFH.idSection a K).val ≫ QFH.forgetJoin X a 0 = SSet.const a ≫ X.σ 0 := QFH.idSection_edge a K
    rw [b,Category.assoc,← Category.assoc (pullback.fst _ _) (p.app _),pullback.condition]
    simp
  · change _ ≫ E.map (first 0).op = _ ≫ E.map (first 0).op
    rw [Category.assoc,ini,QFK.inc_row,← Category.assoc (CartesianMonoidalCategory.lift _ _) (t a K 0)]
    change (CartesianMonoidalCategory.lift _ (𝟙 K) ≫ CartesianMonoidalCategory.snd _ _) ≫ _ =
      (y ≫ pullback.fst _ _) ≫ E.σ (0 : Fin 1) ≫ QFM.initial E ⦋1⦌
    rw [CartesianMonoidalCategory.lift_snd,Category.id_comp,QFM.initial_one,
      SimplicialObject.δ_comp_σ_succ' E (by decide : (1 : Fin 2) = (0 : Fin 1).succ),Category.comp_id]

theorem section_eval {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X)
    (K : SSet.{u}) (y : K ⟶ Fiber p a) : extend p hp a K y ≫ covariantYonedaEvaluation p a = y := by
  apply pullback.hom_ext
  · rw [← QFM.identityLift,unc_ext]
    change (QFK.inc X a K).app _ ≫ root p hp a K y 0 ≫ E.map (rest 0).op = _
    rw [← Category.assoc,inc_root,Category.assoc]
    change (y ≫ pullback.fst _ _) ≫ (E.σ (0 : Fin 1) ≫ E.δ (0 : Fin 2)) = _
    rw [SimplicialObject.δ_comp_σ_self' E (by decide : (0 : Fin 2) = (0 : Fin 1).castSucc),Category.comp_id]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Genuine strict initial-vertex pullbacks give a strict, source-compatible
Yoneda isomorphism. Ordinary Reedy left fibrations do not by definition
give these pullbacks; the general derived inverse is a separate problem. -/
theorem yoneda_iso {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Cartesian p) (a : Vertex X) :
    IsIso (covariantYonedaEvaluation p a) := by
  apply isIso_of_yoneda_map_bijective; intro K
  exact ⟨fun _ _ h => QFM.faithful p (QFM.separated_of_pullback p hp) a K _ _ h,
    fun y => ⟨extend p hp a K y,section_eval p hp a K y⟩⟩

#print axioms chart
#print axioms root_nat
#print axioms family
#print axioms family_over
#print axioms inc_root
#print axioms section_eval
#print axioms yoneda_iso
end
end QFN
