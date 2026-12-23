import QFG
import QFF
/-! Frozen Yoneda evaluation: unpack the *input* of the inner Pi on the
object row and retain its moving target in the actual dependent result.
The sharp distinction is between a family of points z:K→X₀ and a single
global vertex.  We do not postulate an identification of general C1 Pis. -/
open CategoryTheory Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Simplicial
open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify RzkSource.C1
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFH
universe u
set_option backward.isDefEq.respectTransparency false
abbrev row (X : BisimplicialSet.{u}) (n : Nat) := X.obj (op ⦋n⦌)
noncomputable abbrev rep (X : BisimplicialSet.{u}) (a : Vertex X) := covariantRepresentable X a
noncomputable abbrev π (X : BisimplicialSet.{u}) (a : Vertex X) := covariantRepresentableProjection X a

/-- Vertical naturality of the pinned, degreewise join chart. Horizontal
degree n is arbitrary; at n=0 this encodes the argument (z,f:a→z). -/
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

/-- Rebuild a point of the row from the original arrow and its source condition. -/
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

/-- With arbitrary simplicial target z, sections of the actual representable
over z are precisely arrows with ordered faces (a,z). -/
abbrev Sections (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) (z : K ⟶ row X 0) :=
  {s : K ⟶ row (rep X a) 0 // s ≫ (π X a).app (op ⦋0⦌) = z}
abbrev Edges (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) (z : K ⟶ row X 0) :=
  {g : K ⟶ row X 1 // g ≫ X.δ 1 = SSet.const a ∧ g ≫ X.δ 0 = z}

noncomputable def sectionEquiv (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) (z : K ⟶ row X 0) :
    Sections X a K z ≃ Edges X a K z where
  toFun s := ⟨s.val ≫ forgetJoin X a 0,by
    constructor
    · rw [Category.assoc,← start_eq,forget_start,SSet.comp_const]
    · rw [Category.assoc,forget_target,s.property]⟩
  invFun e := by
    have h : e.val ≫ start X 0 = SSet.const a := by rw [start_eq]; exact e.property.1
    exact ⟨rebuild X a 0 K e.val h,by
      rw [← forget_target,← Category.assoc,rebuild_forget,e.property.2]⟩
  left_inv s := by
    apply Subtype.ext; apply cancel_forget
    exact rebuild_forget X a 0 K (s.val ≫ forgetJoin X a 0) (by rw [Category.assoc,forget_start,SSet.comp_const])
  right_inv e := by
    apply Subtype.ext
    exact rebuild_forget X a 0 K e.val (by rw [start_eq]; exact e.property.1)

noncomputable def reSec {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} {z : K ⟶ row X 0}
    (r : L ⟶ K) (s : Sections X a K z) : Sections X a L (r ≫ z) :=
  ⟨r ≫ s.val, by rw [Category.assoc,s.property]⟩
def reEdge {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} {z : K ⟶ row X 0}
    (r : L ⟶ K) (f : Edges X a K z) : Edges X a L (r ≫ z) :=
  ⟨r ≫ f.val,by constructor <;> rw [Category.assoc]; rw [f.property.1,SSet.comp_const]; rw [f.property.2]⟩
theorem section_natural (X : BisimplicialSet.{u}) (a : Vertex X) {K L : SSet.{u}} (z : K ⟶ row X 0)
    (r : L ⟶ K) (s : Sections X a K z) :
    sectionEquiv X a L _ (reSec a r s) = reEdge a r (sectionEquiv X a K z s) := by
  apply Subtype.ext
  exact Category.assoc r s.val _

/-- Realize the actual pre-diagonal domain, with slot 3 free to vary over K. -/
def slots {X : BisimplicialSet.{u}} (a : Vertex X) {K : SSet.{u}} (z : K ⟶ row X 0) :
    Fin 4 → (K ⟶ row X 0) := fun i => if i = 3 then z else SSet.const a
def env {X : BisimplicialSet.{u}} (l : Nat) (a : Vertex X) {K : SSet.{u}} (z : K ⟶ row X 0) :
    QFF.Val K X 4 := fun k c => if k = l ∧ c = 0 then some (slots a z) else none

noncomputable def domainEquiv {X : BisimplicialSet.{u}} (l : Nat) (a : Vertex X) {K : SSet.{u}}
    (z : K ⟶ row X 0) :
    QFF.Realize (env l a z) (QFF.sourceHom l) ≃ Sections X a K z :=
  (QFF.literalEquiv l _ (slots a z) (by simp [env])).trans (sectionEquiv X a K z).symm

/-- The exact literal family-code shape; universe, carrier, family and point
are retained. The dependent variable under the hom binder does not change z. -/
structure Slots (n : Nat) where
  objLevel : Nat
  famLevel : Nat
  obj : Fin n
  family : Fin n
  atSlot : Fin n
  deriving DecidableEq,Repr
def readValue {n v : Nat} : TypeAt 0 n v → Option (Slots n)
  | .el v (.app (.mk (.el u (.var x)) (.universe w)) (.var c) (.var z)) =>
    if v = w then some ⟨u,v,x,c,z⟩ else none
  | _ => none
abbrev valueForm {n : Nat} (s : Slots n) : TypeAt 0 n s.famLevel :=
  .el s.famLevel (.app (.mk (.el s.objLevel (.var s.obj)) (.universe s.famLevel))
    (.var s.family) (.var s.atSlot))
theorem reads_canonical {n : Nat} (s : Slots n) : readValue (valueForm s) = some s := by
  cases s; simp [valueForm,readValue]
def mapSlot {n n' : Nat} (r : Fin n → Fin n') (s : Slots n) : Slots n' :=
  ⟨s.objLevel,s.famLevel,r s.obj,r s.family,r s.atSlot⟩
def raw {n n' : Nat} (r : Fin n → Fin n') : RawMap 0 n 0 n' :=
  .root (ShapeTuple.id 0) (fun i => .var (r i))
theorem rename_code {n n' : Nat} (r : Fin n → Fin n') (s : Slots n) :
    (valueForm s).subst (raw r) = valueForm (mapSlot r s) := rfl

def transformCert (l m : Nat) := PlainHom.prepend (YonedaEvaluation.validContext l m) (YonedaEvaluation.transformForm l m)
theorem transformAccepted (l m : Nat) : (transformCert l m).replay.isSome = true := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))
theorem transformChecked (l m : Nat) :
    CheckedForm (YonedaEvaluation.context l m) (.pi (YonedaEvaluation.transform l m 0)) :=
  let h := ((transformCert l m).replay.get (transformAccepted l m)).down
  ⟨h.1,h.2.1⟩

/-- The exact inner Π annotation in the public frozen transformForm forest. -/
def outputTy {n v u : Nat} (b : Binder IntervalExpr Tope (root 0 n) u v) : TypeAt 0 (n+1) v :=
  match b with | .mk _ result => result
theorem read_before (l m : Nat) : readValue (outputTy (YonedaEvaluation.arrow l m 0)) =
    some ⟨l,m,0,2,3⟩ := reads_canonical ⟨l,m,(0 : Fin 5),2,3⟩
theorem read_after (l m : Nat) : readValue (outputTy (YonedaEvaluation.atBase l m)) =
    some ⟨l,m,0,2,1⟩ := reads_canonical ⟨l,m,(0 : Fin 5),2,1⟩
theorem read_result (l m : Nat) : readValue (YonedaEvaluation.value l m 1 (YonedaEvaluation.base 0 2)) =
    some ⟨l,m,0,2,1⟩ := reads_canonical ⟨l,m,(0 : Fin 4),2,1⟩

/-- The simple, over-base interpretation of C(z) for a chosen analytic
coefficient. Semantic lookup receives no lift or value. -/
abbrev Values {X E : BisimplicialSet.{u}} (p : E ⟶ X) {K : SSet.{u}} (z : K ⟶ row X 0) :=
  {e : K ⟶ row E 0 // e ≫ p.app (op ⦋0⦌) = z}
def Value {X E : BisimplicialSet.{u}} (p : E ⟶ X) {n m : Nat} {K : SSet.{u}}
    (e : Slots n → Option (K ⟶ row X 0)) (B : TypeAt 0 n m) : Type u :=
  match (readValue B).bind e with | none => PEmpty | some z => Values p z
def valSlots {X : BisimplicialSet.{u}} (a : Vertex X) {K : SSet.{u}} (z : K ⟶ row X 0)
    (l m : Nat) (s : Slots 5) : Option (K ⟶ row X 0) :=
  if s.objLevel = l ∧ s.famLevel = m ∧ s.obj = 0 ∧ s.family = 2 then
    if s.atSlot = 1 then some (SSet.const a) else if s.atSlot = 3 then some z else none
  else none

def beforeEquiv {X E : BisimplicialSet.{u}} (p : E ⟶ X) (l m : Nat) (a : Vertex X)
    {K : SSet.{u}} (z : K ⟶ row X 0) :
    Value p (valSlots a z l m) (outputTy (YonedaEvaluation.arrow l m 0)) ≃ Values p z := by
  unfold Value
  rw [read_before]
  simp [valSlots]
  exact Equiv.refl _
def afterEquiv {X E : BisimplicialSet.{u}} (p : E ⟶ X) (l m : Nat) (a : Vertex X)
    {K : SSet.{u}} (z : K ⟶ row X 0) :
    Value p (valSlots a z l m) (outputTy (YonedaEvaluation.atBase l m)) ≃ Values p (SSet.const a : K ⟶ _) := by
  unfold Value
  rw [read_after]
  simp [valSlots]
  exact Equiv.refl _

private theorem vpost {T U : BisimplicialSet.{u}} {K : SSet.{u}} (g : verticalParameter K ⟶ T) (f : T ⟶ U) :
    verticalParameterHomEquiv K U (g ≫ f) = verticalParameterHomEquiv K T g ≫ f.app (op ⦋0⦌) :=
  verticallyDiscreteAdjRowZero.homEquiv_naturality_right (horizontalColumnFunctors.flip.map g) (horizontalColumnFunctors.flip.map f)

/-- Consume the actual argument of the dependent arrow: apply the original
uncurried transformation to its entire generalized point of the representable.
Its value lies over *z* by the original base square, not by a preselected lift. -/
noncomputable def applyAt {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}} (z : K ⟶ row X 0)
    (φ : K ⟶ verticalSliceMappingSpace p (π X a)) (s : Sections X a K z) : Values p z := by
  let F := verticalSliceMappingSpaceHomEquiv p _ K φ
  let q := (verticalParameterHomEquiv K (rep X a)).symm s.val
  refine ⟨verticalParameterHomEquiv K E (CartesianMonoidalCategory.lift q (𝟙 _) ≫ F.val),?_⟩
  rw [← vpost,Category.assoc,F.property,CartesianMonoidalCategory.lift_fst_assoc,vpost,Equiv.apply_symm_apply,s.property]

noncomputable def interpretedArrow {X E : BisimplicialSet.{u}} (p : E ⟶ X) (l m : Nat) (a : Vertex X)
    {K : SSet.{u}} (z : K ⟶ row X 0) (φ : K ⟶ verticalSliceMappingSpace p (π X a)) :
    QFF.Realize (env l a z) (QFF.sourceHom l) →
      Value p (valSlots a z l m) (outputTy (YonedaEvaluation.arrow l m 0)) :=
  fun g => (beforeEquiv p l m a z).symm (applyAt p a z φ (domainEquiv l a z g))

/-- Convert an actual bisimplicial point to its general constant K-family. -/
private theorem vconst {A : BisimplicialSet.{u}} (K : SSet.{u}) (i : vertexObject ⟶ A) :
    verticalParameterHomEquiv K A (vertexObjectIsTerminal.from (verticalParameter K) ≫ i) =
      SSet.stdSimplex.isTerminalObj₀.from K ≫ verticalPoint i := by
  rw [vpost]
  change _ = _ ≫ verticalPointIso.hom ≫ i.app (op ⦋0⦌)
  rw [← Category.assoc]
  congr 1
  exact (SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _

private theorem point_const {A : BisimplicialSet.{u}} (a : Vertex A) :
    verticalPoint ((vertexMapEquiv A).symm a) = (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) := by
  apply SSet.yonedaEquiv.injective
  rw [verticalPoint,SSet.yonedaEquiv_comp,SSet.yonedaEquiv_const,← vertexMapEquiv_eq_app,Equiv.apply_symm_apply]

noncomputable def idSection {X : BisimplicialSet.{u}} (a : Vertex X) (K : SSet.{u}) :
    Sections X a K (SSet.const a) :=
  ⟨verticalParameterHomEquiv K (rep X a) (vertexObjectIsTerminal.from _ ≫ covariantRepresentableIdentityMap X a),by
    rw [vconst,Category.assoc,verticalPoint_comp,covariantRepresentableIdentityMap_projection,SSet.comp_const]⟩

theorem idSection_edge {X : BisimplicialSet.{u}} (a : Vertex X) (K : SSet.{u}) :
    (sectionEquiv X a K _ (idSection a K)).val = SSet.const a ≫ X.σ 0 := by
  change (verticalParameterHomEquiv K (rep X a) (_ ≫ _)) ≫ forgetJoin X a 0 = _
  rw [vconst,covariantRepresentableIdentityMap,point_const,SSet.comp_const,SSet.const_comp,SSet.const_comp]
  congr 1
  change ((covariantRepresentableObjEquiv X a 0 _) (covariantRepresentableIdentity X a)).val = _
  rw [← QFE.columnId_zero,QFE.columnId_read,vertexInColumn_zero]

theorem idApplication {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u})
    (φ : K ⟶ verticalSliceMappingSpace p (π X a)) (l m : Nat) :
    (applyAt p a (SSet.const a) φ (idSection a K)).val =
      QFG.output p a K φ (QFG.bodySpine l m) := by
  change verticalParameterHomEquiv K E
    (CartesianMonoidalCategory.lift ((verticalParameterHomEquiv K (rep X a)).symm (verticalParameterHomEquiv K (rep X a)
      (_ ≫ covariantRepresentableIdentityMap X a))) _ ≫ _) =
    verticalParameterHomEquiv K E (CartesianMonoidalCategory.lift
      (_ ≫ (vertexMapEquiv _).symm (QFG.joined a l (YonedaEvaluation.identity l) (QFE.source l))) _ ≫ _)
  rw [Equiv.symm_apply_apply,QFG.joined_eq]
  rfl

theorem literal_comparison {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u})
    (φ : K ⟶ verticalSliceMappingSpace p (π X a)) (l m : Nat) :
    ((beforeEquiv p l m a (SSet.const a)) (interpretedArrow p l m a (SSet.const a) φ
      ((domainEquiv l a (SSet.const a)).symm (idSection a K)))).val =
    (φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ := by
  rw [interpretedArrow,Equiv.apply_symm_apply,Equiv.apply_symm_apply,idApplication p a K φ l m,QFG.output_eq]

namespace Control
abbrev K := (Δ[1] : SSet.{0})
abbrev X : BisimplicialSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj K
abbrev a : Vertex X := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)
theorem moving_ne_const : (𝟙 K) ≠ SSet.const a := by
  intro h
  apply QFE.Control.unequalCuts
  calc
    _ = SSet.stdSimplex.δ (1 : Fin 2) ≫ 𝟙 K := (Category.comp_id _).symm
    _ = SSet.const a := by rw [h,SSet.comp_const]
    _ = SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 K := by rw [h,SSet.comp_const]
    _ = _ := Category.comp_id _
theorem moving_has_no_domain (l : Nat) : ¬ Nonempty (QFF.Realize (env l a (𝟙 K)) (QFF.sourceHom l)) := by
  rintro ⟨g⟩
  let b := sectionEquiv X a K (𝟙 K) (domainEquiv l a _ g)
  have hs : b.val = SSet.const a := (Category.comp_id b.val).symm.trans b.property.1
  have ht : b.val = 𝟙 K := (Category.comp_id b.val).symm.trans b.property.2
  exact moving_ne_const (ht.symm.trans hs)
theorem diagonal_has_domain (l : Nat) : Nonempty (QFF.Realize (env l a (SSet.const a : K ⟶ _)) (QFF.sourceHom l)) := by
  let f : Edges X a K (SSet.const a) := ⟨SSet.const a,Category.comp_id _,Category.comp_id _⟩
  exact ⟨(domainEquiv l a _).symm ((sectionEquiv X a _ _).symm f)⟩
/-- Even the result code (not just its hom domain) detects a stale z:=a.
Here the coefficient lies entirely over vertex zero; it admits no section
over the moving identity of Δ[1]. -/
abbrev E : BisimplicialSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})
def coeff : E ⟶ X := (Functor.const SimplexCategoryᵒᵖ).map (SSet.const a)
theorem has_after (l m : Nat) : Nonempty
    (Value coeff (valSlots a (𝟙 K) l m) (outputTy (YonedaEvaluation.atBase l m))) := by
  exact ⟨(afterEquiv coeff l m a (𝟙 K)).symm ⟨SSet.stdSimplex.isTerminalObj₀.from K,SSet.comp_const _ a⟩⟩
theorem no_before (l m : Nat) : ¬ Nonempty
    (Value coeff (valSlots a (𝟙 K) l m) (outputTy (YonedaEvaluation.arrow l m 0))) := by
  rintro ⟨v⟩
  let e := beforeEquiv coeff l m a (𝟙 K) v
  apply moving_ne_const
  exact e.property.symm.trans (SSet.comp_const e.val a)
end Control

#print axioms QFH.transformChecked
#print axioms QFH.Control.no_before
#print axioms QFH.Control.has_after
#print axioms QFH.chart_nat
#print axioms QFH.forget_target
#print axioms QFH.sectionEquiv
#print axioms QFH.section_natural
#print axioms QFH.domainEquiv
#print axioms QFH.read_before
#print axioms QFH.read_after
#print axioms QFH.read_result
#print axioms QFH.rename_code
#print axioms QFH.applyAt
#print axioms QFH.interpretedArrow
#print axioms QFH.idSection_edge
#print axioms QFH.idApplication
#print axioms QFH.literal_comparison
#print axioms QFH.Control.moving_has_no_domain
#print axioms QFH.Control.diagonal_has_domain
end QFH
