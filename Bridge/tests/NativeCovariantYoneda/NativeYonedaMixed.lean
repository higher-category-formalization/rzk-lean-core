import NativeYonedaArguments

/-! The same argument with an arbitrary horizontal shape L and arbitrary
vertical parameter T. This represents entire parameterized cylinders, not a
list of checks on 0- and 1-simplices. -/
open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace NativeYoneda.Pointed.Mixed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (X : BisimplicialSet.{u}) (a : Vertex X)
abbrev P (d : SimplexCategoryᵒᵖ) := (pointedColumns X a).obj d
abbrev base (d : SimplexCategoryᵒᵖ) := SSet.yonedaEquiv (P X a d).hom
abbrev W (Y : BisimplicialSet.{u}) (L : SSet.{u}) := horizontalWeightedLimit Y L
variable (L : SSet.{u})
abbrev arrow := W X (Δ[1] ⊗ L)
abbrev family := W (fatRepresentable X a) L
abbrev face (j : Fin 2) := horizontalRestriction X (leftCylinderEndpoint j L)
abbrev target := horizontalWeightedLimitMap (fatProjection X a) L
abbrev slot {d : SimplexCategoryᵒᵖ} (g : (family X a L).obj d) :=
  (fixedSourceArrowsHomEquiv (base X a d) g).val

def unroll : family X a L ⟶ arrow X L where
  app d := ↾ fun g => slot X a L g
  naturality d e θ := by
    apply ConcreteCategory.hom_ext; intro g
    exact fixedSourceArrowsMap_onCylinder ((pointedColumns X a).map θ) g

theorem slot_source {d : SimplexCategoryᵒᵖ} (g : (family X a L).obj d) :
    leftCylinderEndpoint 0 L ≫ slot X a L g = SSet.const (base X a d) :=
  (fixedSourceArrowsHomEquiv (base X a d) g).property

theorem slot_target {d : SimplexCategoryᵒᵖ} (g : (family X a L).obj d) :
    leftCylinderEndpoint 1 L ≫ slot X a L g = (target X a L).app d g := by
  exact fixedSourceArrowsHomEquiv_target _ _

variable (T : SSet.{u})
def constant : T ⟶ W X L where
  app d := ↾ fun _ => SSet.const (base X a d)
  naturality d e θ := by
    apply ConcreteCategory.hom_ext; intro t
    change SSet.const (base X a e) = SSet.const (base X a d) ≫ (transposeSimplicialSpace X).map θ
    rw [SSet.const_comp]
    congr 1
    have h (j : SimplexCategoryᵒᵖ) : base X a j = vertexInColumn X a j := SSet.yonedaEquiv_const _
    rw [h,h]
    exact (vertexInColumn_natural X a θ).symm

abbrev Args (b : T ⟶ W X L) := {f : T ⟶ family X a L // f ≫ target X a L = b}
abbrev Cyl (b : T ⟶ W X L) := {g : T ⟶ arrow X L //
  g ≫ face X L 0 = constant X a L T ∧ g ≫ face X L 1 = b}

theorem argument_faces (b : T ⟶ W X L) (f : Args X a L T b) :
    (f.val ≫ unroll X a L) ≫ face X L 0 = constant X a L T ∧
    (f.val ≫ unroll X a L) ≫ face X L 1 = b := by
  constructor
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
    exact slot_source X a L (f.val.app d t)
  · refine Eq.trans ?_ f.property
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
    exact slot_target X a L (f.val.app d t)

variable {T}
def wrap {g : T ⟶ arrow X L} (h : g ≫ face X L 0 = constant X a L T) : T ⟶ family X a L where
  app d := ↾ fun t => (fixedSourceArrowsHomEquiv (base X a d)).symm
    ⟨g.app d t,congrArg (fun f : T ⟶ W X L => f.app d t) h⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext; intro t
    apply (fixedSourceArrowsHomEquiv (base X a e)).injective
    apply Subtype.ext
    let h₀ (d : SimplexCategoryᵒᵖ) (x : T.obj d) :
        leftCylinderEndpoint 0 L ≫ g.app d x = SSet.const (base X a d) :=
      congrArg (fun f : T ⟶ W X L => f.app d x) h
    let mk (d : SimplexCategoryᵒᵖ) (x : T.obj d) :=
      (fixedSourceArrowsHomEquiv (base X a d)).symm ⟨g.app d x,h₀ d x⟩
    change ((fixedSourceArrowsHomEquiv _) (mk e (T.map θ t))).val =
      ((fixedSourceArrowsHomEquiv _) (mk d t ≫ fixedSourceArrowsMap ((pointedColumns X a).map θ))).val
    rw [fixedSourceArrowsMap_onCylinder]
    dsimp only [mk]; rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact g.naturality_apply θ t

theorem wrap_unroll {g : T ⟶ arrow X L} (h : g ≫ face X L 0 = constant X a L T) :
    wrap X a L h ≫ unroll X a L = g := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
  exact congrArg Subtype.val ((fixedSourceArrowsHomEquiv _).apply_symm_apply _)

theorem unroll_inj {f g : T ⟶ family X a L} (h : f ≫ unroll X a L = g ≫ unroll X a L) : f = g := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
  apply (fixedSourceArrowsHomEquiv (base X a d)).injective
  exact Subtype.ext (congrArg (fun z : T ⟶ arrow X L => z.app d t) h)

theorem unroll_target : unroll X a L ≫ face X L 1 = target X a L := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
  exact slot_target X a L t

def mixedEquiv (b : T ⟶ W X L) : Args X a L T b ≃ Cyl X a L T b where
  toFun f := ⟨f.val ≫ unroll X a L,argument_faces X a L T b f⟩
  invFun g := ⟨wrap X a L g.property.1,by rw [← unroll_target X a L,← Category.assoc,wrap_unroll,g.property.2]⟩
  left_inv f := by
    apply Subtype.ext; apply unroll_inj X a L
    apply wrap_unroll
    exact (argument_faces X a L T b f).1
  right_inv g := Subtype.ext (wrap_unroll X a L g.property.1)

/-- Natural in the horizontal shape, including when a moving target crosses
a horizontal edge; this is not just covariance in the vertical parameter. -/
theorem horizontal_restrict {L' : SSet.{u}} (i : L' ⟶ L) :
    horizontalRestriction (fatRepresentable X a) i ≫ unroll X a L' =
    unroll X a L ≫ horizontalRestriction X ((Δ[1] : SSet.{u}) ◁ i) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro g
  exact fixedSourceArrowsHomEquiv_naturality (base X a d) i g

theorem simultaneous_restrict {T' L' : SSet.{u}} (r : T' ⟶ T) (i : L' ⟶ L) (g : T ⟶ family X a L) :
    ((r ≫ g) ≫ horizontalRestriction (fatRepresentable X a) i) ≫ unroll X a L' =
    r ≫ (g ≫ unroll X a L) ≫ horizontalRestriction X ((Δ[1] : SSet.{u}) ◁ i) := by
  rw [Category.assoc,horizontal_restrict,Category.assoc,Category.assoc]

open CartesianMonoidalCategory
def endpoints : arrow X L ⟶ W X L ⊗ W X L := lift (face X L 0) (face X L 1)
def orderedTarget : W X L ⟶ W X L ⊗ W X L := lift (constant X a L _) (𝟙 _)
theorem comp_const {K M : SSet.{u}} (r : K ⟶ M) : r ≫ constant X a L M = constant X a L K := rfl
theorem unroll_source : unroll X a L ≫ face X L 0 = constant X a L (family X a L) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro g
  exact slot_source X a L g

/-- The actual horizontal weighted fixed-source object is the ordered-endpoint
pullback over (a,variable target), naturally in the horizontal shape. No CSS
or pointwise truncation hypothesis is needed. -/
theorem ordered_pullback : IsPullback (unroll X a L) (target X a L) (endpoints X L) (orderedTarget X a L) := by
  let F := family X a L
  let U := unroll X a L
  let V := target X a L
  let e := endpoints X L
  let j := orderedTarget X a L
  have w : U ≫ e = V ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,e,endpoints,j,orderedTarget,lift_fst,U,V,unroll_source,comp_const]
    · simp only [Category.assoc,e,endpoints,j,orderedTarget,lift_snd,U,V,unroll_target,Category.comp_id]
  let src (s : PullbackCone e j) : s.fst ≫ face X L 0 = constant X a L s.pt := by
    have z := congrArg (fun u => u ≫ fst _ _) s.condition
    simpa only [Category.assoc,e,endpoints,j,orderedTarget,lift_fst,comp_const] using z
  let dst (s : PullbackCone e j) : s.fst ≫ face X L 1 = s.snd := by
    have z := congrArg (fun u => u ≫ snd _ _) s.condition
    simpa only [Category.assoc,e,endpoints,j,orderedTarget,lift_snd,Category.comp_id] using z
  let z (s : PullbackCone e j) : s.pt ⟶ F := wrap X a L (src s)
  have zu (s : PullbackCone e j) : z s ≫ U = s.fst := wrap_unroll X a L (src s)
  have zv (s : PullbackCone e j) : z s ≫ V = s.snd := by
    change z s ≫ target X a L = s.snd
    rw [← unroll_target X a L,← Category.assoc]
    exact (congrArg (· ≫ face X L 1) (zu s)).trans (dst s)
  apply IsPullback.of_isLimit' ⟨w⟩
  exact PullbackCone.IsLimit.mk w z zu zv (fun s m hm _ => unroll_inj X a L (hm.trans (zu s).symm))

end
end NativeYoneda.Pointed.Mixed
#print axioms NativeYoneda.Pointed.Mixed.mixedEquiv
#print axioms NativeYoneda.Pointed.Mixed.simultaneous_restrict
#print axioms NativeYoneda.Pointed.Mixed.ordered_pullback
