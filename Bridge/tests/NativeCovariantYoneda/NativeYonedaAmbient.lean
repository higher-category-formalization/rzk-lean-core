import NativeYonedaMixed
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveHomotopy

/-! The actual ambient bisimplicial interval cotensor, without assuming
that columnwise equivalences alone give a map of coherent families. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace NativeYoneda.Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev I := (Δ[1] : SSet.{u})
abbrev J := verticallyDiscrete.obj I.{u}
abbrev tr := horizontalColumnFunctors.{u}.flip
abbrev Col (X : BisimplicialSet.{u}) (d : SimplexCategoryᵒᵖ) := horizontalColumn X d
abbrev pow (X : BisimplicialSet.{u}) := (ihom J).obj X
abbrev entry (T : BisimplicialSet.{u}) (j : Fin 2) := verticallyDiscreteCylinderEndpoint T (SSet.stdSimplex.obj₀Equiv.symm j : I.{u} _⦋0⦌)
abbrev φcol {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) : Col X d ⟶ Col Y d :=
  (tr.map f).app d
theorem entry_col (T : BisimplicialSet.{u}) (j : Fin 2) (d : SimplexCategoryᵒᵖ) :
    φcol (entry T j) d = leftCylinderEndpoint j (Col T d) := by
  ext m x; rfl

variable (X : BisimplicialSet.{u}) (a : Vertex X)
abbrev obj := fatRepresentable X a
abbrev P (d : SimplexCategoryᵒᵖ) := (pointedColumns X a).obj d
abbrev atD (d : SimplexCategoryᵒᵖ) := SSet.yonedaEquiv (P X a d).hom
abbrev unwrap (d : SimplexCategoryᵒᵖ) (L : SSet.{u}) (g : L ⟶ fixedSourceArrows (atD X a d)) :=
  (fixedSourceArrowsHomEquiv (atD X a d) g).val

def totalCyl : J ⊗ obj X a ⟶ X :=
  tr.map ({app := fun d => unwrap X a d _ (𝟙 _)
           naturality := by
             intro d e θ
             let g := (pointedColumns X a).map θ
             change I ◁ H.map g ≫ unwrap X a e _ (𝟙 _) = unwrap X a d _ (𝟙 _) ≫ g.right
             rw [← fixedSourceArrowsHomEquiv_naturality,Category.comp_id]
             simpa only [Category.id_comp] using fixedSourceArrowsMap_onCylinder g (𝟙 _)
            } : (pointedColumns X a ⋙ H) ⋙ tensorLeft I ⟶ transposeSimplicialSpace X)

def intoPower : obj X a ⟶ pow X := curry (totalCyl X a)
def endpoint (j : Fin 2) : pow X ⟶ X := entry (pow X) j ≫ uncurry (𝟙 (pow X))

def constantMap (T : BisimplicialSet.{u}) : T ⟶ X :=
  tr.map ({app := fun d => SSet.const (atD X a d)
           naturality := by
             intro d e θ
             rw [SSet.comp_const,SSet.const_comp]
             have h (j : SimplexCategoryᵒᵖ) : atD X a j = vertexInColumn X a j := SSet.yonedaEquiv_const _
             rw [h,h]
             exact congrArg SSet.const (vertexInColumn_natural X a θ).symm
          } : transposeSimplicialSpace T ⟶ transposeSimplicialSpace X)

theorem cap_source : entry (obj X a) 0 ≫ totalCyl X a = constantMap X a _ := by
  apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
  have h := (fixedSourceArrowsHomEquiv (atD X a d) (𝟙 (fixedSourceArrows (atD X a d)))).property
  have j := entry_col (obj X a) 0 d
  exact NatTrans.congr_app ((congrArg (· ≫ unwrap X a d _ (𝟙 _)) j).trans h) m

theorem cap_target : entry (obj X a) 1 ≫ totalCyl X a = fatProjection X a := by
  apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
  have h := fixedSourceArrowsHomEquiv_target (atD X a d) (𝟙 (fixedSourceArrows (atD X a d)))
  rw [Category.id_comp] at h
  exact NatTrans.congr_app ((congrArg (· ≫ unwrap X a d _ (𝟙 _)) (entry_col (obj X a) 1 d)).trans h) m

theorem entry_natural {T S : BisimplicialSet.{u}} (j : Fin 2) (g : T ⟶ S) :
    entry T j ≫ J ◁ g = g ≫ entry S j := by
  apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
  apply ConcreteCategory.hom_ext; intro t; rfl

theorem curry_endpoint {T : BisimplicialSet.{u}} (j : Fin 2) (f : J ⊗ T ⟶ X) :
    curry f ≫ endpoint X j = entry T j ≫ f := by
  unfold endpoint
  rw [← Category.assoc,← entry_natural,Category.assoc,← uncurry_natural_left,Category.comp_id,uncurry_curry]

theorem source : intoPower X a ≫ endpoint X 0 = constantMap X a _ :=
  (curry_endpoint X 0 _).trans (cap_source X a)
theorem target : intoPower X a ≫ endpoint X 1 = fatProjection X a :=
  (curry_endpoint X 1 _).trans (cap_target X a)

theorem comp_constant {T S : BisimplicialSet.{u}} (f : T ⟶ S) :
    f ≫ constantMap X a S = constantMap X a T := by
  apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
  apply ConcreteCategory.hom_ext; intro t; rfl

variable {T : BisimplicialSet.{u}}
def sourceColumn (g : J ⊗ T ⟶ X) (h : entry T 0 ≫ g = constantMap X a T) (d : SimplexCategoryᵒᵖ) :
    {f : I ⊗ Col T d ⟶ (P X a d).right // leftCylinderEndpoint 0 (Col T d) ≫ f = SSet.const (atD X a d)} :=
  ⟨φcol g d,by rw [← entry_col]; exact congrArg (fun z => φcol z d) h⟩
def packCol (g : J ⊗ T ⟶ X) (h : entry T 0 ≫ g = constantMap X a T) (d : SimplexCategoryᵒᵖ) :
    Col T d ⟶ fixedSourceArrows (atD X a d) := (fixedSourceArrowsHomEquiv _).symm (sourceColumn X a g h d)
theorem pack_read (g : J ⊗ T ⟶ X) (h : entry T 0 ≫ g = constantMap X a T) (d : SimplexCategoryᵒᵖ) :
    unwrap X a d _ (packCol X a g h d) = φcol g d :=
  congrArg Subtype.val ((fixedSourceArrowsHomEquiv _).apply_symm_apply (sourceColumn X a g h d))

def globalWrap (g : J ⊗ T ⟶ X) (h : entry T 0 ≫ g = constantMap X a T) :
    T ⟶ obj X a := by
  refine tr.map ({app := packCol X a g h, naturality := ?_} : transposeSimplicialSpace T ⟶ (pointedColumns X a ⋙ H))
  intro d e θ
  apply (fixedSourceArrowsHomEquiv (atD X a e)).injective
  apply Subtype.ext
  let α := (transposeSimplicialSpace T).map θ
  let β := (pointedColumns X a).map θ
  let v := packCol X a g h
  calc
    unwrap X a e _ (α ≫ v e) = I ◁ α ≫ unwrap X a e _ (v e) := fixedSourceArrowsHomEquiv_naturality _ _ _
    _ = I ◁ α ≫ φcol g e := congrArg (I ◁ α ≫ ·) (pack_read X a g h e)
    _ = φcol g d ≫ β.right := (tr.map g).naturality θ
    _ = unwrap X a d _ (v d) ≫ β.right := congrArg (· ≫ β.right) (pack_read X a g h d).symm
    _ = unwrap X a e _ (v d ≫ fixedSourceArrowsMap β) := (fixedSourceArrowsMap_onCylinder β _).symm

theorem read_col (f : T ⟶ obj X a) (d : SimplexCategoryᵒᵖ) :
    φcol (J ◁ f ≫ totalCyl X a) d = unwrap X a d _ (φcol f d) := by
  have h := fixedSourceArrowsHomEquiv_naturality (atD X a d) (φcol f d) (𝟙 _)
  rw [Category.comp_id] at h
  exact h.symm

theorem globalWrap_uncurry (g : J ⊗ T ⟶ X) (h : entry T 0 ≫ g = constantMap X a T) :
    J ◁ globalWrap X a g h ≫ totalCyl X a = g := by
  apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
  change (φcol (J ◁ globalWrap X a g h ≫ totalCyl X a) d).app m = (φcol g d).app m
  have hc : unwrap X a d _ (φcol (globalWrap X a g h) d) = φcol g d := pack_read X a g h d
  exact NatTrans.congr_app ((read_col X a (globalWrap X a g h) d).trans hc) m

theorem intoPower_mono : Mono (intoPower X a) := by
  constructor; intro T f g e
  have u := congrArg (fun p : T ⟶ pow X => uncurry p) e
  simp only [uncurry_natural_left,intoPower,uncurry_curry] at u
  apply NatTrans.ext; funext m; apply NatTrans.ext; funext d
  have v := congrArg (fun y => φcol y d) u
  rw [read_col,read_col] at v
  exact NatTrans.congr_app ((fixedSourceArrowsHomEquiv (atD X a d)).injective (Subtype.ext v)) m

def overPower (f : T ⟶ pow X) (h : f ≫ endpoint X 0 = constantMap X a T) : T ⟶ obj X a :=
  globalWrap X a (uncurry f) (by rw [← curry_endpoint,curry_uncurry,h])

theorem overPower_realizes (f : T ⟶ pow X) (h : f ≫ endpoint X 0 = constantMap X a T) :
    overPower X a f h ≫ intoPower X a = f := by
  apply ((ihom.adjunction J).homEquiv _ _).symm.injective
  change uncurry (overPower X a f h ≫ curry (totalCyl X a)) = uncurry f
  rw [uncurry_natural_left,uncurry_curry]
  apply globalWrap_uncurry

def globalEquiv (T : BisimplicialSet.{u}) :
    (T ⟶ obj X a) ≃ {g : T ⟶ pow X // g ≫ endpoint X 0 = constantMap X a T} where
  toFun f := ⟨f ≫ intoPower X a,by rw [Category.assoc,source,comp_constant]⟩
  invFun g := overPower X a g.val g.property
  left_inv f := by
    let : Mono (intoPower X a) := intoPower_mono X a
    apply (cancel_mono (intoPower X a)).1
    apply overPower_realizes
  right_inv g := Subtype.ext (overPower_realizes X a g.val g.property)

theorem as_vertex (T : BisimplicialSet.{u}) :
    constantMap X a T = vertexObjectIsTerminal.from T ≫ (vertexMapEquiv X).symm a := by
  have h : constantMap X a vertexObject = (vertexMapEquiv X).symm a := by
    apply (vertexMapEquiv X).injective
    rw [Equiv.apply_symm_apply,vertexMapEquiv_eq_app _ _ (SSet.stdSimplex.obj₀Equiv.symm 0)]
    change (SSet.const (atD X a (op ⦋0⦌)) : (Δ[0] : SSet.{u}) ⟶ _).app _ _ = a
    have h₀ : atD X a (op ⦋0⦌) = a := (SSet.yonedaEquiv_const _).trans (vertexInColumn_zero X a)
    rw [h₀]
    simp [SSet.const]
  rw [← h,comp_constant]

/-- The fixed-source domain of the evaluation is the *actual global source
fiber* of the ambient interval exponential, tested against any bisimplicial
space (not only decomposable rectangle probes). -/
theorem ambient_pullback : IsPullback (intoPower X a) (vertexObjectIsTerminal.from (obj X a))
    (endpoint X 0) ((vertexMapEquiv X).symm a) := by
  let e := endpoint X 0
  let v := (vertexMapEquiv X).symm a
  have w := (source X a).trans (as_vertex X a (obj X a))
  let w' (s : PullbackCone e v) : s.fst ≫ e = constantMap X a s.pt := by
    rw [as_vertex]
    exact s.condition.trans (congrArg (· ≫ v) (vertexObjectIsTerminal.hom_ext _ _))
  let z (s : PullbackCone e v) := overPower X a s.fst (w' s)
  have hz (s : PullbackCone e v) : z s ≫ intoPower X a = s.fst := overPower_realizes _ _ _ _
  let : Mono (intoPower X a) := intoPower_mono X a
  apply IsPullback.of_isLimit' ⟨w⟩
  exact PullbackCone.IsLimit.mk w z hz (fun _ => vertexObjectIsTerminal.hom_ext _ _)
    (fun s _ h _ => (cancel_mono (intoPower X a)).1 (h.trans (hz s).symm))

/-- The full endpoint square, not merely its source component. -/
def endpoints : pow X ⟶ X ⊗ X := lift (endpoint X 0) (endpoint X 1)
def anchored : X ⟶ X ⊗ X := lift (constantMap X a X) (𝟙 X)

theorem ambient_ordered : IsPullback (intoPower X a) (fatProjection X a)
    (endpoints X) (anchored X a) := by
  let E := endpoints X
  let j := anchored X a
  have w : intoPower X a ≫ E = fatProjection X a ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,E,endpoints,j,anchored,lift_fst,source,comp_constant]
    · simp only [Category.assoc,E,endpoints,j,anchored,lift_snd,target,Category.comp_id]
  let hs (s : PullbackCone E j) : s.fst ≫ endpoint X 0 = constantMap X a s.pt := by
    simpa only [Category.assoc,E,endpoints,j,anchored,lift_fst,comp_constant] using
      congrArg (fun z => z ≫ fst X X) s.condition
  let ht (s : PullbackCone E j) : s.fst ≫ endpoint X 1 = s.snd := by
    simpa only [Category.assoc,E,endpoints,j,anchored,lift_snd,Category.comp_id] using
      congrArg (fun z => z ≫ snd X X) s.condition
  let z (s : PullbackCone E j) := overPower X a s.fst (hs s)
  have hz (s : PullbackCone E j) : z s ≫ intoPower X a = s.fst := overPower_realizes _ _ _ _
  have hb (s : PullbackCone E j) : z s ≫ fatProjection X a = s.snd := by
    rw [← target X a,← Category.assoc,hz]; exact ht s
  let : Mono (intoPower X a) := intoPower_mono X a
  apply IsPullback.of_isLimit' ⟨w⟩
  exact PullbackCone.IsLimit.mk w z hz hb
    (fun s _ h _ => (cancel_mono (intoPower X a)).1 (h.trans (hz s).symm))

end
end NativeYoneda.Pointed.Ambient
#print axioms NativeYoneda.Pointed.Ambient.source
#print axioms NativeYoneda.Pointed.Ambient.target
#print axioms NativeYoneda.Pointed.Ambient.globalEquiv
#print axioms NativeYoneda.Pointed.Ambient.ambient_pullback

#print axioms NativeYoneda.Pointed.Ambient.ambient_ordered
