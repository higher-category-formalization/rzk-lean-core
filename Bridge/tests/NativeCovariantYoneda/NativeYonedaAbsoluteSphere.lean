import NativeYonedaSphereControl
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-! Absolute detection on the actual quotient sphere Δ[2]/∂Δ[2].
A free simplicial homotopy may ordinarily move a basepoint. In the explicit
coefficient K all 0- and 1-simplices are forced, so on the collapsed point
even such a homotopy is stationary. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace NativeYoneda.Sphere.Absolute
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev D := (Δ[2] : SSet.{0})
abbrev B := (∂Δ[2] : SSet.{0})
abbrev pt := (Δ[0] : SSet.{0})
abbrev I := (Δ[1] : SSet.{0})
abbrev inc : B ⟶ D := (SSet.boundary 2).ι
abbrev crush : B ⟶ pt := SSet.stdSimplex.isTerminalObj₀.from _
abbrev sphereObject := pushout inc crush
abbrev disk : D ⟶ sphereObject := pushout.inl inc crush
abbrev pole : pt ⟶ sphereObject := pushout.inr inc crush
abbrev K := QHI.code

theorem zero_unique (z : K _⦋0⦌) : z = QHL.pt := by
  apply QHI.Cocy.ext; funext i j k
  fin_cases i; fin_cases j; fin_cases k
  apply QHI.repeat01
theorem point_constant (f : pt ⟶ K) : f = SSet.const QHL.pt := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]; apply zero_unique
theorem interval_unique (f g : I ⟶ K) : f = g :=
  SSet.yonedaEquiv.injective ((QHI.one_zero _).trans (QHI.one_zero _).symm)
theorem point_cylinder_constant (f : pt ⊗ I ⟶ K) : f = SSet.const QHL.pt := by
  let z : I ⟶ pt ⊗ I := lift (SSet.stdSimplex.isTerminalObj₀.from I) (𝟙 I)
  have h : snd pt I ≫ z = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [z,Category.assoc,lift_snd,Category.comp_id,Category.id_comp]
  calc
    f = snd pt I ≫ z ≫ f := by rw [← Category.assoc,h,Category.id_comp]
    _ = snd pt I ≫ SSet.const QHL.pt := congrArg _ (interval_unique _ _)
    _ = _ := SSet.comp_const _ _

theorem point_boundary : QHL.φ ≫ QHL.target.ι = (SSet.const QHL.pt : B ⟶ K) :=
  SSet.const_comp _ _

def descend (f : QHL.R) : sphereObject ⟶ K :=
  pushout.desc f.map (SSet.const QHL.pt) (by rw [f.comm,point_boundary,SSet.comp_const])

def restrictDisk (f : sphereObject ⟶ K) : QHL.R where
  map := disk ≫ f
  comm := by
    rw [← Category.assoc, pushout.condition,Category.assoc,point_constant (pole ≫ f),SSet.comp_const,point_boundary]

theorem roundtrip (f : QHL.R) : restrictDisk (descend f) = f := by
  apply SSet.RelativeMorphism.ext
  exact pushout.inl_desc _ _ _

/-- An *unrestricted* cylinder homotopy on the quotient sphere yields a
boundary-fixed homotopy between its two disk restrictions. -/
def restrictHom {f g : sphereObject ⟶ K} (H : SSet.Homotopy f g) :
    SSet.RelativeMorphism.Homotopy (restrictDisk f) (restrictDisk g) where
  h := disk ▷ I ≫ H.h
  h₀ := by rw [SSet.ι₀_comp_assoc,SSet.Homotopy.h₀]; rfl
  h₁ := by rw [SSet.ι₁_comp_assoc,SSet.Homotopy.h₁]; rfl
  rel := by
    change inc ▷ I ≫ disk ▷ I ≫ H.h = fst B I ≫ QHL.φ ≫ QHL.target.ι
    rw [← comp_whiskerRight_assoc,pushout.condition,comp_whiskerRight_assoc,point_cylinder_constant (pole ▷ I ≫ H.h),
      point_boundary,SSet.comp_const,SSet.comp_const]

abbrev AbsoluteClass (Y : SSet.{0}) := SSet.RelativeMorphism.HomotopyClass (⊥ : sphereObject.Subcomplex) (⊥ : Y.Subcomplex)
  (SSet.Subcomplex.isInitialBot.to _)
abbrev cl {Y : SSet.{0}} (f : sphereObject ⟶ Y) : AbsoluteClass Y :=
  (SSet.RelativeMorphism.botEquiv.symm f).homotopyClass
def invariant : AbsoluteClass K → ℤ :=
  Quot.lift (fun f => QHL.invariant (restrictDisk f.map)) (fun f g ⟨H⟩ =>
    QHL.homotopy_invariant (restrictHom (f:=f.map) (g:=g.map) H))
theorem absolute_distinct : cl (descend QHL.gen) ≠ cl (descend QHL.trivial) := by
  intro h
  have e := congrArg invariant h
  change QHL.invariant (restrictDisk (descend QHL.gen)) = QHL.invariant (restrictDisk (descend QHL.trivial)) at e
  rw [roundtrip,roundtrip] at e
  change (1 : ℤ) = 0 at e
  omega

def mapClass {Y Z : SSet.{0}} (u : Y ⟶ Z) : AbsoluteClass Y → AbsoluteClass Z :=
  Quot.lift (fun f => cl (f.map ≫ u)) (fun f g ⟨H⟩ => by
    apply Quot.sound
    refine ⟨{h := H.h ≫ u, h₀ := ?_, h₁ := ?_, rel := ?_}⟩
    · rw [← Category.assoc,H.h₀]; rfl
    · rw [← Category.assoc,H.h₁]; rfl
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
      rintro ⟨x,_⟩; exact x.property.elim)
theorem class_cancel {Y Z : SSet.{0}} (u : Y ⟶ Z) {f g : sphereObject ⟶ Y} (h : cl f = cl g) :
    cl (f ≫ u) = cl (g ≫ u) := congrArg (mapClass u) h

/-- The walking-arrow test separates two *absolute* homotopy classes of maps
out of the quotient 2-sphere before and after precisely the same evaluation.
No classification of all homotopy groups of the coefficient is asserted. -/
theorem detected_on_sphere : ∃ f g : sphereObject ⟶ QHN.A, cl f ≠ cl g ∧
    cl (f ≫ QHN.ev) ≠ cl (g ≫ QHN.ev) := by
  obtain ⟨s,_H,hs,_,_,_⟩ := Pointed.fatEvaluation_coherent QHO.walking_css QHM.p QHM.left QHM.a
  let f := descend QHL.gen ≫ QHM.i ≫ s
  let g := descend QHL.trivial ≫ QHM.i ≫ s
  have back (t : sphereObject ⟶ K) : ((t ≫ QHM.i ≫ s) ≫ QHN.ev) ≫ QHM.r = t := by
    simp only [Category.assoc,show s ≫ QHN.ev ≫ QHM.r = QHM.r by rw [← Category.assoc,hs,Category.id_comp],
      QHM.retr,Category.comp_id]
  have detect : cl (f ≫ QHN.ev) ≠ cl (g ≫ QHN.ev) := by
    intro h; have e := class_cancel QHM.r h
    dsimp only [f,g] at e; rw [back,back] at e; exact absolute_distinct e
  exact ⟨f,g,fun h => detect (class_cancel _ h),detect⟩

open MonoidalClosed

abbrev mapping (Y : SSet.{0}) := (ihom sphereObject).obj Y
abbrev pad : sphereObject ⟶ sphereObject ⊗ pt := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
def asMap {Y : SSet.{0}} (x : (mapping Y) _⦋0⦌) : sphereObject ⟶ Y :=
  pad ≫ uncurry (SSet.yonedaEquiv.symm x)
def asVertex {Y : SSet.{0}} (g : sphereObject ⟶ Y) : (mapping Y) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst sphereObject pt ≫ g))
theorem asMap_vertex {Y : SSet.{0}} (g : sphereObject ⟶ Y) : asMap (asVertex g) = g := by
  rw [asMap,asVertex,Equiv.symm_apply_apply,uncurry_curry,← Category.assoc,lift_fst,Category.id_comp]

private theorem wh0 : sphereObject ◁ SSet.stdSimplex.δ (1 : Fin 2) = fst sphereObject pt ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.stdSimplex.δ_one_eq_const,SSet.comp_const]
private theorem wh1 : sphereObject ◁ SSet.stdSimplex.δ (0 : Fin 2) = fst sphereObject pt ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.stdSimplex.δ_zero_eq_const,SSet.comp_const]

def edgeHom {Y : SSet.{0}} {x y : (mapping Y) _⦋0⦌} (e : (mapping Y).Edge x y) : SSet.Homotopy (asMap x) (asMap y) where
  h := uncurry (SSet.yonedaEquiv.symm e.edge)
  h₀ := by
    apply Eq.trans _ (congrArg asMap e.src_eq)
    change _ = pad ≫ uncurry (SSet.yonedaEquiv.symm ((mapping Y).δ 1 e.edge))
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm,uncurry_natural_left,wh0,
      Category.assoc,← Category.assoc pad,lift_fst,Category.id_comp]
  h₁ := by
    apply Eq.trans _ (congrArg asMap e.tgt_eq)
    change _ = pad ≫ uncurry (SSet.yonedaEquiv.symm ((mapping Y).δ 0 e.edge))
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm,uncurry_natural_left,wh1,
      Category.assoc,← Category.assoc pad,lift_fst,Category.id_comp]
  rel := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨q,_⟩; exact q.property.elim

def componentClass {Y : SSet.{0}} : SSet.π₀ (mapping Y) → AbsoluteClass Y :=
  SSet.π₀.lift (fun x => cl (asMap x)) (fun _ _ e => Quot.sound ⟨edgeHom e⟩)

theorem distinct_components {Y : SSet.{0}} {f g : sphereObject ⟶ Y} (h : cl f ≠ cl g) :
    SSet.π₀.mk (asVertex f) ≠ SSet.π₀.mk (asVertex g) := by
  intro e; have q := congrArg componentClass e
  change cl (asMap (asVertex f)) = cl (asMap (asVertex g)) at q
  rw [asMap_vertex,asMap_vertex] at q; exact h q

theorem asVertex_post {Y Z : SSet.{0}} (f : sphereObject ⟶ Y) (u : Y ⟶ Z) :
    ((ihom sphereObject).map u).app _ (asVertex f) = asVertex (f ≫ u) := by
  rw [asVertex,asVertex,← SSet.yonedaEquiv_comp,← curry_natural_right,Category.assoc]

/-- On genuine Mathlib π₀ of the *unbased mapping spaces* from the simplicial
2-sphere, the named evaluation carries two different components to different
components. The identity of 0- and 1-skeleton data is thus not exhaustive. -/
theorem detected_components : ∃ c d : SSet.π₀ (mapping QHN.A), c ≠ d ∧
    SSet.mapπ₀ ((ihom sphereObject).map QHN.ev) c ≠ SSet.mapπ₀ ((ihom sphereObject).map QHN.ev) d := by
  obtain ⟨f,g,h,k⟩ := detected_on_sphere
  refine ⟨SSet.π₀.mk (asVertex f),SSet.π₀.mk (asVertex g),distinct_components h,?_⟩
  rw [SSet.mapπ₀_mk,SSet.mapπ₀_mk,asVertex_post,asVertex_post]; exact distinct_components k

end
end NativeYoneda.Sphere.Absolute
#print axioms NativeYoneda.Sphere.Absolute.restrictHom
#print axioms NativeYoneda.Sphere.Absolute.absolute_distinct
#print axioms NativeYoneda.Sphere.Absolute.detected_on_sphere

#print axioms NativeYoneda.Sphere.Absolute.detected_components
