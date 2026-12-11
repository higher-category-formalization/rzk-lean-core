import Semantics.Restriction

/-!
# Guarded dependent products of bisimplicial displays

The domain of a guarded product is the actual guarded context over the
base. A product element assigns a value to every argument after every
simplicial restriction, naturally in both simplicial directions.
-/

namespace Semantics.RestrictionModel

open RzkCore ShapeContexts

universe u

variable {Γ X Z : BisimplicialSet.{u}}

/-- A family of values over the restrictions of a base simplex. The projection
of the guarded context is `J.proj`, and `A` is the family on that context. -/
structure ShapeFamily (J : Display Γ) (A : Display J.total)
    {p q : SimplexObj} (x : Γ.obj p q) where
  app : ∀ {p' q'} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (a : J.total.obj p' q'), J.proj.app p' q' a = Γ.map f g x → A.total.obj p' q'
  over : ∀ {p' q'} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (a : J.total.obj p' q') (h : J.proj.app p' q' a = Γ.map f g x),
    A.proj.app p' q' (app f g a h) = a
  naturality : ∀ {p' q' p'' q''} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (f' : SimplexHom p'' p') (g' : SimplexHom q'' q')
    (a : J.total.obj p' q') (h : J.proj.app p' q' a = Γ.map f g x)
    (h' : J.proj.app p'' q'' (J.total.map f' g' a) = Γ.map (f.comp f') (g.comp g') x),
    app (f.comp f') (g.comp g') (J.total.map f' g' a) h' = A.total.map f' g' (app f g a h)

variable {J : Display Γ} {A : Display J.total}

theorem ShapeFamily.ext {p q} {x : Γ.obj p q} {a b : ShapeFamily J A x}
    (h : ∀ p' q' f g t e, @ShapeFamily.app Γ J A p q x a p' q' f g t e =
      b.app f g t e) : a = b := by
  have he : @a.app = @b.app := by
    funext p' q' f g t e
    exact h p' q' f g t e
  cases a
  cases b
  cases he
  rfl

/-- Restriction precomposes the operators at which an argument can be supplied. -/
def ShapeFamily.map (laws : Γ.IsDiagram) {p q p' q'} {x : Γ.obj p q}
    (f : SimplexHom p' p) (g : SimplexHom q' q) (a : ShapeFamily J A x) :
    ShapeFamily J A (Γ.map f g x) where
  app f' g' y h := a.app (f.comp f') (g.comp g') y (h.trans (laws.map_comp f g f' g' x).symm)
  over f' g' y _ := a.over (f.comp f') (g.comp g') y _
  naturality f' g' f'' g'' y _ _ := a.naturality (f.comp f') (g.comp g') f'' g'' y _ _

private theorem ShapeFamily.total_ext {p q} {a b : Σ x : Γ.obj p q, ShapeFamily J A x}
    (e : a.1 = b.1)
    (h : ∀ p' q' (f : SimplexHom p' p) (g : SimplexHom q' q) (t : J.total.obj p' q')
      (ha : J.proj.app p' q' t = Γ.map f g a.1) (hb : J.proj.app p' q' t = Γ.map f g b.1),
      a.2.app f g t ha = b.2.app f g t hb) : a = b := by
  obtain ⟨x, a⟩ := a
  obtain ⟨y, b⟩ := b
  change x = y at e
  subst y
  exact congrArg (Sigma.mk x) (ShapeFamily.ext (fun p' q' f g t e => h p' q' f g t e e))

/-- The dependent product of `A` along the guarded projection `J.proj`. -/
def shapeProduct (laws : Γ.IsDiagram) (J : Display Γ) (A : Display J.total) : Display Γ where
  total.obj p q := Σ x : Γ.obj p q, ShapeFamily J A x
  total.map f g x := ⟨Γ.map f g x.1, x.2.map laws f g⟩
  laws.map_id x := ShapeFamily.total_ext (laws.map_id x.1) (fun _ _ _ _ _ _ _ => rfl)
  laws.map_comp f g f' g' x :=
    ShapeFamily.total_ext (laws.map_comp f g f' g' x.1) (fun _ _ _ _ _ _ _ => rfl)
  proj.app _ _ x := x.1
  proj.naturality _ _ _ := rfl

/-- A shape binder projects its guarded cube to the outer cube, forgetting the
bound variable. An ordinary context over the cube can pull back this display. -/
def guardedCube (D : DirectedInterval.{u}) (Ξ : CubeCtx) (I : Cube) (guard : Tope) :
    Display (cubeDiagram D Ξ) where
  total := (topeSubobject D (Ξ := I :: Ξ) guard).domain
  laws := (topeSubobject D guard).domain_laws (cubeDiagram_laws D (I :: Ξ))
  proj := (cubeSubstitution D (CubeSubst.weaken I Ξ)).comp (topeSubobject D guard).inclusion

namespace ShapeProduct

variable (laws : Γ.IsDiagram) {σ : BisimplicialHom X Γ} (xlaws : X.IsDiagram)

/-- The second projection of the actual pullback of the guarded context. -/
def argumentBase : BisimplicialHom (J.pullback σ xlaws).total J.total where
  app _ _ z := z.1.2
  naturality _ _ _ := rfl

/-- Changes of test context act on the first coordinate of this pullback. -/
def reindexArguments {τ : BisimplicialHom Z X} (zlaws : Z.IsDiagram) :
    BisimplicialHom (J.pullback (σ.comp τ) zlaws).total (J.pullback σ xlaws).total where
  app p q z := ⟨(τ.app p q z.1.1, z.1.2), z.2⟩
  naturality f g z := Subtype.ext (Prod.ext (τ.naturality f g z.1.1) rfl)

/-- An argument is a map into the guarded domain over the given base map. -/
def atArgument (t : BisimplicialHom X J.total)
    (h : ∀ p q x, J.proj.app p q (t.app p q x) = σ.app p q x) :
    BisimplicialHom X (J.pullback σ xlaws).total where
  app p q x := ⟨(x, t.app p q x), h p q x⟩
  naturality f g x := Subtype.ext (Prod.ext rfl (t.naturality f g x))

/-- Abstraction interprets a body over the guarded context. -/
def intro (body : DisplaySection A (argumentBase (J := J) (σ := σ) xlaws)) :
    DisplaySection (shapeProduct laws J A) σ where
  lift.app p q x := ⟨σ.app p q x, {
    app := fun f g t e => body.lift.app _ _ ⟨(X.map f g x, t), e.trans (σ.naturality f g x).symm⟩
    over := fun f g t e => body.over _ _ ⟨(X.map f g x, t), e.trans (σ.naturality f g x).symm⟩
    naturality := by
      intro p' q' p'' q'' f g f' g' t e e'
      let z : (J.pullback σ xlaws).total.obj p' q' :=
        ⟨(X.map f g x, t), e.trans (σ.naturality f g x).symm⟩
      let z' : (J.pullback σ xlaws).total.obj p'' q'' :=
        ⟨(X.map (f.comp f') (g.comp g') x, J.total.map f' g' t),
          e'.trans (σ.naturality (f.comp f') (g.comp g') x).symm⟩
      have hz : z' = (J.pullback σ xlaws).total.map f' g' z :=
        Subtype.ext (Prod.ext (xlaws.map_comp f g f' g' x) rfl)
      exact (congrArg (body.lift.app p'' q'') hz).trans (body.lift.naturality f' g' z) }⟩
  lift.naturality f g x := by
    apply ShapeFamily.total_ext (σ.naturality f g x)
    intro p q f' g' t e e'
    apply congrArg (body.lift.app p q)
    exact Subtype.ext (Prod.ext (xlaws.map_comp f g f' g' x).symm rfl)
  over _ _ _ := rfl

private theorem familyValue_congr {p q p' q'} {a b : Σ x : Γ.obj p q, ShapeFamily J A x}
    (e : a = b) (f : SimplexHom p' p) (g : SimplexHom q' q) (t : J.total.obj p' q')
    (ha : J.proj.app p' q' t = Γ.map f g a.1) (hb : J.proj.app p' q' t = Γ.map f g b.1) :
    a.2.app f g t ha = b.2.app f g t hb := by
  cases e
  rfl

private theorem identityArgument {p q} (b : DisplaySection (shapeProduct laws J A) σ)
    (z : (J.pullback σ xlaws).total.obj p q) :
    J.proj.app p q z.1.2 = Γ.map (SimplexHom.id p) (SimplexHom.id q) (b.lift.app p q z.1.1).1 :=
  z.2.trans ((b.over p q z.1.1).symm.trans (laws.map_id _).symm)

/-- Evaluation is the body on the actual guarded pullback of a test context. -/
def eval (b : DisplaySection (shapeProduct laws J A) σ) :
    DisplaySection A (argumentBase (J := J) (σ := σ) xlaws) where
  lift.app p q z :=
    (b.lift.app p q z.1.1).2.app (SimplexHom.id p) (SimplexHom.id q) z.1.2
      (identityArgument laws xlaws b z)
  lift.naturality {p p' q q'} f g z := by
    let z' := (J.pullback σ xlaws).total.map f g z
    let a := b.lift.app _ _ z.1.1
    let a' := b.lift.app _ _ z'.1.1
    have h : a' = ⟨Γ.map f g a.1, a.2.map laws f g⟩ := b.lift.naturality f g z.1.1
    have hz := identityArgument laws xlaws b z
    have hz' : J.proj.app p' q' z'.1.2 = Γ.map f g a.1 :=
      (J.proj.naturality f g z.1.2).trans
        (congrArg (Γ.map f g) (hz.trans (laws.map_id a.1)))
    exact (familyValue_congr h (SimplexHom.id p') (SimplexHom.id q') z'.1.2
      (identityArgument laws xlaws b z') (hz'.trans (laws.map_id _).symm)).trans
      (a.2.naturality (SimplexHom.id p) (SimplexHom.id q) f g z.1.2 hz hz')
  over p q z := (b.lift.app p q z.1.1).2.over (SimplexHom.id p) (SimplexHom.id q) z.1.2 _

/-- Guarded beta on the whole pullback, hence on any permitted argument. -/
theorem eval_intro (body : DisplaySection A (argumentBase (J := J) (σ := σ) xlaws)) :
    eval laws xlaws (intro laws xlaws body) = body := by
  apply DisplaySection.ext
  intro p q z
  apply congrArg (body.lift.app p q)
  exact Subtype.ext (Prod.ext (xlaws.map_id z.1.1) rfl)

/-- A function is determined by its evaluation on the guarded pullback. -/
theorem intro_eval (b : DisplaySection (shapeProduct laws J A) σ) :
    intro laws xlaws (eval laws xlaws b) = b := by
  apply DisplaySection.ext
  intro p q x
  apply ShapeFamily.total_ext (b.over p q x).symm
  intro p' q' f g t e e'
  let z : (J.pullback σ xlaws).total.obj p' q' :=
    ⟨(X.map f g x, t), e.trans (σ.naturality f g x).symm⟩
  change (b.lift.app p' q' z.1.1).2.app (SimplexHom.id p') (SimplexHom.id q') t
    (identityArgument laws xlaws b z) = (b.lift.app p q x).2.app f g t e'
  exact familyValue_congr (b.lift.naturality f g x) (SimplexHom.id p') (SimplexHom.id q')
    t (identityArgument laws xlaws b z) (e'.trans (laws.map_id _).symm)

/-- Guarded abstraction and application commute with any further test substitution.
The second argument coordinate stays fixed and the first reindexes naturally. -/
theorem intro_precompose {τ : BisimplicialHom Z X} (zlaws : Z.IsDiagram)
    (body : DisplaySection A (argumentBase (J := J) (σ := σ) xlaws)) :
    (intro laws xlaws body).precompose τ =
      intro laws zlaws (body.precompose (reindexArguments (J := J) xlaws zlaws)) := by
  apply DisplaySection.ext
  intro p q x
  refine ShapeFamily.total_ext ?_ ?_
  · rfl
  intro p' q' f g t e e'
  apply congrArg (body.lift.app p' q')
  exact Subtype.ext (Prod.ext (τ.naturality f g x).symm rfl)

theorem eval_precompose {τ : BisimplicialHom Z X} (zlaws : Z.IsDiagram)
    (b : DisplaySection (shapeProduct laws J A) σ) :
    (eval laws xlaws b).precompose (reindexArguments (J := J) (τ := τ) xlaws zlaws) =
      eval laws zlaws (b.precompose τ) := by
  apply DisplaySection.ext
  intros
  rfl

/-- Shape application at an argument which factors through the guarded context. -/
def applyAt (b : DisplaySection (shapeProduct laws J A) σ) (t : BisimplicialHom X J.total)
    (h : ∀ p q x, J.proj.app p q (t.app p q x) = σ.app p q x) : DisplaySection A t :=
  (eval laws xlaws b).precompose (atArgument xlaws t h)

theorem applyAt_intro (body : DisplaySection A (argumentBase (J := J) (σ := σ) xlaws))
    (t : BisimplicialHom X J.total) (h : ∀ p q x, J.proj.app p q (t.app p q x) = σ.app p q x) :
    applyAt laws xlaws (intro laws xlaws body) t h = body.precompose (atArgument xlaws t h) :=
  congrArg (fun b => b.precompose (atArgument xlaws t h)) (eval_intro laws xlaws body)

theorem applyAt_precompose {τ : BisimplicialHom Z X} (zlaws : Z.IsDiagram)
    (b : DisplaySection (shapeProduct laws J A) σ) (t : BisimplicialHom X J.total)
    (h : ∀ p q x, J.proj.app p q (t.app p q x) = σ.app p q x) :
    (applyAt laws xlaws b t h).precompose τ =
      applyAt laws zlaws (b.precompose τ) (t.comp τ) (fun p q z => h p q (τ.app p q z)) := by
  apply DisplaySection.ext
  intros
  rfl

section BaseChange

local notation "Jₓ" => J.pullback σ xlaws
local notation "Aₓ" => A.pullback (argumentBase (J := J) (σ := σ) xlaws) (Display.laws Jₓ)

private theorem pulledArgument_over {p q p' q'} {x : X.obj p q} {z : Γ.obj p q}
    (hz : z = σ.app p q x) (f : SimplexHom p' p) (g : SimplexHom q' q)
    (a : (Jₓ).total.obj p' q') (ha : a.1.1 = X.map f g x) :
    J.proj.app p' q' a.1.2 = Γ.map f g z :=
  a.2.trans ((congrArg (σ.app p' q') ha).trans ((σ.naturality f g x).trans
    (congrArg (Γ.map f g) hz.symm)))

private def pullFamily {p q} {x : X.obj p q} {z : Γ.obj p q}
    (b : ShapeFamily J A z) (hz : z = σ.app p q x) : ShapeFamily Jₓ Aₓ x where
  app f g a ha :=
    ⟨(a, b.app f g a.1.2 (pulledArgument_over xlaws hz f g a ha)), b.over f g a.1.2 _⟩
  over _ _ _ _ := rfl
  naturality f g f' g' a ha _ :=
    Subtype.ext (Prod.ext rfl (b.naturality f g f' g' a.1.2
      (pulledArgument_over xlaws hz f g a ha) _))

private def liftArgument {p q p' q'} {x : X.obj p q}
    (f : SimplexHom p' p) (g : SimplexHom q' q) (t : J.total.obj p' q')
    (ht : J.proj.app p' q' t = Γ.map f g (σ.app p q x)) : (Jₓ).total.obj p' q' :=
  ⟨(X.map f g x, t), ht.trans (σ.naturality f g x).symm⟩

private def pushFamily {p q} {x : X.obj p q} (b : ShapeFamily Jₓ Aₓ x) :
    ShapeFamily J A (σ.app p q x) where
  app f g t ht := (b.app f g (liftArgument xlaws f g t ht) rfl).1.2
  over f g t ht := by
    let a := liftArgument xlaws f g t ht
    exact (b.app f g a rfl).2.trans
      (congrArg (fun y : (Jₓ).total.obj _ _ => y.1.2) (b.over f g a rfl))
  naturality f g f' g' t ht ht' := by
    let a := liftArgument xlaws f g t ht
    let a' := liftArgument xlaws (f.comp f') (g.comp g') (J.total.map f' g' t) ht'
    have e : a' = (Jₓ).total.map f' g' a :=
      Subtype.ext (Prod.ext (xlaws.map_comp f g f' g' x) rfl)
    have hf := (congrArg (fun y : (Jₓ).total.obj _ _ => y.1.1) e).symm
    have he := b.naturality f g f' g' a rfl hf
    change (b.app (f.comp f') (g.comp g') a' rfl).1.2 = _
    let probes := {y : (Jₓ).total.obj _ _ // y.1.1 = X.map (f.comp f') (g.comp g') x}
    have e' : (⟨a', rfl⟩ : probes) = ⟨(Jₓ).total.map f' g' a, hf⟩ := Subtype.ext e
    exact (congrArg (fun y : probes => (b.app (f.comp f') (g.comp g') y.1 y.2).1.2) e').trans
      (congrArg (fun y : (Aₓ).total.obj _ _ => y.1.2) he)

/-- Pulling back the dependent product compares to taking the product of the
pulled-back family along the pulled-back guard. -/
def pullbackTo : BisimplicialHom ((shapeProduct laws J A).pullback σ xlaws).total
    (shapeProduct xlaws Jₓ Aₓ).total where
  app _ _ a := ⟨a.1.1, pullFamily xlaws a.1.2.2 a.2⟩
  naturality f g a := by
    refine ShapeFamily.total_ext ?_ ?_
    · rfl
    · intros
      rfl

def pullbackFrom : BisimplicialHom (shapeProduct xlaws Jₓ Aₓ).total
    ((shapeProduct laws J A).pullback σ xlaws).total where
  app p q a := ⟨(a.1, ⟨σ.app p q a.1, pushFamily xlaws a.2⟩), rfl⟩
  naturality f g a := by
    apply Subtype.ext
    refine Prod.ext rfl (ShapeFamily.total_ext (σ.naturality f g a.1) ?_)
    intro p q f' g' t hl hr
    let probes := { y : (Jₓ).total.obj p q // y.1.1 = X.map (f.comp f') (g.comp g') a.1 }
    have h : J.proj.app p q t = Γ.map (f.comp f') (g.comp g') (σ.app _ _ a.1) :=
      hr.trans (laws.map_comp f g f' g' _).symm
    let b : probes := ⟨liftArgument xlaws f' g' t hl, (xlaws.map_comp f g f' g' a.1).symm⟩
    let b' : probes := ⟨liftArgument xlaws (f.comp f') (g.comp g') t h, rfl⟩
    have e : b = b' := Subtype.ext (Subtype.ext (Prod.ext b.2 rfl))
    exact congrArg (fun y : probes => (a.2.app (f.comp f') (g.comp g') y.1 y.2).1.2) e

theorem pullbackTo_over : (shapeProduct xlaws Jₓ Aₓ).proj.comp (pullbackTo (A := A) laws xlaws) =
    ((shapeProduct laws J A).pullback σ xlaws).proj := rfl

theorem pullbackFrom_over : ((shapeProduct laws J A).pullback σ xlaws).proj.comp
    (pullbackFrom laws xlaws) = (shapeProduct xlaws Jₓ Aₓ).proj := rfl

theorem pullbackFrom_to : (pullbackFrom (J := J) (A := A) laws xlaws).comp (pullbackTo laws xlaws) =
    BisimplicialHom.id ((shapeProduct laws J A).pullback σ xlaws).total := by
  apply BisimplicialHom.ext
  intro p q a
  apply Subtype.ext
  exact Prod.ext rfl (ShapeFamily.total_ext a.2.symm (fun _ _ _ _ _ _ _ => rfl))

theorem pullbackTo_from : (pullbackTo (J := J) (A := A) laws xlaws).comp (pullbackFrom laws xlaws) =
    BisimplicialHom.id (shapeProduct xlaws Jₓ Aₓ).total := by
  apply BisimplicialHom.ext
  intro p q a
  refine ShapeFamily.total_ext ?_ ?_
  · rfl
  · intro p' q' f g y hy hy'
    have eq := a.2.over f g y hy'
    apply Subtype.ext
    refine Prod.ext eq.symm ?_
    let probes := { z : (Jₓ).total.obj p' q' // z.1.1 = X.map f g a.1 }
    let b : probes := ⟨liftArgument xlaws f g y.1.2 (pulledArgument_over xlaws rfl f g y hy), rfl⟩
    have e : b = ⟨y, hy'⟩ := Subtype.ext (Subtype.ext (Prod.ext hy.symm rfl))
    exact congrArg (fun z : probes => (a.2.app f g z.1 z.2).1.2) e

end BaseChange

end ShapeProduct

/-- The sorted term with an entailed instantiated guard factors through the
actual guarded cube. The source can include arbitrary ordinary parameters. -/
def guardedTerm (D : DirectedInterval.{u}) {Ξ : CubeCtx} {I : Cube} {arg : CubeTerm}
    {guard : Tope} (guardScope : guard.checkScope (I :: Ξ) = true) (sorted : CubeTyping Ξ arg I)
    {Φ : TopeCtx} (entailed : TopeEntails Ξ Φ (guard.subst (CubeSubst.single sorted)))
    (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain) :
    BisimplicialHom X (guardedCube D Ξ I guard).total := by
  let term := (cubeSubstitution D (CubeSubst.single sorted)).comp ((topeContext D Φ).inclusion.comp ρ)
  exact {
    app p q x := ⟨term.app p q x, (tope_pullback D (CubeSubst.single sorted) guardScope (ρ.app p q x).1).mpr
      (entails_sound D entailed (ρ.app p q x).1 (ρ.app p q x).2)⟩
    naturality f g x := Subtype.ext (term.naturality f g x) }

theorem guardedTerm_over (D : DirectedInterval.{u}) {Ξ : CubeCtx} {I : Cube} {arg : CubeTerm}
    {guard : Tope} (guardScope : guard.checkScope (I :: Ξ) = true) (sorted : CubeTyping Ξ arg I)
    {Φ : TopeCtx} (entailed : TopeEntails Ξ Φ (guard.subst (CubeSubst.single sorted)))
    (ρ : BisimplicialHom X (topeContext D (Ξ := Ξ) Φ).domain) (p q : Nat) (x : X.obj p q) :
    (guardedCube D Ξ I guard).proj.app p q ((guardedTerm D guardScope sorted entailed ρ).app p q x) =
      (ρ.app p q x).1 := by
  change reindex D (CubeSubst.weaken I Ξ) (reindex D (CubeSubst.single sorted) (ρ.app p q x).1) = _
  exact (reindex_comp D (CubeSubst.single sorted) (CubeSubst.weaken I Ξ) (ρ.app p q x).1).symm.trans
    (reindex_id D (ρ.app p q x).1)

end Semantics.RestrictionModel
