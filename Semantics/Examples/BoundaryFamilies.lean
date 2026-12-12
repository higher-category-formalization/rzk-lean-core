import Semantics.BoundaryValidity
import RzkCore.Restriction

/-!
# A model of typed boundary displays with finite classifiers

A family is a predicate on natural numbers, varying in the base. A small
family at level i has support below w(i), where w(0) = 2 and w(i+1) = 2^w(i).
The universe of all its subsets uses the corresponding bit vectors. Inclusions
and forgetting preserve the actual numeral. This gives closure under the
specified boundaries, without a claim of closure under dependent products
or of fibrancy in a bisimplicial model.
-/

namespace Semantics.Examples.BoundaryFamilies

open RzkCore

abbrev Family (Γ : Type) := Γ → Nat → Prop
abbrev Total {Γ : Type} (A : Family Γ) := {p : Γ × Nat // A p.1 p.2}

def families : SplitComprehensionCat where
  Ctx := Type
  Subst Γ Δ := Γ → Δ
  idSubst _ x := x
  compSubst τ σ x := τ (σ x)
  comp_id _ := rfl
  id_comp _ := rfl
  comp_assoc _ _ _ := rfl
  Ty := Family
  TyHom A B := ∀ x, {i : Nat // A x i} → {i : Nat // B x i}
  idTyHom _ _ a := a
  compTyHom g f x a := g x (f x a)
  reindexTy σ A x := A (σ x)
  reindexTy_id _ := rfl
  reindexTy_comp _ _ _ := rfl
  ext _ A := Total A
  proj _ p := p.val.1

/-- The legacy shape-only operation is unused. Typed restrictions below
depend on both the face and the chosen section. -/
def model : CCTTWithShapes where
  toSplitComprehensionCat := families
  Shape Γ := Γ → Prop
  Restrict A _ := A
  restrictForget A _ := families.idTyHom A
  reindexShape σ φ x := φ (σ x)
  reindexRestrict _ _ _ := rfl

private def square {Γ Δ : Type} (σ : Δ → Γ) (A : Family Γ) :
    ComprehensionSquare families σ A where
  map x := ⟨(σ x.val.1, x.val.2), x.property⟩
  commutes := rfl
  lift δ f h := ⟨fun t => ⟨(δ t, (f t).val.2), by
    change A (σ (δ t)) _
    rw [← show (f t).val.1 = σ (δ t) from congrFun h t]
    exact (f t).property⟩, rfl, by
      funext t
      exact Subtype.ext (Prod.ext (congrFun h t).symm rfl)⟩
  lift_unique δ f _ g hproj hmap := by
    funext t
    exact Subtype.ext (Prod.ext (congrFun hproj t)
      (congrArg (fun z : Total A => z.val.2) (congrFun hmap t)))

def P : Comprehension families where
  square := square
  square_id _ := rfl
  square_comp _ _ _ := rfl
  typeMap f x :=
    let y := f x.val.1 ⟨x.val.2, x.property⟩
    ⟨(x.val.1, y.val), y.property⟩
  typeMap_proj _ := rfl
  typeMap_id _ := rfl
  typeMap_comp _ _ := rfl

def V : SectionValues P where
  Value Γ := Γ → Nat
  pull σ a x := a (σ x)
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  encode a x := (a.val x).val.2
  faithful := by
    intro Γ A a b h
    apply Subtype.ext
    funext x
    exact Subtype.ext (Prod.ext ((congrFun a.property x).trans (congrFun b.property x).symm)
      (congrFun h x))
  natural := by intros; rfl

variable {Γ Δ : Type} {A : Family Γ}

def sectionOf (f : Γ → Nat) (h : ∀ x, A x (f x)) : Section families A :=
  ⟨fun x => ⟨(x, f x), h x⟩, rfl⟩

theorem member (a : Section families A) (x : Γ) : A x (V.encode a x) := by
  have h := (a.val x).property
  change A (a.val x).val.1 (V.encode a x) at h
  rw [show (a.val x).val.1 = x from congrFun a.property x] at h
  exact h

/-! ## Representation and strict base change -/

variable {φ : Γ → Prop}

def face (φ : Γ → Prop) : model.FaceContext (Γ := Γ) φ where
  domain := Subtype φ
  inclusion := Subtype.val
  cancel h := by
    funext x
    exact Subtype.ext (congrFun h x)

/-- Use the inverse image of the actual inclusion, with its specified
value. This works for any supplied mono, including noncanonical choices. -/
def restrict (b : SpecifiedBoundary model (Γ := Γ) A φ) : Family Γ :=
  fun x n => A x n ∧ ∀ z, b.face.inclusion z = x → n = V.encode b.value z

def display (b : SpecifiedBoundary model (Γ := Γ) A φ) : b.Display V where
  form := restrict b
  forget _ n := ⟨n.val, n.property.1⟩
  transparent := rfl
  boundary := by
    intro Ω u v e
    funext t
    exact (u t).property.2 (v t) (congrFun e t).symm
  factor := by
    intro Ω σ x h
    have hmem (t : Ω) : restrict b (σ t) (V.encode x t) := by
      refine ⟨member x t, ?_⟩
      intro z hz
      exact congrFun (h (fun _ : Unit => t) (fun _ => z) (funext fun _ => hz.symm)) ()
    refine ⟨fun t => ⟨(σ t, V.encode x t), hmem t⟩, rfl, ?_⟩
    funext t
    exact Subtype.ext (Prod.ext
      (congrArg σ (show (x.val t).val.1 = t from congrFun x.property t).symm) rfl)

private theorem represents_point (A : Family Γ) (x : Γ) (n : Nat) :
    V.Represents A (fun _ : Unit => x) (fun _ => n) ↔ A x n := by
  constructor
  · rintro ⟨a, h⟩
    rw [← show V.encode a () = n from congrFun h ()]
    exact member a ()
  · intro h
    exact ⟨sectionOf _ (fun _ => h), rfl⟩

/-- For these particular types the predicate is *determined* by testing at
points. This additional fact upgrades the general comparison to equality. -/
theorem restrict_pull (b : SpecifiedBoundary model (Γ := Γ) A φ)
    {σ : Δ → Γ} (c : b.Change σ) :
    restrict (b.pull P c) = families.reindexTy σ (restrict b) := by
  funext x n
  apply propext
  exact (represents_point (restrict (b.pull P c)) x n).symm.trans
    (((display b).represents_pull c (display _) (fun _ : Unit => x) (fun _ => n)).trans
      (represents_point (families.reindexTy σ (restrict b)) x n))

def changeFace (b : SpecifiedBoundary model (Γ := Γ) A φ)
    (e : b.face = face φ) (σ : Δ → Γ) : b.Change σ := by
  rcases b with ⟨f, a⟩
  change f = face φ at e
  subst f
  exact {
    face := face (fun x => φ (σ x))
    map := fun z => ⟨σ z.val, z.property⟩
    square := rfl
    lift := by
      intro Ω u v h
      have eq (x : Ω) : σ (u x) = (v x).val := congrFun h x
      refine ⟨fun x => ⟨u x, show φ (σ (u x)) by rw [eq]; exact (v x).property⟩, rfl, ?_⟩
      funext x
      exact Subtype.ext (eq x)
  }

/-! ## Finite support and decoded universes -/

def width : Nat → Nat
  | 0 => 2
  | i + 1 => 2 ^ width i

theorem width_mono {i j : Nat} (h : i ≤ j) : width i ≤ width j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

open Classical in
/-- Code a subset of the first n natural numbers. -/
noncomputable def bits : Nat → (Nat → Prop) → Nat
  | 0, _ => 0
  | k + 1, p => bits k p ||| (if p k then 2 ^ k else 0)

theorem bits_test (n : Nat) (p : Nat → Prop) (i : Nat) :
    (bits n p).testBit i = true ↔ i < n ∧ p i := by
  induction n with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases e : i = k
    · subst i
      by_cases h : p k <;> simp [h]
    · have d : i < k + 1 ↔ i < k := by omega
      by_cases h : p k <;> simp [h, Ne.symm e, d]

theorem bits_bound (n : Nat) (p : Nat → Prop) : bits n p < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  exact Bool.eq_false_iff.mpr (fun h => Nat.not_lt_of_ge hi ((bits_test n p i).mp h).1)

def bounded (i : Nat) (A : Family Γ) : Prop := ∀ x n, A x n → n < width i

def codes (i : Nat) (Γ : Type) : Family Γ := fun _ n => n < width (i+1)

def stack (height : Nat) : StableUniverseStack model height where
  stack :=
    { univCode := fun {Γ} i => codes i.val Γ
      liftCode := fun h _ n => ⟨n.val, Nat.lt_of_lt_of_le n.property
        (width_mono (Nat.succ_le_succ h))⟩ }
  reindexType _ _ := rfl

variable {height : Nat}

def decode (i : Fin height) (a : (stack height).Code Γ i) : Family Γ :=
  fun x n => (V.encode a x).testBit n = true

theorem decode_small (i : Fin height) (a : (stack height).Code Γ i) : bounded i.val (decode i a) := by
  intro x n h
  have hn := Nat.ge_two_pow_of_testBit h
  have bound : V.encode a x < 2 ^ width i.val := member a x
  exact Nat.lt_of_not_ge fun e => Nat.not_lt_of_ge
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) e) hn) bound

noncomputable def classify (i : Fin height) (A : Family Γ) : (stack height).Code Γ i :=
  sectionOf (fun x => bits (width i.val) (A x)) (fun _ => bits_bound _ _)

theorem decode_classify (i : Fin height) (h : bounded i.val A) :
    decode i (classify i A) = A := by
  funext x n
  apply propext
  exact (bits_test _ (A x) n).trans ⟨And.right, fun a => ⟨h x n a, a⟩⟩

noncomputable def decoded (height : Nat) : DecodedUniverses model P height where
  universes := stack height
  Small i A := bounded i.val A
  decode := decode
  decodeSmall := decode_small
  classify i A _ := classify i A
  decode_classify i _ h := decode_classify i h
  lowerCode i j _ := classify j (codes i.val _)
  decode_lowerCode i j h := decode_classify j (fun _ _ hn =>
    Nat.lt_of_lt_of_le hn (width_mono h))
  reindex_lowerCode _ _ _ _ := rfl
  lift_id _ _ := rfl
  lift_comp _ _ _ := rfl
  decode_lift _ _ := rfl
  decode_reindex _ _ _ := rfl
  reindex_lift := by intros; rfl

theorem restriction_small (b : SpecifiedBoundary model (Γ := Γ) A φ) (h : Nat) :
    (display b).Small (decoded h) :=
  fun _ small x n hx => small x n hx.1

/-- Only this particular coding has been proved injective. Abstract decoded
universes may have several codes for the same type. -/
theorem decode_injective {i : Fin height} {a b : (stack height).Code Γ i}
    (e : decode i a = decode i b) : a = b := by
  apply V.faithful
  funext x
  apply Nat.eq_of_testBit_eq
  intro n
  have h : (V.encode a x).testBit n = true ↔ (V.encode b x).testBit n = true :=
    Iff.of_eq (congrFun (congrFun e x) n)
  exact Bool.eq_iff_iff.mpr h

/-- The actual code agrees, including for names of lower universes.
The smallness premise prevents truncating a family at the lower width. -/
theorem lift_classify {i j : Fin height} (le : i.val ≤ j.val) (h : bounded i.val A) :
    (stack height).liftCode P le (classify i A) = classify j A := by
  apply decode_injective
  have g : bounded j.val A := fun x n hx => Nat.lt_of_lt_of_le (h x n hx) (width_mono le)
  change decode i (classify i A) = _
  rw [decode_classify i h, decode_classify j g]

theorem classify_restrict_pull (b : SpecifiedBoundary model (Γ := Γ) A φ)
    {σ : Δ → Γ} (c : b.Change σ) (i : Fin height) :
    (stack height).reindexCode P σ (classify i (restrict b)) =
      classify i (restrict (b.pull P c)) := by
  rw [restrict_pull b c]
  rfl

/-! ## The same face with two different sections -/

private def two : Family Bool := fun _ n => n < 2
private def atTrue : Bool → Prop := fun x => x = true

private def prescribed (φ : Bool → Prop) (k : Fin 2) :
    SpecifiedBoundary model (Γ := Bool) two φ where
  face := face φ
  value := sectionOf (fun _ => k.val) (fun _ => k.isLt)

theorem agrees_at (φ : Bool → Prop) (k : Fin 2) (x : Bool) (n : Nat) :
    restrict (prescribed φ k) x n ↔ n < 2 ∧ (φ x → n = k.val) := by
  constructor
  · exact fun h => ⟨h.1, fun hx => h.2 ⟨x, hx⟩ rfl⟩
  · rintro ⟨h, e⟩
    refine ⟨h, ?_⟩
    intro z hz
    subst x
    exact e z.property

/-- The tests use the maps in both directions and a shared boundary
on the intersection. -/
theorem face_congr (φ ψ : Bool → Prop) (h : ∀ x, φ x ↔ ψ x) (k : Fin 2) :
    restrict (prescribed φ k) = restrict (prescribed ψ k) := by
  let b := prescribed φ k
  let d := prescribed ψ k
  let i : b.face.domain → d.face.domain := fun z => ⟨z.val, (h _).mp z.property⟩
  let j : d.face.domain → b.face.domain := fun z => ⟨z.val, (h _).mpr z.property⟩
  let c := changeFace b rfl d.face.inclusion
  have meet : P.reindex c.face.inclusion d.value = (b.pull P c).value := by
    apply V.faithful
    rfl
  funext x n
  apply propext
  exact (represents_point (restrict b) x n).symm.trans
    (((display b).represents_congr (display d) i j rfl rfl c meet
      (fun _ : Unit => x) (fun _ => n)).trans (represents_point (restrict d) x n))

example : ¬ bounded 0 (codes 0 Unit) := by
  intro h
  exact Nat.lt_irrefl 2 (h () 2 (by decide : 2 < 4))

theorem distinct : restrict (prescribed atTrue 0) ≠ restrict (prescribed atTrue 1) := by
  intro e
  have h : restrict (prescribed atTrue 0) true 0 :=
    (agrees_at _ _ _ _).mpr ⟨by decide, fun _ => rfl⟩
  rw [e, agrees_at] at h
  exact Nat.zero_ne_one (h.2 rfl)

example : restrict (prescribed atTrue 0) false 1 :=
  (agrees_at _ _ _ _).mpr ⟨by decide, fun h => (Bool.false_ne_true h).elim⟩

example : restrict (prescribed (fun _ => False) 1) = two := by
  funext x n
  apply propext
  simp [agrees_at, two]

example (k : Fin 2) (x : Bool) (n : Nat) :
    restrict (prescribed (fun _ => True) k) x n ↔ n = k.val := by
  rw [agrees_at]
  exact ⟨fun h => h.2 trivial, fun h => ⟨h.symm ▸ k.isLt, fun _ => h⟩⟩

theorem proper_becomes_total (k : Fin 2) (n : Nat) :
    let b := prescribed atTrue k
    let c := changeFace b rfl (fun _ : Unit => true)
    restrict (b.pull P c) () n ↔ n = k.val := by
  dsimp only
  rw [restrict_pull]
  change restrict _ true n ↔ _
  rw [agrees_at]
  exact ⟨fun h => h.2 rfl, fun h => ⟨h.symm ▸ k.isLt, fun _ => h⟩⟩

private def varying : Section families two :=
  sectionOf (fun x => if x then 1 else 0) (by intro x; unfold two; cases x <;> decide)

example : ∃ y, P.mapSection (display (prescribed atTrue 1)).forget y = varying := by
  apply ((display _).section_iff _).mpr
  apply V.faithful
  funext x
  change (if x.val then (1 : Nat) else 0) = 1
  rw [show x.val = true from x.property]
  rfl

example : ¬ ∃ y, P.mapSection (display (prescribed atTrue 0)).forget y = varying := by
  intro h
  have e := ((display _).section_iff _).mp h
  exact Nat.one_ne_zero (congrFun (congrArg (fun x => V.encode x) e) ⟨true, rfl⟩)

/-! ## A concrete raw formation, introduction and face computation

Use U₀ as the ambient type and the code for Unit as the prescribed term.
The face is total. The actual display has one allowed value in a four-code
universe. This interpreter only handles the expressions of this test.
-/

namespace Local

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def ctx : Context := ⟨[], [], []⟩
private def on : Context := ctx.withFace .top
private def U : Expr := .univ .zero
private def R : Expr := .restrict U .top .unitType
private def incl : Expr := .lam R (.var 0)
private def result : Expr := .coerce incl U .unitType

private theorem ambient : Derivable limits (.isType ctx U (.succ .zero)) :=
  .typeForm (.boundedContext rfl .nil) ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)

private theorem body (c : Context) (h : Derivable limits (.isContext c)) :
    Derivable limits (.hasType c .unitType U) :=
  .memberOfType (.unitForm h ⟨trivial, by decide⟩)

private theorem raw : Derivable limits (.hasType ctx .unitType R) :=
  .restrictSelf ambient (body _ (.boundedContext rfl .nil)) rfl

theorem boundaryDerived : Derivable limits (.convTerm ctx result .unitType U) :=
  .restrictBoundary ambient (body on (.boundedContext rfl .nil)) raw .topIntro

private def total (Γ : Type) :
    SpecifiedBoundary model (Γ := Γ) (codes 0 Γ) (fun _ => True) where
  face := face (fun _ => True)
  value := sectionOf (fun _ => 1) (fun _ => (by decide : 1 < 4))

private def G : InterpretedContext families := ⟨Unit, .base _⟩
private def H : InterpretedContext families := ⟨(total Unit).face.domain, .base _⟩

private noncomputable def base : PartialInterpretation model limits where
  comprehension := P
  universes := decoded 2
  values := V
  interpCtx c := if c = ctx then some G else if c = on then some H else none
  interpType _ T e := if e = U then some (codes 0 T.1)
    else if e = R then some (restrict (total T.1))
    else if e = .unitType then some (fun _ n => n = 0)
    else none
  interpOtherTerm _ _ _ _ := none
  interpCoercion _ _ X Y e := by
    classical
    exact if h : e = incl ∧ ∀ x n, X x n → Y x n then
      some (fun x n => ⟨n.val, h.2 x _ n.property⟩) else none

private def eval : base.OtherValues := fun _ _ e =>
  if e = .unitType ∨ e = result then some (fun _ => 1) else none

private noncomputable def I := base.withEvaluator eval

private theorem ready : I.ContextReady ctx G := ⟨rfl, .boundedContext rfl .nil, rfl⟩
private theorem readyFace : I.ContextReady on H := ⟨rfl, .boundedContext rfl .nil, rfl⟩

private theorem formed : I.Formed ctx G U (.succ .zero) (codes 0 G.1) :=
  ⟨ready, rfl, trivial, ⟨1, by decide⟩, rfl, fun _ _ h => h⟩

private def unitCode : Section families (codes 0 Unit) :=
  sectionOf (fun _ => 1) (fun _ => (by decide : 1 < 4))

private theorem unitTyped : I.Typed ctx G .unitType U unitCode :=
  ⟨ready, rfl, ((base.evaluates_withEvaluator eval ctx G .unitType).factor _).mpr rfl⟩

private theorem boundaryTyped : I.Typed on H .unitType U (total Unit).value :=
  ⟨readyFace, rfl, ((base.evaluates_withEvaluator eval on H .unitType).factor _).mpr rfl⟩

private theorem restricted : I.Formed ctx G R (.succ .zero) (restrict (total Unit)) :=
  (display (total Unit)).formation (I := I) (G := G) (φ := .top) (a := .unitType)
    (tel := H.2) (restriction_small _ 2) formed boundaryTyped (fun _ => rfl)

example : I.Valid (.isType ctx R (.succ .zero)) := restricted.valid

theorem forgettingValid : I.Valid (.subType ctx R U incl) := by
  apply (display (total Unit)).forgetting (I := I) (G := G) (φ := .top) (a := .unitType)
    formed restricted.type
  change base.interpCoercion ctx G (restrict (total Unit)) (codes 0 Unit) incl = _
  have h : incl = incl ∧ ∀ x n, restrict (total Unit) x n → codes 0 Unit x n :=
    ⟨rfl, fun _ _ hx => hx.1⟩
  unfold base
  dsimp only
  split
  · rfl
  next negative => exact (negative h).elim

private theorem introduced :
    ∃ y : Section families (restrict (total Unit)), I.Typed ctx G .unitType R y ∧
      P.mapSection (display (total Unit)).forget y = unitCode :=
  (display (total Unit)).introduction (I := I) (G := G) (φ := .top)
    (a := .unitType) (tel := H.2) restricted.type boundaryTyped unitTyped
    (base.evaluates_withEvaluator eval ctx G .unitType)
    (base.evaluates_withEvaluator eval on H .unitType)
    (boundaryTyped.equality boundaryTyped rfl)

theorem restrictedValid : I.Valid (.hasType ctx .unitType R) := by
  obtain ⟨_, ht, _⟩ := introduced
  exact ht.valid

theorem boundaryValid : I.Valid (.convTerm ctx result .unitType U) := by
  obtain ⟨y, ht, _⟩ := introduced
  apply (display (total Unit)).boundaryConversion (I := I) (G := G) (φ := .top)
    (a := .unitType) (tel := H.2) formed boundaryTyped ht
    (fun u => ⟨u, trivial⟩) rfl
    (base.evaluates_withEvaluator eval ctx G .unitType)
    (base.evaluates_withEvaluator eval on H .unitType)
  intro z hz
  have h := ((base.evaluates_withEvaluator eval ctx G .unitType).factor z).mp hz
  exact ((base.evaluates_withEvaluator eval ctx G result).factor (P.mapSection
    (display (total Unit)).forget z)).mpr
      (h.trans (congrArg some ((display (total Unit)).preserves z).symm))

end Local

end Semantics.Examples.BoundaryFamilies
