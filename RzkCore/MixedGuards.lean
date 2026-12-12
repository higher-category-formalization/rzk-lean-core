import RzkCore.LockedReplay

/-!
# Mixed lattice atoms in modal face checks

Interpret each lattice term at a Boolean row. For a comparison of terms
the result must hold at every row of the probe. In particular a join
inside one comparison does not yield a cover by the two comparisons.
Both operands must already be accessible at the requested stage before
we form the vertex predicate.
-/

namespace RzkCore.FullVerify.Mixed

open MixedInterval Modal

def bits : Model Bool where
  le p q := p = true → q = true
  bot := false
  top := true
  inf := Bool.and
  sup := Bool.or
  refl := by decide
  trans := by decide
  antisymm := by decide
  low := by decide
  high := by decide
  distinct := by decide
  infL := by decide
  infR := by decide
  glb := by decide
  supL := by decide
  supR := by decide
  lub := by decide
  dist := by decide
  directed _ := True
  zero := trivial
  one := trivial
  meet := by decide
  join := by decide
  total := by decide

/-- The result tests for the supplied bit. A zero test for a meet
and a one test for a join involve pointwise alternatives. -/
def test (k : Kind) (b : Bool) : Term → Guard
  | .var i => .atom k (.eq (.coord i false) (if b then .one else .zero))
  | .bot _ => if b then .bot else .top
  | .top _ => if b then .top else .bot
  | .incl t => test .two b t
  | .inf t u =>
    if b then .both (test k b t) (test k b u) else .either (test k b t) (test k b u)
  | .sup t u =>
    if b then .either (test k b t) (test k b u) else .both (test k b t) (test k b u)

theorem test_bit (k : Kind) (b : Bool) (t : Term) (v : Row) :
    (test k b t).bit v = (t.eval bits v == b) := by
  induction t generalizing k with
  | var i => cases b <;> rfl
  | bot | top => cases b <;> rfl
  | incl t ih => exact ih .two
  | inf t u a c =>
    cases b <;> simp only [test, Bool.false_eq_true, ↓reduceIte, Guard.bit, a, c]
    all_goals
      change _ = ((t.eval bits v && u.eval bits v) == _)
      cases t.eval bits v <;> cases u.eval bits v <;> rfl
  | sup t u a c =>
    cases b <;> simp only [test, Bool.false_eq_true, ↓reduceIte, Guard.bit, a, c]
    all_goals
      change _ = ((t.eval bits v || u.eval bits v) == _)
      cases t.eval bits v <;> cases u.eval bits v <;> rfl

abbrev Cubes := List (Mode × Kind)

def layer (cs : Cubes) : Layer Kind :=
  fun i => cs[i]?.map fun (m,k) => ⟨m, .id, k⟩

def visible (Ξ : Layer Kind) (k : Kind) : Term → Bool
  | .var i => decide (Layer.read Ξ i = some k)
  | .bot j | .top j => decide (j = k)
  | .incl t => decide (k = .aux) && visible Ξ .two t
  | .inf a b | .sup a b => visible Ξ k a && visible Ξ k b

theorem sorted {cs : Cubes} {m k t}
    (ok : visible (Layer.lock (layer cs) m) k t) : Typed (cs.map Prod.snd) k t := by
  induction t generalizing k with
  | var i =>
    apply Typed.var
    simp only [visible, Layer.read, Layer.lock, layer] at ok
    cases e : cs[i]? with
    | none => simp [e] at ok
    | some p =>
      obtain ⟨n,j⟩ := p
      simp [e, guard] at ok
      split at ok
      · simp_all
      · cases ok
  | bot => exact of_decide_eq_true ok ▸ .bot
  | top => exact of_decide_eq_true ok ▸ .top
  | incl _ ih =>
    simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.symm ▸ Typed.incl (ih ok.2)
  | inf _ _ a b => exact .inf (a (Bool.and_eq_true_iff.mp ok).1) (b (Bool.and_eq_true_iff.mp ok).2)
  | sup _ _ a b => exact .sup (a (Bool.and_eq_true_iff.mp ok).1) (b (Bool.and_eq_true_iff.mp ok).2)

/-- A comparison is vertex-determined. Cover is a separate judgment,
never an equality or a pointwise disjunction in this translation. -/
inductive AtomKind where
  | le | eq

structure Atom where
  kind : AtomKind
  sides : MixedInterval.Comparison

def Atom.pointwise (a : Atom) (v : Row) : Bool :=
  let x := a.sides.lhs.eval bits v
  let y := a.sides.rhs.eval bits v
  match a.kind with
  | .le => !x || y
  | .eq => x == y

def Atom.guard (a : Atom) : Guard :=
  let k := a.sides.kind
  let x := a.sides.lhs
  let y := a.sides.rhs
  let f := Guard.either (test k false x) (test k true y)
  let g := Guard.either (test k false y) (test k true x)
  .sharp (match a.kind with
    | .le => f
    | .eq => .both f g)

theorem Atom.holds (a : Atom) (V : List Row) :
    a.guard.holds V = V.all a.pointwise := by
  rcases a with ⟨k, ⟨j,x,y⟩⟩
  cases k <;> simp only [guard, Guard.holds]
  all_goals
    apply congrArg (List.all V)
    funext v
    simp only [Guard.bit, test_bit, pointwise]
    cases x.eval bits v <;> cases y.eval bits v <;> rfl

inductive Formula where
  | top | bot
  | atom (a : Atom)
  | both (p q : Formula)
  | either (p q : Formula)
  | sharp (p : Formula)

def Formula.guard : Formula → Guard
  | .top => .top
  | .bot => .bot
  | .atom a => a.guard
  | .both p q => .both p.guard q.guard
  | .either p q => .either p.guard q.guard
  | .sharp p => .sharp p.guard

def Formula.holds (V : List Row) : Formula → Bool
  | .top => true
  | .bot => false
  | .atom a => V.all a.pointwise
  | .both p q => p.holds V && q.holds V
  | .either p q => p.holds V || q.holds V
  | .sharp p => V.all fun v => p.holds [v]

theorem Formula.exact (p : Formula) (V : List Row) :
    p.guard.holds V = p.holds V := by
  induction p generalizing V with
  | top | bot => rfl
  | atom a => exact a.holds V
  | both a b x y | either a b x y => simp only [guard, Guard.holds, holds, x, y]
  | sharp p ih =>
    simp only [guard, Guard.holds, holds]
    apply congrArg (List.all V)
    funext v
    rw [← ih, Guard.singleton]

def Formula.access (Ξ : Layer Kind) : Formula → Bool
  | .top | .bot => true
  | .atom a => visible Ξ a.sides.kind a.sides.lhs && visible Ξ a.sides.kind a.sides.rhs
  | .both p q | .either p q => p.access Ξ && q.access Ξ
  | .sharp p => p.access (Layer.lock Ξ .sharp)

def Formula.typed (Γ : MixedInterval.Ctx) : Formula → Prop
  | .top | .bot => True
  | .atom a => a.sides.TypedBoth Γ
  | .both p q | .either p q => p.typed Γ ∧ q.typed Γ
  | .sharp p => p.typed Γ

theorem Formula.scoped {cs : Cubes} {m : Mode} {p : Formula}
    (ok : p.access (Layer.lock (layer cs) m)) : p.typed (cs.map Prod.snd) := by
  induction p generalizing m with
  | top | bot => trivial
  | atom a => exact ⟨sorted (Bool.and_eq_true_iff.mp ok).1, sorted (Bool.and_eq_true_iff.mp ok).2⟩
  | both _ _ l r | either _ _ l r =>
    exact ⟨l (Bool.and_eq_true_iff.mp ok).1, r (Bool.and_eq_true_iff.mp ok).2⟩
  | sharp _ ih =>
    rw [access, Layer.lock_comp] at ok
    exact ih ok

/-- A certified lattice inequality or equality supplies a pointwise
modal atom on every probe satisfying the named inequalities. The cover
case would require a uniform alternative and is deliberately absent. -/
def relation : AtomKind → Relation
  | .le => .le
  | .eq => .eq

theorem certified {Γ Φ} {a : Atom} {c : MixedInterval.Certificate}
    (ok : MixedInterval.verify Γ Φ a.sides (relation a.kind) c = true)
    {V : List Row} (prem : ∀ f ∈ Φ, (Atom.mk .le f).guard.holds V) :
    a.guard.holds V := by
  rw [a.holds, List.all_eq_true]
  intro v hv
  have sorted : bits.Sorted Γ v := fun _ _ => trivial
  have premises : ∀ f ∈ Φ, f.Le bits v := by
    intro f hf
    have j := prem f hf
    rw [Atom.holds, List.all_eq_true] at j
    have e := j v hv
    change (!f.lhs.eval bits v || f.rhs.eval bits v) = true at e
    change f.lhs.eval bits v = true → f.rhs.eval bits v = true
    intro h
    simpa [h] using e
  have valid := (MixedInterval.verify_sound.{0} ok).valid bits v sorted premises
  rcases a with ⟨k, q⟩
  cases k with
  | le =>
    change q.lhs.eval bits v = true → q.rhs.eval bits v = true at valid
    change (!q.lhs.eval bits v || q.rhs.eval bits v) = true
    cases e : q.lhs.eval bits v with
    | false => rfl
    | true => exact valid e
  | eq =>
    change q.lhs.eval bits v = q.rhs.eval bits v at valid
    exact beq_iff_eq.mpr valid

/-- A split with resolved lattice formulas, plus the certificates for
availability and coverage of their translations. The two branches use
structural agreement or a pair of explicit local equations. -/
structure Arm where
  face : Formula
  domain : Formula
  term : Tm
  available : Guard.Cert

def Arm.lower (a : Arm) : Cases.Arm := ⟨a.face.guard, a.domain.guard, a.term, a.available⟩

structure Boundary where
  stage : Mode
  lhs : Tm
  rhs : Tm
  first : Formula
  second : Formula

def Boundary.lower (b : Boundary) : Cases.Boundary :=
  ⟨b.stage, b.lhs, b.rhs, b.first.guard, b.second.guard⟩

structure Split where
  locals : Telescope
  cubes : Cubes
  mode : Mode
  premise : Formula
  target : Tm
  left : Arm
  right : Arm
  cover : Guard.Cert
  agreement : Cases.Agreement
  boundary : Option Boundary := none

def Split.lower (s : Split) : Locked.Split :=
  ⟨s.locals, s.cubes, s.mode, s.premise.guard, s.target,
    ⟨s.left.lower, s.right.lower, s.cover, s.agreement⟩, s.boundary.map Boundary.lower⟩

def Split.forms (s : Split) :=
  [s.premise, s.left.face, s.left.domain, s.right.face, s.right.domain] ++
    match s.boundary with
    | none => []
    | some b => [b.first,b.second]

def Split.access (s : Split) := s.forms.all (Formula.access (Layer.lock (layer s.cubes) s.mode))

/-- Even one vertex can have many Boolean factors. A directed
coordinate need only be comparable with the others, not equal to an
endpoint. An auxiliary coordinate need not even be comparable.
At a single vertex explicit sharp keeps every factor together.
The ordinary locked test is also required with the original modalities. -/
def Formula.atVertex : Formula → Guard
  | .top => .top
  | .bot => .bot
  | .atom a => a.guard
  | .both p q => .both p.atVertex q.atVertex
  | .either p q => .either p.atVertex q.atVertex
  | .sharp p => p.atVertex

def Across (p q : Guard) := ∀ V, p.holds V → q.holds V

private theorem across {p q c} (ok : Guard.replay false p q c) : Across p q :=
  fun V => Guard.replay_sound ok V (by intro e; contradiction)

/-- Local assumptions are introduced *after* the enclosing lock.
Forget each explicit sharp hypothesis before using it for a plain
consequence. This acts on source formulas before atom translation.
In particular the internal universal comparison test remains intact. -/
def Formula.localHyp : Formula → Guard
  | .top => .top
  | .bot => .bot
  | .atom a => a.guard
  | .both p q => .both p.localHyp q.localHyp
  | .either p q => .either p.localHyp q.localHyp
  | .sharp _ => .top

theorem Formula.weaken (p : Formula) : Across p.atVertex p.localHyp := by
  intro V
  induction p with
  | top | bot | atom => exact id
  | sharp => exact fun _ => rfl
  | both _ _ a b | either _ _ a b =>
    simp only [atVertex, localHyp, Guard.holds, Bool.and_eq_true, Bool.or_eq_true]
    grind

def Split.onOverlap (s : Split) (view : Formula → Guard) : Guard :=
  .both (.both (view s.premise) (view s.left.face)) (view s.right.face)

def ordered (i j : Nat) : Formula := .atom ⟨.le, .two, .var i, .var j⟩
def endpoint (k : Kind) (i : Nat) (b : Bool) : Formula :=
  .atom ⟨.eq, k, .var i, if b then .top k else .bot k⟩

/-- Directed coordinates form a chain in the product order. Flat binders
of either sort additionally satisfy the endpoint axiom (Rzk Eval.discreteAxiomOf).
These two restrictions are distinct. -/
structure Vertex (cs : Cubes) (V : List Row) : Prop where
  chain : ∀ i j, (cs.map Prod.snd)[i]? = some .two → (cs.map Prod.snd)[j]? = some .two →
    (ordered i j).atVertex.holds V ∨ (ordered j i).atVertex.holds V
  flat : ∀ i k, cs[i]? = some (.flat,k) →
    (endpoint k i false).atVertex.holds V ∨ (endpoint k i true).atVertex.holds V

def VertexCover (cs : Cubes) (p : Guard) (l r : Formula) : Prop :=
  ∀ V, Vertex cs V → p.holds V → (Guard.either l.atVertex r.atVertex).holds V

private def coverAtVertex (cs : Cubes) (p : Guard) (l r : Formula) (c : Guard.Cert) :
    Except Locked.Error (PLift (VertexCover cs p l r)) := do
  if ok : Guard.replay false p (.either l.atVertex r.atVertex) c then
    return ⟨fun V _ => across ok V⟩
  match el : l, er : r with
  | .atom ⟨.le, .two, .var i, .var j⟩, .atom ⟨.le, .two, .var k, .var n⟩ =>
    if h : j = k ∧ i = n ∧ (cs.map Prod.snd)[i]? = some .two ∧
        (cs.map Prod.snd)[j]? = some .two then
      return ⟨by
        rw [el, er]
        obtain ⟨rfl,rfl,hi,hj⟩ := h
        exact fun V v _ => Bool.or_eq_true_iff.mpr (v.chain i j hi hj)⟩
    else throw (.split .coverage)
  | .atom ⟨.eq, k, .var i, .bot k₀⟩, .atom ⟨.eq, k₁, .var j, .top k₂⟩ =>
    if h : k = k₀ ∧ k = k₁ ∧ k = k₂ ∧ i = j ∧ cs[i]? = some (.flat,k) then
      return ⟨by
        rw [el, er]
        obtain ⟨rfl,rfl,rfl,rfl,hi⟩ := h
        exact fun V v _ => Bool.or_eq_true_iff.mpr (v.flat i k hi)⟩
    else throw (.split .coverage)
  | _, _ => throw (.split .coverage)

structure Uniform (s : Split) (view : Formula → Guard) : Prop where
  coverage : VertexCover s.cubes (view s.premise) s.left.face s.right.face
  left : Across (.both (view s.premise) (view s.left.face)) s.left.domain.atVertex
  right : Across (.both (view s.premise) (view s.right.face)) s.right.domain.atVertex
  agreement : s.left.term = s.right.term ∨ ∃ b, s.boundary = some b ∧
    Across (s.onOverlap view) (.either b.first.atVertex b.second.atVertex)

private def uniform (s : Split) (view : Formula → Guard) : Except Locked.Error (PLift (Uniform s view)) := do
  let p := view s.premise
  let l := view s.left.face
  let r := view s.right.face
  let cover ← coverAtVertex s.cubes p s.left.face s.right.face s.cover
  if left : Guard.replay false (.both p l) s.left.domain.atVertex s.left.available then
    if right : Guard.replay false (.both p r) s.right.domain.atVertex s.right.available then
      match s.agreement with
      | .same =>
        if a : s.left.term = s.right.term then
          return ⟨cover.down, across left, across right, .inl a⟩
        else throw (.split .overlap)
      | .boundary cert =>
        match eq : s.boundary with
        | none => throw (.split .overlap)
        | some b =>
          if ok : Guard.replay false (s.onOverlap view) (.either b.first.atVertex b.second.atVertex) cert then
            return ⟨cover.down, across left, across right, .inr ⟨b, eq, across ok⟩⟩
          else throw (.split .overlap)
    else throw (.split .right)
  else throw (.split .left)

structure Valid (h : Nat) (s : Split) : Prop where
  accessible : ∀ p ∈ s.forms, p.access (Layer.lock (layer s.cubes) s.mode) = true
  typed : ∀ p ∈ s.forms, p.typed (s.cubes.map Prod.snd)
  checked : ∃ Γ, Locked.SplitAt h s.lower Γ
  vertex : Uniform s Formula.atVertex
  localUse : Uniform s Formula.localHyp

/-- Complete the source checks after replaying the lowered split.
The program checker extracts that replay from the locked history. -/
def finish (s : Split) (a : s.access) (checked : ∃ Γ, Locked.SplitAt h s.lower Γ) :
    Except Locked.Error (PLift (Valid h s)) := do
  have all := List.all_eq_true.mp a
  let u ← uniform s Formula.atVertex
  let v ← uniform s Formula.localHyp
  return ⟨all, fun p hp => Formula.scoped (all p hp), checked, u.down, v.down⟩

def verify (h : Nat) (s : Split) : Except Locked.Error (PLift (Valid h s)) := do
  if a : s.access then
    let checked ← Locked.splitAt h s.lower
    finish s a checked.down
  else throw .context

theorem verify_sound {h s} (ok : (verify h s).isOk) : Valid h s := by
  cases e : verify h s with
  | error => rw [e] at ok; cases ok
  | ok p => exact p.down

theorem Valid.covered {h s} (ok : Valid h s) {V : List Row} (i : Guard.Inside s.mode V)
    (hp : s.premise.holds V) :
    (s.left.face.holds V ∧ s.left.domain.holds V) ∨
    (s.right.face.holds V ∧ s.right.domain.holds V) := by
  obtain ⟨Γ, a⟩ := ok.checked
  have prem : s.premise.guard.holds V := (s.premise.exact V).trans hp
  rcases Bool.or_eq_true_iff.mp (a.valid.cover.valid V i prem) with l|r
  · exact .inl ⟨(s.left.face.exact V).symm.trans l, (s.left.domain.exact V).symm.trans
      (a.valid.left.2.valid V i (Bool.and_eq_true_iff.mpr ⟨prem,l⟩))⟩
  · exact .inr ⟨(s.right.face.exact V).symm.trans r, (s.right.domain.exact V).symm.trans
      (a.valid.right.2.valid V i (Bool.and_eq_true_iff.mpr ⟨prem,r⟩))⟩

theorem Valid.overlap {h s} (ok : Valid h s) {V : List Row} (i : Guard.Inside s.mode V)
    (hp : s.premise.holds V) (l : s.left.face.holds V) (r : s.right.face.holds V) :
    s.left.term = s.right.term ∨ ∃ b, s.boundary = some b ∧ b.stage = s.mode ∧
      s.left.term = b.lhs ∧ s.right.term = b.rhs ∧ (b.first.holds V ∨ b.second.holds V) := by
  obtain ⟨Γ, a⟩ := ok.checked
  rcases a.valid.overlap with same|⟨b, e, valid, left, right, entails⟩
  · exact .inl same
  · obtain ⟨b, present, rfl⟩ := Option.map_eq_some_iff.mp e
    refine .inr ⟨b, present, valid.scope.2.symm, left, right, ?_⟩
    have p := entails.valid V i (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨(s.premise.exact V).trans hp, (s.left.face.exact V).trans l⟩,
       (s.right.face.exact V).trans r⟩)
    rw [← b.first.exact, ← b.second.exact]
    exact Bool.or_eq_true_iff.mp p

/-- Factorwise agreement at a single vertex uses the same scoped
boundary as the locked judgment, including the two actual terms. -/
theorem Valid.vertexOverlap {h s} (ok : Valid h s) {V : List Row} (p : (s.onOverlap Formula.atVertex).holds V) :
    s.left.term = s.right.term ∨ ∃ b, s.boundary = some b ∧ b.stage = s.mode ∧
      s.left.term = b.lhs ∧ s.right.term = b.rhs ∧
      (b.first.atVertex.holds V ∨ b.second.atVertex.holds V) := by
  obtain ⟨_, a⟩ := ok.checked
  rcases a.valid.overlap with same|⟨b, e, valid, left, right, _⟩
  · exact .inl same
  obtain ⟨b, present, rfl⟩ := Option.map_eq_some_iff.mp e
  rcases ok.vertex.agreement with same|⟨b', eq, g⟩
  · exact .inl same
  cases Option.some.inj (present.symm.trans eq)
  exact .inr ⟨b, present, valid.scope.2.symm, left, right, Bool.or_eq_true_iff.mp (g V p)⟩

end RzkCore.FullVerify.Mixed
