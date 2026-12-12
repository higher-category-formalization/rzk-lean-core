import RzkCore.LatticeInterval
import RzkCore.ModalContext
import RzkCore.PatternCompilation

/-!
# Locked case analysis

Rzk 575d5954fec92e539f05511b2c7c1c9c3bc1ddf1, match.rzk.md
and the post-378 modal disjunction and match controls.

Sound, deliberately incomplete certificates in split coordinate contexts.
A probe is represented by its rows of Boolean vertices. Requiring an
inclusion for *every* such list is conservative for legal interval probes.
A union at a probe needs a uniform alternative, even when the premise
checks a different disjunct at each vertex.
-/

namespace RzkCore.Modal

open Layer

abbrev Row := Nat → Bool

def Point.bit (v : Row) : Point → Bool
  | .zero => false
  | .one => true
  | .coord i b => if b then !(v i) else v i

theorem Point.bit_flip (v : Row) (x : Point) : x.flip.bit v = !(x.bit v) := by
  cases x <;> simp [flip, bit]
  split <;> simp_all

def Atom.bit (v : Row) : Atom → Bool
  | .le x y => !(x.bit v) || y.bit v
  | .eq x y => x.bit v == y.bit v

theorem Atom.bit_inv (v : Row) (a : Atom) : a.inv.bit v = a.bit v := by
  cases a with
  | le => simp [inv, bit, Point.bit_flip, Bool.or_comm]
  | eq x y =>
    simp only [inv, bit, Point.bit_flip]
    cases x.bit v <;> cases y.bit v <;> rfl

/-- Polarity is a lock, not a Boolean negation available at will.
A negative coordinate is unflip (mod op i). -/
def Point.visible (Ξ : Layer MixedInterval.Kind) (k : MixedInterval.Kind) : Point → Bool
  | .zero | .one => true
  | .coord i false => decide (read Ξ i = some k)
  | .coord i true => decide (read (lock Ξ .op) i = some k)

theorem Point.visible_flip (Ξ : Layer MixedInterval.Kind) (k : MixedInterval.Kind)
    (x : Point) : x.flip.visible Ξ k = x.visible (lock Ξ .op) k := by
  cases x with
  | coord i b => cases b <;> simp [flip, visible, lock_comp, Mode.comp]
  | _ => rfl

def Atom.visible (Ξ : Layer MixedInterval.Kind) (k : MixedInterval.Kind) : Atom → Bool
  | .le x y | .eq x y => x.visible Ξ k && y.visible Ξ k

theorem Atom.visible_inv (Ξ : Layer MixedInterval.Kind) (k : MixedInterval.Kind)
    (a : Atom) : a.inv.visible Ξ k = a.visible (lock Ξ .op) k := by
  cases a <;> simp [inv, visible, Point.visible_flip, Bool.and_comm]

inductive Guard where
  | top | bot | atom (k : MixedInterval.Kind) (a : Atom)
  | both (p q : Guard) | either (p q : Guard)
  | sharp (p : Guard)
  deriving DecidableEq, Repr

namespace Guard

def check (Ξ : Layer MixedInterval.Kind) : Guard → Bool
  | .top | .bot => true
  | .atom k a => a.visible Ξ k
  | .both p q | .either p q => p.check Ξ && q.check Ξ
  | .sharp p => p.check (lock Ξ .sharp)

def inv : Guard → Guard
  | .top => .top
  | .bot => .bot
  | .atom k a => .atom k a.inv
  | .both p q => .both p.inv q.inv
  | .either p q => .either p.inv q.inv
  | .sharp p => .sharp p.inv

theorem inv_inv (p : Guard) : p.inv.inv = p := by
  induction p <;> simp [inv, *, Atom.inv_inv]

theorem inv_check (Ξ : Layer MixedInterval.Kind) (p : Guard) :
    p.inv.check Ξ = p.check (lock Ξ .op) := by
  induction p generalizing Ξ <;>
    simp [inv, check, *, Atom.visible_inv, lock_comp, Mode.comp]

def bit (v : Row) : Guard → Bool
  | .top => true
  | .bot => false
  | .atom _ a => a.bit v
  | .both p q => p.bit v && q.bit v
  | .either p q => p.bit v || q.bit v
  | .sharp p => p.bit v

def holds (V : List Row) : Guard → Bool
  | .top => true
  | .bot => false
  | .atom _ a => V.all fun v => a.bit v
  | .both p q => p.holds V && q.holds V
  | .either p q => p.holds V || q.holds V
  | .sharp p => V.all fun v => p.bit v

theorem singleton (p : Guard) (v : Row) : p.holds [v] = p.bit v := by
  induction p <;> simp [holds, bit, *]

theorem bit_inv (p : Guard) (v : Row) : p.inv.bit v = p.bit v := by
  induction p <;> simp [bit, inv, *, Atom.bit_inv]

theorem holds_inv (p : Guard) (V : List Row) : p.inv.holds V = p.holds V := by
  induction p <;> simp [holds, inv, *, bit_inv, Atom.bit_inv]

theorem vertex {V : List Row} {v : Row} (m : v ∈ V) {p : Guard}
    (h : p.holds V) : p.bit v := by
  induction p <;> simp only [holds, bit, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true] at *
  all_goals grind

end Guard

abbrev Coordinates := Nat → Point

def Point.replace (σ : Coordinates) : Point → Point
  | .zero => .zero
  | .one => .one
  | .coord i b => if b then (σ i).flip else σ i

def Atom.replace (σ : Coordinates) : Atom → Atom
  | .eq x y => .eq (x.replace σ) (y.replace σ)
  | .le x y => .le (x.replace σ) (y.replace σ)

def Guard.replace (σ : Coordinates) : Guard → Guard
  | .top => .top
  | .bot => .bot
  | .atom k a => .atom k (a.replace σ)
  | .both p q => .both (p.replace σ) (q.replace σ)
  | .either p q => .either (p.replace σ) (q.replace σ)
  | .sharp p => .sharp (p.replace σ)

def pull (σ : Coordinates) (v : Row) : Row := fun i => (σ i).bit v

theorem Point.bit_replace (x : Point) (v : Row) (σ : Coordinates) :
    (x.replace σ).bit v = x.bit (pull σ v) := by
  cases x with
  | coord i b => cases b
                 · rfl
                 · exact bit_flip v (σ i)
  | _ => rfl

theorem Atom.bit_replace (a : Atom) (v : Row) (σ : Coordinates) :
    (a.replace σ).bit v = a.bit (pull σ v) := by
  cases a <;> simp [bit, replace, Point.bit_replace]

theorem Guard.bit_replace (p : Guard) (v : Row) (σ : Coordinates) :
    (p.replace σ).bit v = p.bit (pull σ v) := by
  induction p <;> simp [bit, replace, *, Atom.bit_replace]

theorem Guard.holds_replace (p : Guard) (V : List Row) (σ : Coordinates) :
    (p.replace σ).holds V = p.holds (V.map (pull σ)) := by
  induction p <;> simp [holds, replace, *, Atom.bit_replace, bit_replace, Function.comp_def]

/-- All future locks, as in term substitution. -/
def Accessible (Ξ Δ : Layer MixedInterval.Kind) (σ : Coordinates) : Prop :=
  ∀ m k i, read (lock Ξ m) i = some k → (σ i).visible (lock Δ m) k

theorem Accessible.under {Ξ Δ σ} (h : Accessible Ξ Δ σ) (m : Mode) :
    Accessible (lock Ξ m) (lock Δ m) σ := by
  intro n k i
  simp only [lock_comp]
  exact h _ k i

theorem Point.replace_checked {Ξ Δ σ k} (h : Accessible Ξ Δ σ) {x : Point}
    (hx : x.visible Ξ k) : (x.replace σ).visible Δ k := by
  cases x with
  | coord i b =>
    cases b
    · have e := h .id k i
      simp only [lock_id] at e
      exact e (of_decide_eq_true hx)
    · change (σ i).flip.visible Δ k
      rw [visible_flip]
      exact h .op k i (of_decide_eq_true hx)
  | _ => rfl

theorem Atom.replace_checked {Ξ Δ σ k} (h : Accessible Ξ Δ σ) {a : Atom}
    (ha : a.visible Ξ k) : (a.replace σ).visible Δ k := by
  cases a <;> simp only [visible, replace, Bool.and_eq_true] at *
  all_goals exact ⟨Point.replace_checked h ha.1, Point.replace_checked h ha.2⟩

theorem Guard.replace_checked {Ξ Δ σ} (h : Accessible Ξ Δ σ) {p : Guard}
    (hp : p.check Ξ) : (p.replace σ).check Δ := by
  induction p generalizing Ξ Δ with
  | atom => exact Atom.replace_checked h hp
  | sharp _ ih => exact ih (h.under .sharp) hp
  | both _ _ l r | either _ _ l r =>
    simp only [check, replace, Bool.and_eq_true] at hp ⊢
    exact ⟨l h hp.1, r h hp.2⟩
  | _ => rfl

namespace Guard

/-- Enumerate a certificate's proposed vertex coordinates. Unsplit
coordinates must disappear by the leaf, even under a bracket. -/
def fixBit (i : Nat) (b : Bool) : Coordinates :=
  fun j => if i = j then (if b then .one else .zero) else .coord j false

def vertices (p q : Guard) : List Nat → Bool
  | [] => p.check (fun _ => none) && q.check (fun _ => none) &&
      (!p.bit (fun _ => false) || q.bit (fun _ => false))
  | i :: is => vertices (p.replace (fixBit i false)) (q.replace (fixBit i false)) is &&
      vertices (p.replace (fixBit i true)) (q.replace (fixBit i true)) is

theorem closed_bit {p : Guard} (h : p.check (fun _ => none)) (v w : Row) :
    p.bit v = p.bit w := by
  have hp (k : MixedInterval.Kind) (x : Point) (hx : x.visible (fun _ => none) k) : x.bit v = x.bit w := by
    cases x with
    | coord _ b => cases b <;> contradiction
    | _ => rfl
  induction p with
  | atom k a =>
    cases a <;> simp only [check, Atom.visible, Bool.and_eq_true] at h
    all_goals simp only [bit, Atom.bit, hp k _ h.1, hp k _ h.2]
  | both _ _ l r | either _ _ l r =>
    simp only [check, Bool.and_eq_true] at h
    simp only [bit, l h.1, r h.2]
  | sharp _ ih => exact ih h
  | _ => rfl

theorem vertices_sound {p q is} (h : vertices p q is) (v : Row) (hp : p.bit v) :
    q.bit v := by
  induction is generalizing p q with
  | nil =>
    simp only [vertices, Bool.and_eq_true] at h
    rw [← closed_bit h.1.1 v _, ← closed_bit h.1.2 v _, hp] at h
    exact h.2
  | cons i is ih =>
    have same : pull (fixBit i (v i)) v = v := by
      funext j
      by_cases e : i = j
      · subst j
        cases v i <;> simp [pull, fixBit, Point.bit]
      · simp [pull, fixBit, Point.bit, e]
    have child : vertices (p.replace (fixBit i (v i))) (q.replace (fixBit i (v i))) is := by
      cases v i
      · exact (Bool.and_eq_true_iff.mp h).1
      · exact (Bool.and_eq_true_iff.mp h).2
    have step := ih child
    rw [bit_replace, bit_replace, same] at step
    exact step hp

/-- Cases cannot cross sharp. Vertex checking is sufficient only
inside a sharp lock or for a vertex-determined conclusion. -/
inductive Cert where
  | same
  | rows (indices : List Nat)
  | cases (left right : Cert)
  | pair (left right : Cert)
  | inl (child : Cert)
  | inr (child : Cert)
  | fst (child : Cert)
  | snd (child : Cert)
  deriving Repr

def uniform : Guard → Bool
  | .atom .. | .sharp _ | .top => true
  | _ => false

theorem uniform_sound {q : Guard} (hq : q.uniform) {V : List Row}
    (h : ∀ v ∈ V, q.bit v) : q.holds V := by
  cases q <;> first | rfl | contradiction | exact List.all_eq_true.mpr h

def replay (inside : Bool) (p q : Guard) : Cert → Bool
  | .same => decide (p = q)
  | .rows is => (inside || q.uniform) && vertices p q is
  | .cases a b => match p with
    | .either l r => replay inside l q a && replay inside r q b
    | _ => false
  | .pair a b => match q with
    | .both l r => replay inside p l a && replay inside p r b
    | _ => false
  | .inl c => match q with
    | .either l _ => replay inside p l c
    | _ => false
  | .inr c => match q with
    | .either _ r => replay inside p r c
    | _ => false
  | .fst c => match p with
    | .both l _ => replay inside l q c
    | _ => false
  | .snd c => match p with
    | .both _ r => replay inside r q c
    | _ => false

theorem replay_sound {inside p q c} (h : replay inside p q c)
    (V : List Row) (only : inside → ∃ v, V = [v]) (hp : p.holds V) : q.holds V := by
  induction c generalizing p q with
  | same => rwa [← (of_decide_eq_true h : p = q)]
  | rows is =>
    simp only [replay, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨i|u, r⟩
    · obtain ⟨v, rfl⟩ := only i
      rw [singleton] at hp ⊢
      exact vertices_sound r v hp
    · exact uniform_sound u fun v m => vertices_sound r v (vertex m hp)
  | cases _ _ l r =>
    cases p <;> simp only [replay, Bool.and_eq_true] at h <;> try contradiction
    exact (Bool.or_eq_true_iff.mp hp).elim (l h.1) (r h.2)
  | pair _ _ l r =>
    cases q <;> simp only [replay, Bool.and_eq_true] at h <;> try contradiction
    exact Bool.and_eq_true_iff.mpr ⟨l h.1 hp, r h.2 hp⟩
  | inl _ ih =>
    cases q <;> simp only [replay] at h <;> try contradiction
    exact Bool.or_eq_true_iff.mpr (.inl (ih h hp))
  | inr _ ih =>
    cases q <;> simp only [replay] at h <;> try contradiction
    exact Bool.or_eq_true_iff.mpr (.inr (ih h hp))
  | fst _ ih =>
    cases p <;> simp only [replay] at h <;> try contradiction
    exact ih h (Bool.and_eq_true_iff.mp hp).1
  | snd _ ih =>
    cases p <;> simp only [replay] at h <;> try contradiction
    exact ih h (Bool.and_eq_true_iff.mp hp).2

/-- m is the accumulated lock on the base cube telescope. New
coordinates drawn after a lock require a new base. -/
def Inside (m : Mode) (V : List Row) : Prop :=
  decide (m = .sharp) = true → ∃ v, V = [v]

def Includes (m : Mode) (p q : Guard) : Prop :=
  ∀ V, Inside m V → p.holds V → q.holds V

structure Entails (Ξ : Layer MixedInterval.Kind) (m : Mode) (p q : Guard) : Prop where
  premise : p.check (lock Ξ m)
  goal : q.check (lock Ξ m)
  valid : Includes m p q

def verify (Ξ : Layer MixedInterval.Kind) (m : Mode) (p q : Guard) (c : Cert) :=
  p.check (lock Ξ m) && q.check (lock Ξ m) && replay (decide (m = .sharp)) p q c

theorem verify_sound {Ξ m p q c} (h : verify Ξ m p q c) : Entails Ξ m p q := by
  simp only [verify, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, replay_sound h.2⟩

theorem Entails.subst {Ξ Δ m p q σ} (h : Entails Ξ m p q) (a : Accessible Ξ Δ σ) :
    Entails Δ m (p.replace σ) (q.replace σ) := by
  refine ⟨replace_checked (a.under m) h.premise, replace_checked (a.under m) h.goal, ?_⟩
  intro V i
  rw [holds_replace, holds_replace]
  apply h.valid
  intro e
  obtain ⟨v, rfl⟩ := i e
  exact ⟨_, rfl⟩

/-- Reconstruct the premise from the original context at each
accumulated lock. Drop all assumptions at flat. Invert opposite
atoms, then recheck access. No outer split is cached. -/
def enter (p : Guard) : Mode → Guard
  | .op => p.inv
  | .flat => .top
  | _ => p

def recompute (Ξ : Layer MixedInterval.Kind) (m : Mode) (p q : Guard) (c : Cert) :=
  p.check Ξ && verify Ξ m (p.enter m) q c

theorem recompute_sound {Ξ m p q c} (h : recompute Ξ m p q c) :
    p.check Ξ ∧ Entails Ξ m (p.enter m) q ∧ Includes m p q := by
  obtain ⟨ok, step⟩ := Bool.and_eq_true_iff.mp h
  have v := verify_sound step
  refine ⟨ok, v, fun V i hp => v.valid V i ?_⟩
  cases m <;> simp [enter, holds_inv, hp, holds]

/-- The transposed conclusion on the original probe is bracketed.
The disjunction inside it supplies no uniform branch. -/
theorem transpose {Ξ p q c} (h : recompute Ξ .sharp p q c) :
    Entails Ξ .id p (.sharp q) := by
  obtain ⟨a, b, d⟩ := recompute_sound h
  refine ⟨by simpa only [lock_id], ?_, ?_⟩
  · rw [lock_id]
    exact b.goal
  intro V _ hp
  apply List.all_eq_true.mpr
  intro v hv
  rw [← singleton]
  apply d [v] (fun _ => ⟨v, rfl⟩)
  rw [singleton]
  exact vertex hv hp

end Guard

namespace Cases
open Guard

/-- A *local* restriction declaration in the locked context. The
context supplies equality of these two typed terms on each face.
Neither this declaration nor its faces are inherited across locks. -/
structure Boundary where
  stage : Mode
  lhs : Tm
  rhs : Tm
  first : Guard
  second : Guard

def Boundary.locus (b : Boundary) := Guard.either b.first b.second

def typed (Γ : Ctx) (m : Mode) (t A : Tm) :=
  decide (infer (lock Γ m) t = some A)

def Boundary.check (Γ : Ctx) (Ξ : Layer MixedInterval.Kind) (m : Mode) (A : Tm) (b : Boundary) :=
  (level (infer (lock Γ m) A)).isSome &&
  typed Γ m b.lhs A && typed Γ m b.rhs A && (b.locus.check (lock Ξ m) && decide (m = b.stage))

structure Boundary.Valid (Γ : Ctx) (Ξ : Layer MixedInterval.Kind) (m : Mode) (A : Tm)
    (b : Boundary) : Prop where
  formed : ∃ i, Has (lock Γ m) A (.univ i)
  left : Has (lock Γ m) b.lhs A
  right : Has (lock Γ m) b.rhs A
  scope : b.locus.check (lock Ξ m) ∧ m = b.stage

theorem Boundary.sound {Γ Ξ m A b} (h : Boundary.check Γ Ξ m A b) : b.Valid Γ Ξ m A := by
  simp only [check, typed, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨i,e⟩,l⟩,r⟩,s⟩ := h
  exact ⟨⟨i, infer_sound (level_iff.mp e)⟩, infer_sound l, infer_sound r, s⟩

/-- Conversion by the two boundary equations. Test the *actual*
equation and the union in this very context, even for refl. -/
def conversion (Γ : Ctx) (Ξ : Layer MixedInterval.Kind) (m : Mode) (p : Guard)
    (A x y : Tm) (b : Boundary) (c : Cert) :=
  b.check Γ Ξ m A && decide (x = b.lhs ∧ y = b.rhs) &&
    Guard.verify Ξ m p b.locus c

theorem conversion_sound {Γ Ξ m p A x y b c} (h : conversion Γ Ξ m p A x y b c) :
    b.Valid Γ Ξ m A ∧ x = b.lhs ∧ y = b.rhs ∧ Entails Ξ m p b.locus := by
  simp only [conversion, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Boundary.sound h.1.1, h.1.2.1, h.1.2.2, Guard.verify_sound h.2⟩

/-- A partial section is an ambient typed term restricted to its
declared domain. Check availability separately in each branch. -/
structure Arm where
  face : Guard
  domain : Guard
  term : Tm
  available : Cert

inductive Agreement where
  | same
  | boundary (c : Cert)

structure Split where
  left : Arm
  right : Arm
  cover : Cert
  agree : Agreement

inductive Error where
  | formation | coverage | left | right | overlap
  deriving DecidableEq, Repr

def Arm.check (Γ : Ctx) (Ξ : Layer MixedInterval.Kind) (m : Mode) (p : Guard) (A : Tm) (a : Arm) :=
  typed Γ m a.term A && Guard.verify Ξ m (.both p a.face) a.domain a.available

def agree (localEq : Option Boundary) (Γ : Ctx) (Ξ : Layer MixedInterval.Kind) (m : Mode) (p : Guard) (A : Tm) (s : Split) :=
  match s.agree with
  | .same => decide (s.left.term = s.right.term)
  | .boundary c => match localEq with
    | none => false
    | some b => conversion Γ Ξ m (.both (.both p s.left.face) s.right.face)
        A s.left.term s.right.term b c

def check (localEq : Option Boundary) (Γ : Ctx) (Ξ : Layer MixedInterval.Kind) (m : Mode) (p : Guard) (A : Tm) (s : Split) :
    Option Error :=
  if !(level (infer (lock Γ m) A)).isSome then some .formation
  else if !Guard.verify Ξ m p (.either s.left.face s.right.face) s.cover then some .coverage
  else if !s.left.check Γ Ξ m p A then some .left
  else if !s.right.check Γ Ξ m p A then some .right
  else if !agree localEq Γ Ξ m p A s then some .overlap
  else none


/-- Complete rule premises, relative to a fixed context. -/
structure Valid (e : Option Boundary) (Γ : Ctx) (Ξ : Layer MixedInterval.Kind) (m : Mode)
    (p : Guard) (A : Tm) (s : Split) : Prop where
  formed : ∃ i, Has (lock Γ m) A (.univ i)
  cover : Entails Ξ m p (.either s.left.face s.right.face)
  left : Has (lock Γ m) s.left.term A ∧
    Entails Ξ m (.both p s.left.face) s.left.domain
  right : Has (lock Γ m) s.right.term A ∧
    Entails Ξ m (.both p s.right.face) s.right.domain
  overlap : s.left.term = s.right.term ∨
    ∃ b, e = some b ∧ b.Valid Γ Ξ m A ∧ s.left.term = b.lhs ∧ s.right.term = b.rhs ∧
      Entails Ξ m (.both (.both p s.left.face) s.right.face) b.locus

theorem check_sound {e Γ Ξ m p A s} (h : check e Γ Ξ m p A s = none) :
    Valid e Γ Ξ m p A s := by
  unfold check at h
  split at h <;> try contradiction
  rename_i a
  split at h <;> try contradiction
  rename_i cov
  split at h <;> try contradiction
  rename_i left
  split at h <;> try contradiction
  rename_i right
  split at h <;> try contradiction
  rename_i ag
  simp only [Bool.not_eq_true', Bool.not_eq_false, Arm.check, typed,
    Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at a cov left right ag
  obtain ⟨i, a⟩ := a
  obtain ⟨l, lc⟩ := left
  obtain ⟨r, rc⟩ := right
  refine ⟨⟨i, infer_sound (level_iff.mp a)⟩, Guard.verify_sound cov,
    ⟨infer_sound l, Guard.verify_sound lc⟩, ⟨infer_sound r, Guard.verify_sound rc⟩, ?_⟩
  unfold agree at ag
  split at ag
  · exact .inl (of_decide_eq_true ag)
  · split at ag <;> try contradiction
    exact .inr ⟨_, rfl, conversion_sound ag⟩

def Boundary.sub (b : Boundary) (τ : Tm.Sub) (σ : Coordinates) : Boundary :=
  ⟨b.stage, b.lhs.sub τ, b.rhs.sub τ, b.first.replace σ, b.second.replace σ⟩

def Arm.sub (a : Arm) (τ : Tm.Sub) (σ : Coordinates) : Arm :=
  ⟨a.face.replace σ, a.domain.replace σ, a.term.sub τ, a.available⟩

def Split.sub (s : Split) (τ : Tm.Sub) (σ : Coordinates) : Split :=
  {s with left := s.left.sub τ σ, right := s.right.sub τ σ}

/-- Stability of the judgment. The old certificate may still have to be
regenerated, for example when a coordinate is renamed. -/
theorem Valid.subst {e Γ Δ Ξ Ω m p A s τ σ} (h : Valid e Γ Ξ m p A s)
    (a : Admissible Γ Δ τ) (u : Accessible Ξ Ω σ) :
    Valid (e.map (fun b => b.sub τ σ)) Δ Ω m (p.replace σ) (A.sub τ) (s.sub τ σ) := by
  have t := a.under m
  obtain ⟨i, f⟩ := h.formed
  refine ⟨⟨i, f.subst t⟩, h.cover.subst u,
    ⟨h.left.1.subst t, h.left.2.subst u⟩, ⟨h.right.1.subst t, h.right.2.subst u⟩, ?_⟩
  rcases h.overlap with r | ⟨b, rfl, ok, l, r, eq⟩
  · exact .inl (congrArg (Tm.sub τ) r)
  · exact .inr ⟨b.sub τ σ, rfl, ⟨⟨i, f.subst t⟩, ok.left.subst t, ok.right.subst t,
      replace_checked (u.under m) ok.scope.1, ok.scope.2⟩,
      congrArg (Tm.sub τ) l, congrArg (Tm.sub τ) r, eq.subst u⟩

/-- Any interpretation of the local terms respecting the supplied
boundary equations has equal values on the actual overlap. -/
theorem Valid.glue {e Γ Ξ m p A s} (h : Valid e Γ Ξ m p A s) {V : List Row}
    (i : Inside m V) (hp : p.holds V) {α : Type} (val : Tm → α)
    (eq : ∀ b, e = some b → b.first.holds V ∨ b.second.holds V → val b.lhs = val b.rhs) :
    (s.left.face.holds V ∨ s.right.face.holds V) ∧
    (s.left.face.holds V → s.right.face.holds V → val s.left.term = val s.right.term) := by
  refine ⟨Bool.or_eq_true_iff.mp (h.cover.valid V i hp), ?_⟩
  intro l r
  rcases h.overlap with same | ⟨b, be, _, x, y, o⟩
  · exact congrArg val same
  rw [x, y]
  exact eq b be (Bool.or_eq_true_iff.mp (o.valid V i
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hp, l⟩, r⟩)))

end Cases

namespace Match

open Tm

/-- Modal annotations are part of the resolved declaration, fixed
before reading any candidate match. Identity uses Patterns.compile. -/
inductive Source (L : UniverseLimits) where
  | points (data : PointData.Checked L) (annotations : List (List Mode))
  | total {Γ J} (data : RealizedShape.Formation L Γ J .top)
  | cubes {Γ J} (data : RealizedShape.Formation L Γ J .top)
      (name : String) (modes : List Mode)
  | higher {env : PointData.Environment L} (sig : PathData.Signature)
      (ok : PathData.Checked env sig)

inductive Error where
  | ordinary | recursive | paths | coproduct | unsupported | signature
  | layer | context | subject | motive | branches | fields | body | result | boxed
  deriving DecidableEq, Repr

/-- Field types are opaque parameters of the fixed instance.
The slot for the natural numbers is crisp. -/
structure Constructor where
  name : String
  fields : List (Mode × Nat)
  deriving DecidableEq, Repr

structure Layout where
  params : List Mode
  points : List Constructor
  deriving DecidableEq, Repr

def fields (n : Nat) : List PointData.Field → List Mode → Except Error (List (Mode × Nat))
  | [], [] => .ok []
  -- Decl.hs checkDataConFieldLayers rejects modal *type* fields.
  -- Check before specialization. Flat would otherwise hide the lock.
  | .nat :: fs, .id :: ms => return (.id, n) :: (← fields n fs ms)
  | .element i :: fs, .id :: ms => return (.id, i) :: (← fields n fs ms)
  | .nat :: _, _ :: _ | .element _ :: _, _ :: _ => .error .unsupported
  | .equal .. :: _, _ => .error .unsupported
  | .child .. :: _, _ => .error .recursive
  | _, _ => .error .signature

def constructors (n : Nat) : List PointData.Point → List (List Mode) →
    Except Error (List Constructor)
  | [], [] => .ok []
  | p :: ps, ms :: rest => return ⟨p.name, ← fields n p.fields ms⟩ ::
      (← constructors n ps rest)
  | _, _ => .error .signature

variable {L : UniverseLimits}

def recursive (s : PointData.Signature) :=
  s.points.any fun p => p.fields.any fun f => match f with
    | .child _ => true
    | _ => false

/-- Reject recursion before inspecting branches. Indexed motives and
equality fields have no encoding in this modal telescope yet. -/
def derive (m : Mode) (d : Source L) : Except Error Layout := do
  if m = .id then throw .ordinary
  match d with
  | .higher .. => throw .paths
  | .total _ => return ⟨[.flat], [⟨"point", [(.id, 0)]⟩]⟩
  | .cubes _ name modes =>
    return ⟨[.flat], [⟨name, modes.map (fun ν => (ν, 0))⟩]⟩
  | .points c modes =>
    let s := c.data
    if recursive s then throw .recursive
    if m = .sharp ∧ s.points.length ≠ 1 then throw .coproduct
    if s.indexed then throw .unsupported
    if !(s.points.map PointData.Point.name).Nodup then throw .signature
    let ks ← constructors s.parameters s.points modes
    return ⟨List.replicate s.parameters m ++ [.flat], ks⟩

/-- Newest first in the telescope. Each constructor is introduced
behind the matching lock at its original function type. -/
def ctorType (offset : Nat) (k : Constructor) : Tm :=
  let n := k.fields.length
  k.fields.zipIdx.foldr (fun ((ν, i), j) B =>
    .pi ν (.var (offset + 1 + i + j)) B) (.var (offset + n))

def bindings (m : Mode) (d : Layout) : Telescope :=
  (d.points.zipIdx.map fun (k,i) => (m, ctorType i k)).reverse ++
    [(m, .univ 0)] ++ d.params.map (fun ν => (ν, .univ 0))

inductive Motive where
  | constant (A : Tm)
  | family (B : Tm)
  deriving DecidableEq, Repr

def Motive.opened : Motive → Tm
  | .constant A => A.ren Nat.succ
  | .family B => B

structure Arm where
  name : String
  modes : List Mode
  body : Tm
  deriving DecidableEq, Repr

structure Input where
  subject : Tm
  motive : Motive
  arms : List Arm
  goal : Tm

/-- Build the constructor application in the full field telescope
and specialize the dependent motive to it. Old locals shift by n.
The constructor consumes fields at ν, the branch binds them at μ·ν. -/
def method (μ : Mode) (family slot : Nat) (B : Tm) (k : Constructor) (body : Tm) :
    Tm × Tm :=
  let n := k.fields.length
  let app := k.fields.zipIdx.foldl (fun f ((ν, _), j) =>
    Tm.app ν f (.var (n - 1 - j))) (.var (slot + n))
  let target := B.sub (fun
    | 0 => app
    | i+1 => .var (i+n))
  k.fields.zipIdx.foldr (fun ((ν, i), j) (t, T) =>
    let X := Tm.var (family + 1 + i + j)
    (Tm.lam (μ.comp ν) X t, Tm.pi (μ.comp ν) X T)) (body, target)

structure Method (Γ : Ctx) (m : Mode) (family slot : Nat) (B : Tm)
    (k : Constructor) (arms : List Arm) where
  arm : Arm
  found : arms.find? (fun a => a.name == k.name) = some arm
  modes : arm.modes = k.fields.map (fun f => m.comp f.1)
  formed : Has Γ (method m family slot B k arm.body).2 (.univ 0)
  body : Has Γ (method m family slot B k arm.body).1 (method m family slot B k arm.body).2

def buildMethod (Γ : Ctx) (m : Mode) (family slot : Nat) (B : Tm)
    (k : Constructor) (arms : List Arm) :
    Except Error (Method Γ m family slot B k arms) := do
  match found : arms.find? (fun a => a.name == k.name) with
  | none => throw .branches
  | some arm =>
    if modes : arm.modes = k.fields.map (fun f => m.comp f.1) then
      let pair := method m family slot B k arm.body
      if ok : infer Γ pair.2 = some (.univ 0) then
        if body : infer Γ pair.1 = some pair.2 then
          return ⟨arm, found, modes, infer_sound ok, infer_sound body⟩
        else throw .body
      else throw .motive
    else throw .fields

/-- In the cube schemas the fixed J is private to domain positions.
Only rigid applications, introductions and Π signatures are exposed
in the first-order input. In particular one cannot pass J to a function
on U or construct a term-level lambda computing a cube. -/
def layered (i : Nat) : Tm → Bool
  | .var j => i != j
  | .univ _ | .unitType | .unit => true
  | .pi _ A B => (decide (A = .var i) || layered i A) && layered (i+1) B
  | .box _ A | .intro _ A => layered i A
  | .app _ f a => layered i f && layered i a
  | _ => false

def prefixLayers (base : Nat) : Telescope → Bool
  | [] => true
  | (_, A) :: rest => layered (base + rest.length) A && prefixLayers base rest

def cubeSource : Source L → Bool
  | .total .. | .cubes .. => true
  | _ => false

def layers (src : Source L) (locals : Telescope) (s : Input) : Bool :=
  let i := 2 + locals.length
  !cubeSource src || (prefixLayers 2 locals && layered i s.subject &&
    layered (i+1) s.motive.opened && layered i s.goal &&
    s.arms.all (fun a => layered (i + a.modes.length) a.body))

/-- The local telescope may refer to the generated opaque family
and point constants. No proposed constructor type is trusted. -/
structure Plan (src : Source L) (m : Mode) (locals : Telescope) (s : Input) where
  layout : Layout
  generated : derive m src = .ok layout
  sorted : layers src locals s
  ctx : Ctx
  built : build (locals ++ bindings m layout) = some ctx
  subject : Has (lock ctx m) s.subject (.var (locals.length + layout.points.length))
  motive : Has (extend ctx m (.var (locals.length + layout.points.length)))
    s.motive.opened (.univ 0)
  exactGoal : s.goal = s.motive.opened.sub (single s.subject)
  formed : Has ctx s.goal (.univ 0)
  coverage : (s.arms.map Arm.name).Perm (layout.points.map Constructor.name)
  methods : ∀ i : Fin layout.points.length, Method ctx m
    (locals.length + layout.points.length) (locals.length + layout.points.length - 1 - i.val)
    s.motive.opened layout.points[i] s.arms

def compile (src : Source L) (m : Mode) (locals : Telescope) (s : Input) :
    Except Error (Plan src m locals s) := do
  if sorted : layers src locals s then
    compileSorted src m locals s sorted
  else throw .layer
where
  compileSorted (src : Source L) (m : Mode) (locals : Telescope) (s : Input)
      (sorted : layers src locals s) : Except Error (Plan src m locals s) := do
  match g : derive m src with
  | .error e => throw e
  | .ok d =>
    match b : build (locals ++ bindings m d) with
    | none => throw .context
    | some Γ =>
      let f := locals.length + d.points.length
      let B := s.motive.opened
      if sub : infer (lock Γ m) s.subject = some (.var f) then
        if mot : infer (extend Γ m (.var f)) B = some (.univ 0) then
          if out : s.goal = B.sub (single s.subject) ∧ infer Γ s.goal = some (.univ 0) then
            if cov : (s.arms.map Arm.name).Perm (d.points.map Constructor.name) then
              let methods ← Patterns.gather (n := d.points.length) (F := fun i => Method Γ m f
                (f - 1 - i.val) B d.points[i] s.arms)
                (fun i => buildMethod Γ m f (f - 1 - i.val) B d.points[i] s.arms)
              return ⟨d, g, sorted, Γ, b, infer_sound sub, infer_sound mot, out.1,
                infer_sound out.2, cov, methods⟩
            else throw .branches
          else throw .result
        else throw .motive
      else throw .subject


theorem Plan.formed_context {src : Source L} {m locals s} (p : Plan src m locals s) :
    Formed p.ctx := build_sound p.built

/-- A neutral let with the identity outer lock. B lives over the
boxed scrutinee. The nested match is checked over its content, with
B opened on the freshly reboxed variable. -/
structure LetInput where
  value : Tm
  motive : Tm
  arms : List Arm
  goal : Tm

def LetInput.inner (a : LetInput) (m : Mode) : Input :=
  let opened := a.motive.sub (openBox m)
  ⟨.var 0, .family (opened.ren (fun i => if i = 0 then 0 else i+1)), a.arms, opened⟩

def letLayers (src : Source L) (locals : Telescope) (a : LetInput) : Bool :=
  let i := 2 + locals.length
  !cubeSource src || (layered i a.value && layered (i+1) a.motive && layered i a.goal)

structure LetPlan (src : Source L) (m : Mode) (locals : Telescope) (a : LetInput) where
  layout : Layout
  generated : derive m src = .ok layout
  ctx : Ctx
  built : build (locals ++ bindings m layout) = some ctx
  sorted : letLayers src locals a
  input : Has ctx a.value (.box m (.var (locals.length + layout.points.length)))
  motive : Has (extend ctx .id (.box m (.var (locals.length + layout.points.length))))
    a.motive (.univ 0)
  inner : Plan src m ((m, .var (locals.length + layout.points.length)) :: locals) (a.inner m)
  exactGoal : a.goal = a.motive.sub (single a.value)
  formed : Has ctx a.goal (.univ 0)

def compileLet (src : Source L) (m : Mode) (locals : Telescope) (a : LetInput) :
    Except Error (LetPlan src m locals a) := do
  match g : derive m src with
  | .error e => throw e
  | .ok d =>
    match b : build (locals ++ bindings m d) with
    | none => throw .context
    | some Γ =>
      let D := Tm.var (locals.length + d.points.length)
      if v : infer Γ a.value = some (.box m D) then
        if mot : infer (extend Γ .id (.box m D)) a.motive = some (.univ 0) then
          if out : a.goal = a.motive.sub (single a.value) ∧ infer Γ a.goal = some (.univ 0) then
            let body ← compile src m ((m, D) :: locals) (a.inner m)
            if sorted : letLayers src locals a then
              return ⟨d, g, Γ, b, sorted, infer_sound v, infer_sound mot, body, out.1, infer_sound out.2⟩
            else throw .layer
          else throw .result
        else throw .motive
      else throw .boxed

theorem LetPlan.inner_context {src : Source L} {m locals a} (p : LetPlan src m locals a) :
    p.inner.ctx = extend p.ctx m (.var (locals.length + p.layout.points.length)) := by
  have e : p.inner.layout = p.layout := by
    have g := p.inner.generated
    rw [p.generated] at g
    exact (Except.ok.inj g).symm
  have b := p.inner.built
  rw [e, List.cons_append, build, p.built] at b
  simp only [Option.bind_some] at b
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp b
  exact eq.symm

end Match

end RzkCore.Modal
