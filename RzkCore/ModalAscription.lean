import RzkCore.ModalConversion
import RzkCore.MixedGuards

/-!
# Ascription and overlap by explicit modal conversion

Rzk fbd8b267 and 575d5954, TypeCheck/Judgements.hs and Unify.hs.
The type comparison is invariant and at one classifier. The typing
judgment below keeps the synthesized type as evidence. Synthesis itself
still has exact result types.
-/

namespace RzkCore.Modal.Conversion

open Layer FullVerify.Locked

variable {Γ Δ : Ctx} {t r A B : Tm} {σ : Tm.Sub} {h i : Nat}

/-- An explicit ascription has a typed subject and a type conversion. -/
def Ascribed (Γ : Ctx) (t A : Tm) (i : Nat) : Prop :=
  ∃ B, Has Γ t B ∧ EqAt Γ B A (.univ i)

theorem Ascribed.formed (ok : Ascribed Γ t A i) : Has Γ A (.univ i) := by
  obtain ⟨_, _, e⟩ := ok
  exact e.typed.2

theorem Ascribed.subst (ok : Ascribed Γ t A i) (p : Admissible Γ Δ σ) :
    Ascribed Δ (t.sub σ) (A.sub σ) i := by
  obtain ⟨B, a, e⟩ := ok
  exact ⟨B.sub σ, a.subst p, e.subst p⟩

theorem Ascribed.convert (ok : Ascribed Γ t A i) (e : EqAt Γ A B (.univ i)) :
    Ascribed Γ t B i := by
  obtain ⟨_, a, f⟩ := ok
  exact ⟨_, a, .trans f e⟩

/-- At an ordinary pair, second projection and the stored field can
synthesize distinct types. Comparing the first projection with its
value converts the entire fiber. This does not add a raw reduction
between terms of syntactically different types. -/
theorem Ascribed.sndPair {D F a b : Tm}
    (ty : Has Γ (.pair .id D F a b) (.sigma .id D F)) :
    ∃ j, Ascribed Γ (.snd (.pair .id D F a b)) (F.sub (Tm.single a)) j ∧
      Ascribed Γ b (F.sub (Tm.single (.fst (.pair .id D F a b)))) j := by
  have fst : EqAt (lock Γ .id) (.fst (.pair .id D F a b)) a D := by
    rw [lock_id]
    exact .step (.beta (.fst ty) .fst)
  have snd := Has.snd ty
  cases ty with
  | pair dom cod _ val =>
    have fibers := EqAt.congr dom fst cod rfl
    exact ⟨_, ⟨_, snd, fibers⟩, ⟨_, val, .symm fibers⟩⟩

structure TypedAt (h : Nat) (Γ : Ctx) (t A : Tm) (i : Nat) (tr : Trace) : Prop where
  subject : Safe h Γ t
  conversion : ∃ B, Has Γ t B ∧ Bounded h Γ B A (.univ i) tr

variable {tr : Trace}

theorem TypedAt.sound (ok : TypedAt h Γ t A i tr) :
    Ascribed Γ t A i ∧ Safe h Γ A ∧ i < h := by
  obtain ⟨B, ty, e⟩ := ok.conversion
  exact ⟨⟨B, ty, e.eqAt⟩, e.safe.2, of_decide_eq_true (e.safe.2.bound e.eqAt.typed.2)⟩

structure Ascription where
  locals : Telescope
  mode : Mode
  term : Tm
  target : Tm
  level : Nat
  trace : Trace

def Ascription.Valid (a : Ascription) (h : Nat) : Prop :=
  ∃ Γ, build a.locals = some Γ ∧ ContextAt h a.locals Γ ∧
    TypedAt h (lock Γ a.mode) a.term a.target a.level a.trace

def Ascription.verify (a : Ascription) (h : Nat) : Bool :=
  checkTelescope h a.locals && (build a.locals).any fun Γ =>
    let Θ := lock Γ a.mode
    audit h Θ a.term && (infer Θ a.term).any fun B =>
      check h Θ B a.target (.univ a.level) a.trace

theorem Ascription.verify_sound {a : Ascription} (ok : a.verify h) : a.Valid h := by
  simp only [verify, Bool.and_eq_true, Option.any_eq_true] at ok
  obtain ⟨ctx, Γ, built, term, B, inferred, comparison⟩ := ok
  exact ⟨Γ, built, context_sound ctx built, audit_sound term, B,
    infer_sound inferred, check_sound comparison⟩

end RzkCore.Modal.Conversion

namespace RzkCore.FullVerify.Mixed

open Modal Modal.Layer Modal.Conversion

/-- The arms share a synthesized type. Conversion of that type and
agreement of the terms are independent traces under the split lock. -/
structure ConvertedSplit where
  locals : Telescope
  cubes : Cubes
  mode : Mode
  premise : Formula
  source : Tm
  target : Tm
  level : Nat
  left : Arm
  right : Arm
  cover : Guard.Cert
  types : Trace
  agreement : Trace
  leftPoint : List Bool
  rightPoint : List Bool

namespace ConvertedSplit

variable {s : ConvertedSplit} {h : Nat}

/-- Use the left representative at the source type on both faces to
replay the original mixed guard checks. All face and domain data and
their certificates stay in place. A separate bounded comparison checks
the actual right term in the same context. -/
def lower (s : ConvertedSplit) : Split :=
  ⟨s.locals, s.cubes, s.mode, s.premise, s.source, s.left,
    {s.right with term := s.left.term}, s.cover, .same, none⟩

/-- A single Boolean row witnesses the premise and this face together.
The two arms may use different rows. Even an empty bit list denotes a
singleton probe (all false), never a vacuous empty probe. -/
def reachable (p f : Formula) (bits : List Bool) : Bool :=
  let v : Row := fun i => bits[i]?.getD false
  p.holds [v] && f.holds [v]

structure Valid (h : Nat) (s : ConvertedSplit) : Prop where
  guards : Mixed.Valid h s.lower
  left : reachable s.premise s.left.face s.leftPoint
  right : reachable s.premise s.right.face s.rightPoint
  traces : ∃ Γ, build s.locals = some Γ ∧ Locked.ContextAt h s.locals Γ ∧
    Bounded h (lock Γ s.mode) s.left.term s.right.term s.source s.agreement ∧
    Bounded h (lock Γ s.mode) s.source s.target (.univ s.level) s.types

theorem Valid.arms (ok : Valid h s) :
    ∃ Γ, build s.locals = some Γ ∧ Locked.ContextAt h s.locals Γ ∧
      TypedAt h (lock Γ s.mode) s.left.term s.target s.level s.types ∧
      TypedAt h (lock Γ s.mode) s.right.term s.target s.level s.types ∧
      EqAt (lock Γ s.mode) s.left.term s.right.term s.source := by
  obtain ⟨Γ, b, ctx, terms, types⟩ := ok.traces
  exact ⟨Γ, b, ctx, ⟨terms.safe.1, s.source, terms.eqAt.typed.1, types⟩,
    ⟨terms.safe.2, s.source, terms.eqAt.typed.2, types⟩, terms.eqAt⟩

theorem Valid.covered (ok : Valid h s) {V : List Row} (i : Guard.Inside s.mode V)
    (hp : s.premise.holds V) :
    (s.left.face.holds V ∧ s.left.domain.holds V) ∨
    (s.right.face.holds V ∧ s.right.domain.holds V) :=
  ok.guards.covered i hp

private def checkFace (p f : Formula) (bits : List Bool) (err : Cases.Error) :
    Except Locked.Error (PLift (reachable p f bits = true)) :=
  if ok : reachable p f bits then .ok ⟨ok⟩ else .error (.split err)

def verify (h : Nat) (s : ConvertedSplit) : Except Locked.Error (PLift (Valid h s)) := do
  let guards ← Mixed.verify h s.lower
  let left ← checkFace s.premise s.left.face s.leftPoint .left
  let right ← checkFace s.premise s.right.face s.rightPoint .right
  match built : build s.locals with
  | none => throw .context
  | some Γ =>
    let Θ := lock Γ s.mode
    if ctx : Locked.checkTelescope h s.locals then
      if types : check h Θ s.source s.target (.univ s.level) s.types then
        if terms : check h Θ s.left.term s.right.term s.source s.agreement then
          return ⟨guards.down, left.down, right.down, Γ, built, Locked.context_sound ctx built,
            check_sound terms, check_sound types⟩
        else throw (.split .overlap)
      else throw .comparison
    else throw .height

end ConvertedSplit
end RzkCore.FullVerify.Mixed
