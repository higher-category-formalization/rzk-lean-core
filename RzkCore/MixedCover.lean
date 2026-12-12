import RzkCore.ModalAscription

/-!
# Nonempty finite covers for mixed modal recOR

Rzk fbd8b267 and 575d5954, TypeCheck/Judgements.hs (checkRecOrAgainst)
and TypeCheck/Unify.hs (checkCoherence). We use a sufficient condition
for agreement on all overlaps. Every arm compares with the first in the
ambient locked context at a shared source type. One further comparison
ascribes every arm to the target. This fragment requires a Boolean point
on each face under the premise and does not prune vacuous restrictions.
-/

namespace RzkCore.FullVerify.Mixed

open Modal Modal.Layer Modal.Conversion

structure Branch extends Arm where
  point : List Bool
  agreement : Trace

structure Cover where
  locals : Telescope
  cubes : Cubes
  mode : Mode
  premise : Formula
  source : Tm
  target : Tm
  level : Nat
  first : Branch
  rest : List Branch
  cover : Guard.Cert
  types : Trace

namespace Cover

def arms (s : Cover) := s.first :: s.rest

/-- Right-associated disjunction with no extra bottom summand. -/
def union (a : Branch) : List Branch → Formula
  | [] => a.face
  | b :: bs => .either a.face (union b bs)

def restFace (s : Cover) : Formula :=
  match s.rest with
  | [] => s.first.face
  | b :: bs => union b bs

/-- Project just the coverage problem. Conjoining top to the premise
lets the two synthetic domains use projections even under localHyp,
without enumerating any cube coordinates. -/
def lower (s : Cover) : Split :=
  let arm (f : Formula) : Arm := ⟨f, .top, s.first.term, .fst (.snd .same)⟩
  ⟨s.locals, s.cubes, s.mode, .both s.premise .top, s.source,
    arm s.first.face, arm s.restFace, .fst s.cover, .same, none⟩

/-- Independently replay the actual arm at its source. The left
availability problem projects to precisely (premise ∧ face) ⇒ domain
in each of the locked, vertex and local views. The right arm only
discharges the auxiliary coverage problem. -/
def individual (s : Cover) (a : Branch) : Split :=
  ⟨s.locals, s.cubes, s.mode, .top, s.source,
    ⟨.both s.premise a.face, a.domain, a.term, .snd a.available⟩,
    ⟨.top, .top, a.term, .snd .same⟩, .inr .same, .same, none⟩

structure CheckedArm (h : Nat) (s : Cover) (Γ : Ctx) (a : Branch) : Prop where
  domain : Mixed.Valid h (s.individual a)
  point : ConvertedSplit.reachable s.premise a.face a.point
  agreement : Bounded h (lock Γ s.mode) s.first.term a.term s.source a.agreement

structure Valid (h : Nat) (s : Cover) : Prop where
  guards : Mixed.Valid h s.lower
  traces : ∃ Γ, build s.locals = some Γ ∧ Locked.ContextAt h s.locals Γ ∧
    Bounded h (lock Γ s.mode) s.source s.target (.univ s.level) s.types ∧
    ∀ a ∈ s.arms, CheckedArm h s Γ a

variable {h : Nat} {s : Cover} {a : Branch} {V : List Row}

/-- The comparison through the first arm gives a bounded trace even
between two distinct nonrepresentative arms. -/
theorem Valid.bounded (ok : Valid h s) {Γ : Ctx} (built : build s.locals = some Γ)
    {b : Branch} (ha : a ∈ s.arms) (hb : b ∈ s.arms) :
    Bounded h (lock Γ s.mode) a.term b.term s.source
      (.trans s.first.term (.symm a.agreement) b.agreement) := by
  obtain ⟨Δ, found, _, _, all⟩ := ok.traces
  cases Option.some.inj (found.symm.trans built)
  exact .trans (.symm (all a ha).agreement) (all b hb).agreement

/-- All arms and pairwise comparisons use the same context, height,
lock, source and conversion to the target. -/
theorem Valid.arms (ok : Valid h s) :
    ∃ Γ, build s.locals = some Γ ∧ Locked.ContextAt h s.locals Γ ∧
      Locked.available h (lock Γ s.mode) s.source = true ∧
      (∀ a ∈ s.arms, Has (lock Γ s.mode) a.term s.source ∧
        TypedAt h (lock Γ s.mode) a.term s.target s.level s.types ∧
        Ascribed (lock Γ s.mode) a.term s.target s.level) ∧
      ∀ a ∈ s.arms, ∀ b ∈ s.arms, EqAt (lock Γ s.mode) a.term b.term s.source := by
  obtain ⟨Γ, built, ctx, types, all⟩ := ok.traces
  refine ⟨Γ, built, ctx, (all s.first (.head _)).agreement.availableType, ?_,
    fun _ ha _ hb => (ok.bounded built ha hb).eqAt⟩
  intro a ha
  have e := (all a ha).agreement
  have t : TypedAt h (lock Γ s.mode) a.term s.target s.level s.types :=
    ⟨e.safe.2, s.source, e.eqAt.typed.2, types⟩
  exact ⟨e.eqAt.typed.2, t, t.sound.1⟩

theorem Valid.individual (ok : Valid h s) (ha : a ∈ s.arms) :
    Mixed.Valid h (s.individual a) := by
  obtain ⟨_, _, _, _, all⟩ := ok.traces
  exact (all a ha).domain

theorem Valid.available (ok : Valid h s) (ha : a ∈ s.arms)
    (i : Guard.Inside s.mode V) (p : s.premise.holds V) (f : a.face.holds V) :
    a.domain.holds V := by
  obtain ⟨_, checked⟩ := (ok.individual ha).checked
  have prem := (s.premise.exact V).trans p
  have face := (a.face.exact V).trans f
  exact (a.domain.exact V).symm.trans (checked.valid.left.2.valid V i
    (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨prem, face⟩⟩))

/-- The supplied point exhibits a nonempty probe even for an empty
bit list. Its arm is available there. -/
theorem Valid.reachable (ok : Valid h s) (ha : a ∈ s.arms) :
    let v : Row := fun i => a.point[i]?.getD false
    s.premise.holds [v] ∧ a.face.holds [v] ∧ a.domain.holds [v] := by
  obtain ⟨_, _, _, _, all⟩ := ok.traces
  obtain ⟨p, f⟩ := Bool.and_eq_true_iff.mp (all a ha).point
  exact ⟨p, f, ok.available ha (fun _ => ⟨_, rfl⟩) p f⟩

private theorem member (P : Formula → Prop)
    (either : ∀ f g, P (.either f g) ↔ P f ∨ P g)
    (covered : P s.first.face ∨ P s.restFace) :
    ∃ a ∈ s.arms, P a.face := by
  have pick (a : Branch) (as : List Branch) (u : P (union a as)) :
      ∃ b ∈ a :: as, P b.face := by
    induction as generalizing a with
    | nil => exact ⟨a, .head _, u⟩
    | cons b bs ih =>
      rcases (either _ _).mp u with f | rest
      · exact ⟨a, .head _, f⟩
      · obtain ⟨c, hc, pf⟩ := ih b rest
        exact ⟨c, .tail _ hc, pf⟩
  rcases covered with f | rest
  · exact ⟨s.first, .head _, f⟩
  unfold arms
  unfold restFace at rest
  cases e : s.rest with
  | nil => rw [e] at rest; exact ⟨s.first, .head _, rest⟩
  | cons b bs =>
    rw [e] at rest
    obtain ⟨c, hc, pf⟩ := pick b bs rest
    exact ⟨c, .tail _ hc, pf⟩

theorem Valid.covered (ok : Valid h s) (i : Guard.Inside s.mode V)
    (p : s.premise.holds V) :
    ∃ a ∈ s.arms, a.face.holds V ∧ a.domain.holds V := by
  have cov := ok.guards.covered i (Bool.and_eq_true_iff.mpr ⟨p, rfl⟩)
  obtain ⟨a, ha, f⟩ := member (s := s) (fun q => q.holds V)
    (fun _ _ => Bool.or_eq_true_iff) (cov.imp And.left And.left)
  exact ⟨a, ha, f, ok.available ha i p f⟩

theorem Valid.vertexAvailable (ok : Valid h s) (ha : a ∈ s.arms)
    (p : s.premise.atVertex.holds V) (f : a.face.atVertex.holds V) :
    a.domain.atVertex.holds V :=
  (ok.individual ha).vertex.left V
    (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨p, f⟩⟩)

theorem Valid.localAvailable (ok : Valid h s) (ha : a ∈ s.arms)
    (p : s.premise.localHyp.holds V) (f : a.face.localHyp.holds V) :
    a.domain.atVertex.holds V :=
  (ok.individual ha).localUse.left V
    (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨p, f⟩⟩)

theorem Valid.vertexCovered (ok : Valid h s) (v : Vertex s.cubes V)
    (p : s.premise.atVertex.holds V) :
    ∃ a ∈ s.arms, a.face.atVertex.holds V ∧ a.domain.atVertex.holds V := by
  have cov := ok.guards.vertex.coverage V v (Bool.and_eq_true_iff.mpr ⟨p, rfl⟩)
  obtain ⟨a, ha, f⟩ := member (s := s) (fun q => q.atVertex.holds V)
    (fun _ _ => Bool.or_eq_true_iff) (Bool.or_eq_true_iff.mp cov)
  exact ⟨a, ha, f, ok.vertexAvailable ha p f⟩

theorem Valid.localCovered (ok : Valid h s) (v : Vertex s.cubes V)
    (p : s.premise.localHyp.holds V) :
    ∃ a ∈ s.arms, a.face.atVertex.holds V ∧ a.domain.atVertex.holds V := by
  have cov := ok.guards.localUse.coverage V v (Bool.and_eq_true_iff.mpr ⟨p, rfl⟩)
  obtain ⟨a, ha, f⟩ := member (s := s) (fun q => q.atVertex.holds V)
    (fun _ _ => Bool.or_eq_true_iff) (Bool.or_eq_true_iff.mp cov)
  exact ⟨a, ha, f, ok.localAvailable ha p (a.face.weaken V f)⟩

private def checkArms (h : Nat) (s : Cover) (Γ : Ctx) (as : List Branch) :
    Except Locked.Error (PLift (∀ a ∈ as, CheckedArm h s Γ a)) :=
  match as with
  | [] => .ok ⟨by simp⟩
  | a :: tail => do
    let domain ← Mixed.verify h (s.individual a)
    if point : ConvertedSplit.reachable s.premise a.face a.point then
      if e : check h (lock Γ s.mode) s.first.term a.term s.source a.agreement then
        let rest ← checkArms h s Γ tail
        have head : CheckedArm h s Γ a := ⟨domain.down, point, check_sound e⟩
        return ⟨fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq ▸ head) (rest.down b)⟩
      else throw (.split .overlap)
    else throw (.split .left)

def verify (h : Nat) (s : Cover) : Except Locked.Error (PLift (Valid h s)) := do
  let guards ← Mixed.verify h s.lower
  match built : build s.locals with
  | none => throw .context
  | some Γ =>
    if ctx : Locked.checkTelescope h s.locals then
      if types : check h (lock Γ s.mode) s.source s.target (.univ s.level) s.types then
        let all ← checkArms h s Γ s.arms
        return ⟨guards.down, Γ, built, Locked.context_sound ctx built, check_sound types, all.down⟩
      else throw .comparison
    else throw .height

theorem verify_sound (ok : (verify h s).isOk) : Valid h s := by
  cases e : verify h s with
  | error => rw [e] at ok; cases ok
  | ok p => exact p.down

end Cover
end RzkCore.FullVerify.Mixed
