import RzkCore.ModalAscription

/-!
# Source admission for binary mixed splits

Rzk fbd8b267 and 575d5954, TypeCheck/Judgements.hs:929–940 and
TypeCheck/Eval.hs:971–982. At a recOR site each original face must
meet the ambient premise unless the premise itself is contradictory.
The raw guard judgment also serves synthetic coverage problems, so
this extra check belongs to the source command.
-/

namespace RzkCore.FullVerify.Mixed

open Modal

inductive GuardAdmission where
  | points (left right : List Bool)
  | impossible (cert : Guard.Cert)

structure SourceSplit where
  raw : Split
  admission : GuardAdmission

/-- A single contradiction proof must work after forgetting explicit
sharp assumptions. This is sufficient in all three views. -/
def GuardAdmission.Valid (s : Split) : GuardAdmission → Prop
  | .points l r =>
    ConvertedSplit.reachable s.premise s.left.face l ∧
    ConvertedSplit.reachable s.premise s.right.face r
  | .impossible c => Guard.replay false s.premise.localHyp .bot c

private theorem forgetSharp (p : Formula) : Across p.guard p.localHyp := by
  intro V
  induction p with
  | top | bot | atom => exact id
  | sharp => exact fun _ => rfl
  | both _ _ a b | either _ _ a b =>
    simp only [Formula.guard, Formula.localHyp, Guard.holds, Bool.and_eq_true, Bool.or_eq_true]
    grind

namespace SourceSplit

structure Valid (h : Nat) (s : SourceSplit) : Prop where
  guards : Mixed.Valid h s.raw
  admission : s.admission.Valid s.raw

def Impossible (p : Formula) : Prop :=
  ∀ V, ¬ p.holds V ∧ ¬ p.atVertex.holds V ∧ ¬ p.localHyp.holds V

def Live (p : Formula) (a : Arm) : Prop :=
  ∃ v : Row, p.holds [v] ∧ a.face.holds [v] ∧ a.domain.holds [v]

variable {h : Nat} {s : SourceSplit}

/-- The two singleton probes need not agree. At each witness the
original availability check supplies the corresponding domain. -/
theorem Valid.admitted (ok : Valid h s) :
    Impossible s.raw.premise ∨
    (Live s.raw.premise s.raw.left ∧ Live s.raw.premise s.raw.right) := by
  have a := ok.admission
  cases e : s.admission with
  | impossible c =>
    rw [e, GuardAdmission.Valid] at a
    left
    intro V
    have absurd : ¬ s.raw.premise.localHyp.holds V := by
      intro p
      have bot := Guard.replay_sound a V (by intro h; contradiction) p
      cases bot
    exact ⟨fun p => absurd (forgetSharp _ V ((s.raw.premise.exact V).trans p)),
      fun p => absurd (s.raw.premise.weaken V p), absurd⟩
  | points l r =>
    rw [e, GuardAdmission.Valid] at a
    obtain ⟨_, g⟩ := ok.guards.checked
    obtain ⟨pl, fl⟩ := Bool.and_eq_true_iff.mp a.1
    obtain ⟨pr, fr⟩ := Bool.and_eq_true_iff.mp a.2
    right
    refine ⟨⟨_, pl, fl, ?_⟩, ⟨_, pr, fr, ?_⟩⟩
    · exact (s.raw.left.domain.exact _).symm.trans (g.valid.left.2.valid _ (fun _ => ⟨_, rfl⟩)
        (Bool.and_eq_true_iff.mpr ⟨(s.raw.premise.exact _).trans pl,
          (s.raw.left.face.exact _).trans fl⟩))
    · exact (s.raw.right.domain.exact _).symm.trans (g.valid.right.2.valid _ (fun _ => ⟨_, rfl⟩)
        (Bool.and_eq_true_iff.mpr ⟨(s.raw.premise.exact _).trans pr,
          (s.raw.right.face.exact _).trans fr⟩))

private def checkAdmission (s : Split) (a : GuardAdmission) :
    Except Locked.Error (PLift (a.Valid s)) :=
  match a with
  | .points l r =>
    if left : ConvertedSplit.reachable s.premise s.left.face l then
      if right : ConvertedSplit.reachable s.premise s.right.face r then
        .ok ⟨left, right⟩
      else .error (.split .right)
    else .error (.split .left)
  | .impossible c =>
    if empty : Guard.replay false s.premise.localHyp .bot c then .ok ⟨empty⟩
    else .error .context

def verify (h : Nat) (s : SourceSplit) : Except Locked.Error (PLift (Valid h s)) := do
  let guards ← Mixed.verify h s.raw
  let admitted ← checkAdmission s.raw s.admission
  return ⟨guards.down, admitted.down⟩

theorem verify_sound (ok : (verify h s).isOk) : Valid h s := by
  cases e : verify h s with
  | error => rw [e] at ok; cases ok
  | ok p => exact p.down

end SourceSplit
end RzkCore.FullVerify.Mixed
