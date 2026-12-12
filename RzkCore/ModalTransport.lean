import RzkCore.ModalAscription

/-!
# Equality at a common ascribed type

Rzk fbd8b267 and 575d5954, TypeCheck/Judgements.hs (Pair, Second),
Eval.hs (SecondT) and Unify.hs (unifyTerms). The ordinary second
projection computes to the stored field. We compare their synthesized
fibers explicitly, keeping the raw typing and reduction rules exact.
-/

namespace RzkCore.Modal.Conversion

open Tm Layer FullVerify.Locked

/-- Type conversion transports an existing equation. The new computation
rule requires an ordinary pair and fixes the right endpoint to its field. -/
inductive AscribedEq (Γ : Ctx) : Tm → Tm → Tm → Nat → Prop where
  | exact {t r A i} : EqAt Γ t r A → Has Γ A (.univ i) → AscribedEq Γ t r A i
  | sndPair {D F a b i} :
      Has Γ (.pair .id D F a b) (.sigma .id D F) →
      EqAt Γ (F.sub (single (.fst (.pair .id D F a b)))) (F.sub (single a)) (.univ i) →
      AscribedEq Γ (.snd (.pair .id D F a b)) b (F.sub (single a)) i
  | symm {t r A i} : AscribedEq Γ r t A i → AscribedEq Γ t r A i
  | trans {t u r A i} :
      AscribedEq Γ t u A i → AscribedEq Γ u r A i → AscribedEq Γ t r A i
  | convert {t r A B i} :
      AscribedEq Γ t r A i → EqAt Γ A B (.univ i) → AscribedEq Γ t r B i

variable {Γ Δ : Ctx} {t r A B : Tm} {σ : Sub} {h i : Nat}

theorem AscribedEq.typed (p : AscribedEq Γ t r A i) :
    Ascribed Γ t A i ∧ Ascribed Γ r A i := by
  induction p with
  | exact e ty => exact ⟨⟨_, e.typed.1, .refl ty⟩, ⟨_, e.typed.2, .refl ty⟩⟩
  | sndPair pair fibers =>
    refine ⟨⟨_, .snd pair, fibers⟩, ?_⟩
    cases pair with
    | pair _ _ _ val => exact ⟨_, val, .refl fibers.typed.2⟩
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact ⟨l.1, r.2⟩
  | convert _ e ih => exact ⟨ih.1.convert e, ih.2.convert e⟩

theorem AscribedEq.refl (p : Ascribed Γ t A i) : AscribedEq Γ t t A i := by
  obtain ⟨_, ty, e⟩ := p
  exact .convert (.exact (.refl ty) e.typed.1) e

/-- First projection β supplies the fiber comparison, in both directions. -/
theorem AscribedEq.sndBeta {D F a b : Tm}
    (pair : Has Γ (.pair .id D F a b) (.sigma .id D F)) :
    ∃ i, AscribedEq Γ (.snd (.pair .id D F a b)) b (F.sub (single a)) i ∧
      AscribedEq Γ (.snd (.pair .id D F a b)) b
        (F.sub (single (.fst (.pair .id D F a b)))) i := by
  have fst : EqAt (lock Γ .id) (.fst (.pair .id D F a b)) a D := by
    rw [lock_id]
    exact .step (.beta (.fst pair) .fst)
  cases pair with
  | pair dom cod first second =>
    have fibers := EqAt.congr dom fst cod rfl
    have eq := AscribedEq.sndPair (.pair dom cod first second) fibers
    exact ⟨_, eq, eq.convert (.symm fibers)⟩

theorem AscribedEq.subst (p : AscribedEq Γ t r A i) (s : Admissible Γ Δ σ) :
    AscribedEq Δ (t.sub σ) (r.sub σ) (A.sub σ) i := by
  induction p with
  | exact e ty => exact .exact (e.subst s) (ty.subst s)
  | sndPair pair fibers =>
    rw [single_sub]
    refine .sndPair (pair.subst s) ?_
    simpa only [single_sub, sub] using fibers.subst s
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | convert _ e ih => exact .convert ih (e.subst s)

/-- A second projection trace converts the projected fiber to the stored
fiber. To compare at another type, supply a further conversion. -/
inductive TransportTrace where
  | exact (terms : Trace)
  | sndPair (fibers : Trace)
  | symm (p : TransportTrace)
  | trans (middle : Tm) (p q : TransportTrace)
  | convert (source : Tm) (p : TransportTrace) (types : Trace)
  deriving DecidableEq, Repr

/-- Keep each intermediate term, each type change and its bounded trace.
Even the exact case checks formation and height of the common type. -/
inductive TransportAt (h : Nat) (Γ : Ctx) : Tm → Tm → Tm → Nat → TransportTrace → Prop where
  | exact {t r A i p} :
      Bounded h Γ t r A p → Has Γ A (.univ i) → Safe h Γ A →
      TransportAt h Γ t r A i (.exact p)
  | sndPair {D F a b i p} :
      Has Γ (.pair .id D F a b) (.sigma .id D F) →
      Safe h Γ (.snd (.pair .id D F a b)) → Safe h Γ b →
      Bounded h Γ (F.sub (single (.fst (.pair .id D F a b)))) (F.sub (single a)) (.univ i) p →
      TransportAt h Γ (.snd (.pair .id D F a b)) b (F.sub (single a)) i (.sndPair p)
  | symm {t r A i p} :
      TransportAt h Γ r t A i p → TransportAt h Γ t r A i (.symm p)
  | trans {t u r A i p q} :
      TransportAt h Γ t u A i p → TransportAt h Γ u r A i q →
      TransportAt h Γ t r A i (.trans u p q)
  | convert {t r A B i p q} :
      TransportAt h Γ t r A i p → Bounded h Γ A B (.univ i) q →
      TransportAt h Γ t r B i (.convert A p q)

variable {tr : TransportTrace}

theorem TransportAt.eq (p : TransportAt h Γ t r A i tr) : AscribedEq Γ t r A i := by
  induction p with
  | exact e ty _ => exact .exact e.eqAt ty
  | sndPair pair _ _ fibers => exact .sndPair pair fibers.eqAt
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | convert _ e ih => exact .convert ih e.eqAt

theorem TypedAt.convert {p q : Trace} (ty : TypedAt h Γ t A i p)
    (e : Bounded h Γ A B (.univ i) q) : TypedAt h Γ t B i (.trans A p q) := by
  obtain ⟨_, a, f⟩ := ty.conversion
  exact ⟨ty.subject, _, a, .trans f e⟩

theorem TransportAt.typed (p : TransportAt h Γ t r A i tr) :
    ∃ l r', TypedAt h Γ t A i l ∧ TypedAt h Γ r A i r' := by
  induction p with
  | exact e ty safe =>
    have refl := Bounded.step (.same ty) safe safe
    exact ⟨_, _, ⟨e.safe.1, _, e.eqAt.typed.1, refl⟩, ⟨e.safe.2, _, e.eqAt.typed.2, refl⟩⟩
  | sndPair pair l r fibers =>
    have refl := Bounded.step (.same fibers.eqAt.typed.2) fibers.safe.2 fibers.safe.2
    cases pair with
    | pair dom cod first second =>
      exact ⟨_, _, ⟨l, _, .snd (.pair dom cod first second), fibers⟩, ⟨r, _, second, refl⟩⟩
  | symm _ ih =>
    obtain ⟨_, _, l, r⟩ := ih
    exact ⟨_, _, r, l⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_, _, l, _⟩ := ih₁
    obtain ⟨_, _, _, r⟩ := ih₂
    exact ⟨_, _, l, r⟩
  | convert _ e ih =>
    obtain ⟨_, _, l, r⟩ := ih
    exact ⟨_, _, l.convert e, r.convert e⟩

def checkTransport (h : Nat) (Γ : Ctx) (t r A : Tm) (i : Nat) : TransportTrace → Bool
  | .exact p =>
    decide (infer Γ A = some (.univ i)) && audit h Γ A && check h Γ t r A p
  | .sndPair p =>
    match t with
    | .snd (.pair .id D F a b) =>
      let pair := Tm.pair .id D F a b
      decide (r = b ∧ A = F.sub (single a) ∧ infer Γ pair = some (.sigma .id D F)) &&
        audit h Γ t && audit h Γ r && check h Γ (F.sub (single (.fst pair))) A (.univ i) p
    | _ => false
  | .symm p => checkTransport h Γ r t A i p
  | .trans u p q => checkTransport h Γ t u A i p && checkTransport h Γ u r A i q
  | .convert B p q => checkTransport h Γ t r B i p && check h Γ B A (.univ i) q

theorem checkTransport_sound (ok : checkTransport h Γ t r A i tr) :
    TransportAt h Γ t r A i tr := by
  induction tr generalizing t r A with
  | exact p =>
    simp only [checkTransport, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact .exact (check_sound ok.2) (infer_sound ok.1.1) (audit_sound ok.1.2)
  | sndPair p =>
    rw [checkTransport.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
    obtain ⟨rfl, rfl, ty, l, r, fibers⟩ := ok
    exact .sndPair (infer_sound ty) (audit_sound l) (audit_sound r) (check_sound fibers)
  | symm _ ih => exact .symm (ih ok)
  | trans _ _ _ ih₁ ih₂ =>
    rw [checkTransport, Bool.and_eq_true] at ok
    exact .trans (ih₁ ok.1) (ih₂ ok.2)
  | convert _ _ _ ih =>
    rw [checkTransport, Bool.and_eq_true] at ok
    exact .convert (ih ok.1) (check_sound ok.2)

structure Transport where
  locals : Telescope
  mode : Mode
  left : Tm
  right : Tm
  target : Tm
  level : Nat
  trace : TransportTrace

namespace Transport

def Valid (a : Transport) (h : Nat) : Prop :=
  ∃ Γ, build a.locals = some Γ ∧ ContextAt h a.locals Γ ∧
    TransportAt h (lock Γ a.mode) a.left a.right a.target a.level a.trace

def verify (a : Transport) (h : Nat) : Bool :=
  checkTelescope h a.locals && (build a.locals).any fun Γ =>
    checkTransport h (lock Γ a.mode) a.left a.right a.target a.level a.trace

variable {a : Transport}

theorem verify_sound (ok : a.verify h) : a.Valid h := by
  simp only [verify, Bool.and_eq_true, Option.any_eq_true] at ok
  obtain ⟨ctx, Γ, built, comparison⟩ := ok
  exact ⟨Γ, built, context_sound ctx built, checkTransport_sound comparison⟩

theorem Valid.sound (p : a.Valid h) :
    ∃ Γ, build a.locals = some Γ ∧ ContextAt h a.locals Γ ∧
      AscribedEq (lock Γ a.mode) a.left a.right a.target a.level ∧
      Safe h (lock Γ a.mode) a.left ∧ Safe h (lock Γ a.mode) a.right ∧
      Safe h (lock Γ a.mode) a.target ∧ a.level < h := by
  obtain ⟨Γ, built, ctx, checked⟩ := p
  obtain ⟨_, _, l, r⟩ := checked.typed
  exact ⟨Γ, built, ctx, checked.eq, l.subject, r.subject, l.sound.2⟩

end Transport
end RzkCore.Modal.Conversion
