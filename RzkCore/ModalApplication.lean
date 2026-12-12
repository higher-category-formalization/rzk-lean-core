import RzkCore.ModalAscription

/-!
# Applying a consumer to an ascribed argument

Rzk fbd8b267 and 575d5954, TypeCheck/Judgements.hs (App, TypeAsc).
Check the annotation against the synthesized argument type and then
against the inferred Pi domain, both under the binder lock. Ascriptions
erase to their subject in Modal.Tm. Raw Has.app still requires exact
domain equality.
-/

namespace RzkCore.Modal.Conversion

open Tm Layer FullVerify.Locked

/-- Conversion does not give an exact substitution for the Pi binder.
Require the instantiated codomain to form independently at the original
codomain level. The domain is formed by the ascription. -/
inductive Applied : Ctx → Tm → Tm → Prop where
  | app {Γ m f D B a i j} :
      Has Γ f (.pi m D B) → Has (extend Γ m D) B (.univ j) →
      Ascribed (lock Γ m) a D i → Has Γ (B.sub (single a)) (.univ j) →
      Applied Γ (.app m f a) (B.sub (single a))

variable {Γ Δ : Ctx} {t R : Tm} {σ : Sub}

theorem Applied.formed (p : Applied Γ t R) : ∃ j, Has Γ R (.univ j) := by
  cases p with
  | app _ _ _ formed => exact ⟨_, formed⟩

theorem Applied.subst (p : Applied Γ t R) (s : Admissible Γ Δ σ) :
    Applied Δ (t.sub σ) (R.sub σ) := by
  cases p with
  | app fn body arg formed =>
    rw [single_sub]
    refine .app (fn.subst s) (body.subst (s.bind _ _)) (arg.subst (s.under _)) ?_
    rw [← single_sub]
    exact formed.subst s

structure Application where
  locals : Telescope
  mode : Mode
  fn : Tm
  binder : Mode
  arg : Tm
  annotation : Tm
  level : Nat
  input : Trace
  consumer : Trace
  result : Tm

namespace Application

def term (a : Application) := Tm.app a.binder a.fn a.arg

/-- Audit the pieces separately. Auditing the whole erased application
would require the argument to synthesize the exact domain. -/
structure Checked (a : Application) (h : Nat) (Γ : Ctx) (D B : Tm) (j : Nat) : Prop where
  fn : Has Γ a.fn (.pi a.binder D B)
  fnSafe : Safe h Γ a.fn
  piSafe : Safe h Γ (.pi a.binder D B)
  body : Has (extend Γ a.binder D) B (.univ j)
  input : TypedAt h (lock Γ a.binder) a.arg a.annotation a.level a.input
  consumer : Bounded h (lock Γ a.binder) a.annotation D (.univ a.level) a.consumer
  output : a.result = B.sub (single a.arg)
  formed : Has Γ a.result (.univ j)
  resultSafe : Safe h Γ a.result

def Valid (a : Application) (h : Nat) : Prop :=
  ∃ Γ, build a.locals = some Γ ∧ ContextAt h a.locals Γ ∧
    ∃ D B j, a.Checked h (lock Γ a.mode) D B j

variable {a : Application} {h j : Nat} {D B : Tm}

theorem Checked.pi (p : a.Checked h Γ D B j) :
    Has Γ (.pi a.binder D B) (.univ (max a.level j)) ∧ max a.level j < h := by
  have formed := Has.pi p.consumer.eqAt.typed.2 p.body
  exact ⟨formed, of_decide_eq_true (p.piSafe.bound formed)⟩

theorem Checked.applied (p : a.Checked h Γ D B j) : Applied Γ a.term a.result := by
  rw [p.output]
  exact .app p.fn p.body (p.input.sound.1.convert p.consumer.eqAt) (p.output ▸ p.formed)

theorem Valid.sound (p : a.Valid h) :
    ∃ Γ, build a.locals = some Γ ∧ ContextAt h a.locals Γ ∧
      Applied (lock Γ a.mode) a.term a.result ∧ Safe h (lock Γ a.mode) a.result ∧
      ∃ j, j < h ∧ Has (lock Γ a.mode) a.result (.univ j) := by
  obtain ⟨Γ, built, ctx, D, B, j, checked⟩ := p
  exact ⟨Γ, built, ctx, checked.applied, checked.resultSafe, j,
    of_decide_eq_true (checked.resultSafe.bound checked.formed), checked.formed⟩

def verify (a : Application) (h : Nat) : Bool :=
  checkTelescope h a.locals && (build a.locals).any fun Γ =>
    let Θ := lock Γ a.mode
    match infer Θ a.fn with
    | some (.pi m D B) =>
      let Ψ := lock Θ m
      decide (m = a.binder ∧ a.result = B.sub (single a.arg)) &&
        audit h Θ a.fn && audit h Θ (.pi m D B) &&
        audit h Ψ a.arg && audit h Θ a.result &&
        ((Modal.level (infer (extend Θ m D) B)).any fun j =>
          decide (infer Θ a.result = some (.univ j))) &&
        (infer Ψ a.arg).any fun A =>
          check h Ψ A a.annotation (.univ a.level) a.input &&
          check h Ψ a.annotation D (.univ a.level) a.consumer
    | _ => false

theorem verify_sound (ok : a.verify h) : a.Valid h := by
  simp only [verify, Bool.and_eq_true, Option.any_eq_true] at ok
  obtain ⟨ctx, Γ, built, good⟩ := ok
  split at good <;> try contradiction
  simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq, level_iff,
    and_assoc] at good
  obtain ⟨rfl, output, fn, pi, arg, result, ⟨j, body, formed⟩, A, ty, input, consumer⟩ := good
  exact ⟨Γ, built, context_sound ctx built, _, _, j, infer_sound (by assumption),
    audit_sound fn, audit_sound pi, infer_sound body,
    ⟨audit_sound arg, A, infer_sound ty, check_sound input⟩,
    check_sound consumer, output, infer_sound formed, audit_sound result⟩

end Application
end RzkCore.Modal.Conversion
