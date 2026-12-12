import RzkCore.LockedReplay

/-!
# Typed modal conversion by explicit traces

Take the equivalence closure of modal comparison and right-adjoint
reboxing, and close it under substitution into a typed term. The extra
variable may occur any number of times, including under binders. Both
instances must still have the same syntactic type. This does not add
conversion to type synthesis.

The unbounded judgment is stable under admissible substitution. Finite
height is a separate condition on the whole trace, since substitution
can introduce terms that require a larger height.
-/

namespace RzkCore.Modal.Conversion

open Tm Layer FullVerify.Locked

/-- Canonical reboxing in happy-modal-basics.rzk (Rzk fbd8b267 and
575d5954). The constant motive is weakened past the boxed binder.
The let checks v under e and binds the content at e.comp m, which
must be accessible under m. The right endpoint checks v in Γ itself.
The right-adjoint restriction follows extractModal in Eval.hs and
isRA in Context.hs. A substituted v need no longer be neutral. -/
def rebox (e m : Mode) (D v : Tm) : Tm :=
  .letM e m D ((Tm.box m D).ren Nat.succ) v (.intro m (.var 0))

theorem rebox_sub (e m : Mode) (D v : Tm) (s : Sub) :
    (rebox e m D v).sub s = rebox e m (D.sub s) (v.sub s) := by
  simp only [rebox, sub, ren, shift_up, up]

/-- For ordinary Π and Σ, compare the two open codomains under the
same declaration, as in TypeFunT and TypeSigmaT (Unify.hs, fbd8b267
and 575d5954). Here the domains must coincide syntactically. Formation
uses Has.pi and Has.sigma, with a single universe for the two bodies. -/
inductive EqAt : Ctx → Tm → Tm → Tm → Prop where
  | step {Γ t r A} : Comparison Γ t r A → EqAt Γ t r A
  | eta {Γ e m D v} :
      (leftAdjoint m).isSome → Has Γ (rebox e m D v) (.box m D) → Has Γ v (.box m D) →
      EqAt Γ (rebox e m D v) v (.box m D)
  | symm {Γ t r A} : EqAt Γ r t A → EqAt Γ t r A
  | trans {Γ t u r A} : EqAt Γ t u A → EqAt Γ u r A → EqAt Γ t r A
  | pi {Γ m D i B C j} :
      Has (lock Γ m) D (.univ i) → EqAt (extend Γ m D) B C (.univ j) →
      EqAt Γ (.pi m D B) (.pi m D C) (.univ (max i j))
  | sigma {Γ m D i B C j} :
      Has (lock Γ m) D (.univ i) → EqAt (extend Γ m D) B C (.univ j) →
      EqAt Γ (.sigma m D B) (.sigma m D C) (.univ (max i j))
  | lam {Γ m D i b c B} :
      Has (lock Γ m) D (.univ i) → EqAt (extend Γ m D) b c B →
      EqAt Γ (.lam m D b) (.lam m D c) (.pi m D B)
  | letM {Γ e m D B v b c A} :
      Has Γ (.letM e m D B v b) A →
      EqAt (extend Γ (e.comp m) D) b c (B.sub (openBox m)) →
      EqAt Γ (.letM e m D B v b) (.letM e m D B v c) A
  | congr {Γ m a b D i body B} :
      Has (lock Γ m) D (.univ i) → EqAt (lock Γ m) a b D →
      Has (extend Γ m D) body B → B.sub (single a) = B.sub (single b) →
      EqAt Γ (body.sub (single a)) (body.sub (single b)) (B.sub (single a))

section
variable {Γ Δ : Ctx} {t r A : Tm} {s : Sub}

theorem EqAt.refl (p : Has Γ t A) : EqAt Γ t t A := .step (.same p)

theorem EqAt.typed (p : EqAt Γ t r A) : Has Γ t A ∧ Has Γ r A := by
  induction p with
  | step cmp => exact cmp.typed
  | eta _ left right => exact ⟨left, right⟩
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact ⟨l.1, r.2⟩
  | pi dom _ ih => exact ⟨.pi dom ih.1, .pi dom ih.2⟩
  | sigma dom _ ih => exact ⟨.sigma dom ih.1, .sigma dom ih.2⟩
  | lam dom _ ih => exact ⟨.lam dom ih.1, .lam dom ih.2⟩
  | letM left _ ih =>
    refine ⟨left, ?_⟩
    cases left with
    | letM dom motive value _ => exact .letM dom motive value ih.2
  | congr _ _ body same ih =>
    exact ⟨body.subst (.one ih.1), same.symm ▸ body.subst (.one ih.2)⟩

theorem EqAt.subst (p : EqAt Γ t r A) (σ : Admissible Γ Δ s) :
    EqAt Δ (t.sub s) (r.sub s) (A.sub s) := by
  induction p generalizing Δ s with
  | step cmp => exact .step (cmp.subst σ)
  | eta adj left right =>
    rw [rebox_sub]
    exact .eta adj (by rw [← rebox_sub]; exact left.subst σ) (right.subst σ)
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ l r => exact .trans (l σ) (r σ)
  | pi dom _ ih => exact .pi (dom.subst (σ.under _)) (ih (σ.bind _ _))
  | sigma dom _ ih => exact .sigma (dom.subst (σ.under _)) (ih (σ.bind _ _))
  | lam dom _ ih => exact .lam (dom.subst (σ.under _)) (ih (σ.bind _ _))
  | letM left _ ih =>
    refine .letM (left.subst σ) ?_
    rw [← open_sub]
    exact ih (σ.bind _ _)
  | congr dom _ body same ih =>
    simp only [single_sub]
    refine .congr (dom.subst (σ.under _)) (ih (σ.under _)) (body.subst (σ.bind _ _)) ?_
    rw [← single_sub, ← single_sub, same]

end

/-- A step is either reflexivity or one head β comparison. Eta checks canonical
reboxing at a right-adjoint mode. Π, Σ, lambda and modal let descend under
a shared binder with all annotations fixed.
General congruence supplies both terms to substitute, the binder declaration
and the open body. Its result type is synthesized in the extended context. -/
inductive Trace where
  | step
  | eta
  | symm (p : Trace)
  | trans (middle : Tm) (p q : Trace)
  | pi (p : Trace)
  | sigma (p : Trace)
  | lam (p : Trace)
  | letM (p : Trace)
  | congr (m : Mode) (left right holeType body : Tm) (p : Trace)
  deriving DecidableEq, Repr

/-- Every leaf and every substitution result is audited. Symmetry
reuses the two bounds in reverse order, and transitivity shares its
middle term between the two bounded premises. -/
inductive Bounded (h : Nat) : Ctx → Tm → Tm → Tm → Trace → Prop where
  | step {Γ t r A} : Comparison Γ t r A → Safe h Γ t → Safe h Γ r →
      Bounded h Γ t r A .step
  | eta {Γ e m D v} :
      (leftAdjoint m).isSome → Has Γ (rebox e m D v) (.box m D) → Has Γ v (.box m D) →
      Safe h Γ (rebox e m D v) → Safe h Γ v →
      Bounded h Γ (rebox e m D v) v (.box m D) .eta
  | symm {Γ t r A p} : Bounded h Γ r t A p → Bounded h Γ t r A (.symm p)
  | trans {Γ t u r A p q} : Bounded h Γ t u A p → Bounded h Γ u r A q →
      Bounded h Γ t r A (.trans u p q)
  | pi {Γ m D i B C j p} :
      Has (lock Γ m) D (.univ i) → Safe h (lock Γ m) D →
      Bounded h (extend Γ m D) B C (.univ j) p →
      Safe h Γ (.pi m D B) → Safe h Γ (.pi m D C) →
      Bounded h Γ (.pi m D B) (.pi m D C) (.univ (max i j)) (.pi p)
  | sigma {Γ m D i B C j p} :
      Has (lock Γ m) D (.univ i) → Safe h (lock Γ m) D →
      Bounded h (extend Γ m D) B C (.univ j) p →
      Safe h Γ (.sigma m D B) → Safe h Γ (.sigma m D C) →
      Bounded h Γ (.sigma m D B) (.sigma m D C) (.univ (max i j)) (.sigma p)
  | lam {Γ m D i b c B p} :
      Has (lock Γ m) D (.univ i) → Safe h (lock Γ m) D →
      Bounded h (extend Γ m D) b c B p →
      Safe h Γ (.lam m D b) → Safe h Γ (.lam m D c) →
      Bounded h Γ (.lam m D b) (.lam m D c) (.pi m D B) (.lam p)
  | letM {Γ e m D B v b c A p} :
      Has Γ (.letM e m D B v b) A →
      Bounded h (extend Γ (e.comp m) D) b c (B.sub (openBox m)) p →
      Safe h Γ (.letM e m D B v b) → Safe h Γ (.letM e m D B v c) →
      Bounded h Γ (.letM e m D B v b) (.letM e m D B v c) A (.letM p)
  | congr {Γ m a b D i body B p} :
      Has (lock Γ m) D (.univ i) → Safe h (lock Γ m) D →
      Bounded h (lock Γ m) a b D p →
      Has (extend Γ m D) body B → Safe h (extend Γ m D) body →
      B.sub (single a) = B.sub (single b) →
      Safe h Γ (body.sub (single a)) → Safe h Γ (body.sub (single b)) →
      Bounded h Γ (body.sub (single a)) (body.sub (single b)) (B.sub (single a))
        (.congr m a b D body p)

variable {Γ : Ctx} {t r A : Tm}
variable {h : Nat} {tr : Trace}

theorem Bounded.eqAt (p : Bounded h Γ t r A tr) : EqAt Γ t r A := by
  induction p with
  | step cmp _ _ => exact .step cmp
  | eta adj left right _ _ => exact .eta adj left right
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | pi dom _ _ _ _ ih => exact .pi dom ih
  | sigma dom _ _ _ _ ih => exact .sigma dom ih
  | lam dom _ _ _ _ ih => exact .lam dom ih
  | letM left _ _ _ ih => exact .letM left ih
  | congr dom _ _ body _ same _ _ ih => exact .congr dom ih body same

theorem Bounded.safe (p : Bounded h Γ t r A tr) : Safe h Γ t ∧ Safe h Γ r := by
  induction p with
  | step _ l r => exact ⟨l, r⟩
  | eta _ _ _ l r => exact ⟨l, r⟩
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact ⟨l.1, r.2⟩
  | pi _ _ _ l r _
  | sigma _ _ _ l r _
  | lam _ _ _ l r _ => exact ⟨l, r⟩
  | letM _ _ l r _ => exact ⟨l, r⟩
  | congr _ _ _ _ _ _ l r _ => exact ⟨l, r⟩

theorem Bounded.availableType (p : Bounded h Γ t r A tr) : available h Γ A = true :=
  p.safe.1.availableType p.eqAt.typed.1

def endpoints (h : Nat) (Γ : Ctx) (t r A : Tm) : Bool :=
  decide (infer Γ t = some A ∧ infer Γ r = some A) && audit h Γ t && audit h Γ r

def check (h : Nat) (Γ : Ctx) (t r A : Tm) : Trace → Bool
  | .step => endpoints h Γ t r A && decide (t = r ∨ Modal.step t = some r)
  | .eta =>
    match t with
    | .letM e m D _ _ _ =>
      (leftAdjoint m).isSome && decide (t = rebox e m D r ∧ A = .box m D) &&
        endpoints h Γ t r A
    | _ => false
  | .symm p => check h Γ r t A p
  | .trans u p q => check h Γ t u A p && check h Γ u r A q
  | .pi p =>
    match t, r with
    | .pi m D B, .pi n E C =>
      decide (m = n ∧ D = E) && endpoints h Γ t r A && audit h (lock Γ m) D &&
        (level (infer (extend Γ m D) B)).any fun j =>
          check h (extend Γ m D) B C (.univ j) p
    | _, _ => false
  | .sigma p =>
    match t, r with
    | .sigma m D B, .sigma n E C =>
      decide (m = n ∧ D = E) && endpoints h Γ t r A && audit h (lock Γ m) D &&
        (level (infer (extend Γ m D) B)).any fun j =>
          check h (extend Γ m D) B C (.univ j) p
    | _, _ => false
  | .lam p =>
    match t, r, A with
    | .lam m D b, .lam n E c, .pi k F B =>
      decide (m = n ∧ m = k ∧ D = E ∧ D = F) &&
        endpoints h Γ t r A && audit h (lock Γ m) D &&
        (level (infer (lock Γ m) D)).isSome && check h (extend Γ m D) b c B p
    | _, _, _ => false
  | .letM p =>
    match t, r with
    | .letM e m D B v b, .letM f n E C w c =>
      decide (e = f ∧ m = n ∧ D = E ∧ B = C ∧ v = w) &&
        endpoints h Γ t r A && check h (extend Γ (e.comp m) D) b c (B.sub (openBox m)) p
    | _, _ => false
  | .congr m a b D body p =>
    endpoints h Γ t r A && decide (t = body.sub (single a) ∧ r = body.sub (single b)) &&
      audit h (lock Γ m) D && (level (infer (lock Γ m) D)).isSome &&
      check h (lock Γ m) a b D p && audit h (extend Γ m D) body &&
      (infer (extend Γ m D) body).any fun B =>
        decide (A = B.sub (single a) ∧ A = B.sub (single b))

theorem check_sound (ok : check h Γ t r A tr) : Bounded h Γ t r A tr := by
  induction tr generalizing Γ t r A with
  | step =>
    simp only [check, endpoints, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
    obtain ⟨ty, _, l, r, red⟩ := ok
    refine .step ?_ (audit_sound l) (audit_sound r)
    rcases red with rfl | e
    · exact .same (infer_sound ty)
    · exact .beta (infer_sound ty) (step_sound e)
  | eta =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    simp only [endpoints, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
    obtain ⟨adj, shape, rfl, ty, value, l, r⟩ := ok
    rw [shape] at ty l ⊢
    exact .eta adj (infer_sound ty) (infer_sound value) (audit_sound l) (audit_sound r)
  | symm _ ih => exact .symm (ih ok)
  | trans _ _ _ ih₁ ih₂ =>
    rw [check, Bool.and_eq_true] at ok
    exact .trans (ih₁ ok.1) (ih₂ ok.2)
  | pi _ ih | sigma _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    simp only [endpoints, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, and_assoc] at ok
    obtain ⟨rfl, rfl, ty, _, l, r, dom, j, hj, sub⟩ := ok
    simp only [infer, hj, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq,
      level_iff] at ty
    obtain ⟨i, hi, rfl⟩ := ty
    first
    | exact .pi (infer_sound hi) (audit_sound dom) (ih sub) (audit_sound l) (audit_sound r)
    | exact .sigma (infer_sound hi) (audit_sound dom) (ih sub) (audit_sound l) (audit_sound r)
  | lam _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    simp only [endpoints, Bool.and_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists, level_iff, and_assoc] at ok
    obtain ⟨rfl, rfl, rfl, rfl, _, _, l, r, dom, ⟨i, hi⟩, sub⟩ := ok
    exact .lam (infer_sound hi) (audit_sound dom) (ih sub) (audit_sound l) (audit_sound r)
  | letM _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    simp only [endpoints, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
    obtain ⟨rfl, rfl, rfl, rfl, rfl, ty, _, l, r, sub⟩ := ok
    exact .letM (infer_sound ty) (ih sub) (audit_sound l) (audit_sound r)
  | congr m a b D body p ih =>
    simp only [check, endpoints, Bool.and_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists, level_iff, Option.any_eq_true, and_assoc] at ok
    obtain ⟨_, _, l, r, rfl, rfl, dom, ⟨i, hi⟩, sub, safe, B, hb, rfl, same⟩ := ok
    exact .congr (infer_sound hi) (audit_sound dom) (ih sub) (infer_sound hb)
      (audit_sound safe) same (audit_sound l) (audit_sound r)

def verify (h : Nat) (tel : Telescope) (t r A : Tm) (tr : Trace) : Bool :=
  checkTelescope h tel && (build tel).any fun Γ => check h Γ t r A tr

theorem verify_sound {tel} (ok : verify h tel t r A tr) :
    ∃ Γ, ContextAt h tel Γ ∧ Bounded h Γ t r A tr := by
  simp only [verify, Bool.and_eq_true, Option.any_eq_true] at ok
  obtain ⟨ctx, Γ, built, good⟩ := ok
  exact ⟨Γ, context_sound ctx built, check_sound good⟩

end RzkCore.Modal.Conversion
