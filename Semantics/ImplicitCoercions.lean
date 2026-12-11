import Semantics.Validity
import RzkCore.SourceCorrespondence

/-!
# Distinct implicit paths on guarded universe codes

Work over the common ambient shape context Γ (including any bound shape
coordinate). Guards are sieves on Γ. The only domain transport is inclusion
of guards on these same coordinates. Boundary equations are compared on the
target guard, at every refinement. Actual codes, their lifts and reindexing
come from the split decoded stack. No injectivity of lifts is assumed.
-/

namespace Semantics.Implicit

variable {M : CCTTWithShapes} {P : Comprehension M.toSplitComprehensionCat}
  {height : Nat} {U : DecodedUniverses M P height}
  {Γ Δ Θ : M.Ctx}

/-- A guarded code type, possibly prescribing several equations at a probe.
An empty guard has no inputs. An empty boundary imposes no equation. -/
structure Object (U : DecodedUniverses M P height) (Γ : M.Ctx) where
  level : Fin height
  guard : ∀ {T : M.Ctx}, M.Subst T Γ → Prop
  stable : ∀ {T S : M.Ctx} (σ : M.Subst T Γ) (τ : M.Subst S T),
    guard σ → guard (M.compSubst σ τ)
  boundary : ∀ {T : M.Ctx}, M.Subst T Γ → U.universes.Code T level → Prop

/-- A natural family on the guarded domain satisfying each face equation. -/
structure Family (A : Object U Γ) where
  get : ∀ {T : M.Ctx} (σ : M.Subst T Γ), A.guard σ → U.universes.Code T A.level
  natural : ∀ {T S : M.Ctx} (σ : M.Subst T Γ) (τ : M.Subst S T) (h : A.guard σ),
    U.universes.reindexCode P τ (get σ h) = get (M.compSubst σ τ) (A.stable σ τ h)
  satisfies : ∀ {T : M.Ctx} (σ : M.Subst T Γ) (h : A.guard σ) (b),
    A.boundary σ b → get σ h = b

variable {A B C : Object U Γ}

theorem Family.ext {a b : Family A}
    (e : ∀ {T : M.Ctx} (σ : M.Subst T Γ) (h : A.guard σ), a.get σ h = b.get σ h) :
    a = b := by
  have same : @a.get = @b.get := by funext T σ h; exact e σ h
  cases a
  cases b
  cases same
  rfl

/-- Contravariant guard inclusion. Each equation required in the target
must be the lift of a source equation *on that guard*. -/
structure Step (A B : Object U Γ) where
  le : A.level.val ≤ B.level.val
  includeGuard : ∀ {T : M.Ctx} (σ : M.Subst T Γ), B.guard σ → A.guard σ
  retain : ∀ {T : M.Ctx} (σ : M.Subst T Γ), B.guard σ → ∀ b, B.boundary σ b →
    ∃ a, A.boundary σ a ∧ U.universes.liftCode P le a = b

def Step.map (s : Step A B) (a : Family A) : Family B where
  get σ h := U.universes.liftCode P s.le (a.get σ (s.includeGuard σ h))
  natural σ τ h := by rw [U.reindex_lift, a.natural]
  satisfies σ h b hb := by
    obtain ⟨c, hc, rfl⟩ := s.retain σ h b hb
    rw [a.satisfies σ _ c hc]

/-- Composites keep their intermediate objects and transport witnesses. -/
inductive Path : Object U Γ → Object U Γ → Type _ where
  | id (A : Object U Γ) : Path A A
  | step {A B : Object U Γ} : Step A B → Path A B
  | comp {A B C : Object U Γ} : Path B C → Path A B → Path A C

namespace Path

def map : {A B : Object U Γ} → Path A B → Family A → Family B
  | _, _, .id _, a => a
  | _, _, .step s, a => s.map a
  | _, _, .comp g f, a => g.map (f.map a)

theorem le (p : Path A B) : A.level.val ≤ B.level.val := by
  induction p with
  | id => exact Nat.le_refl _
  | step s => exact s.le
  | comp _ _ g f => exact Nat.le_trans f g

theorem includeGuard (p : Path A B) (σ : M.Subst Δ Γ) (h : B.guard σ) : A.guard σ := by
  induction p with
  | id => exact h
  | step s => exact s.includeGuard σ h
  | comp _ _ g f => exact f (g h)

theorem normal (p : Path A B) (a : Family A) (σ : M.Subst Δ Γ) (h : B.guard σ) :
    (p.map a).get σ h =
      U.universes.liftCode P p.le (a.get σ (p.includeGuard σ h)) := by
  induction p with
  | id => exact (U.lift_id _ _).symm
  | step => rfl
  | comp g f ig iff' =>
    rw [map, ig, iff', U.lift_comp]

theorem coherent (p q : Path A B) : p.map = q.map := by
  funext a
  apply Family.ext
  intro T σ h
  rw [p.normal, q.normal]

end Path

/-- Substitution is precomposition on tests. -/
def Object.pull (A : Object U Γ) (ρ : M.Subst Δ Γ) : Object U Δ where
  level := A.level
  guard σ := A.guard (M.compSubst ρ σ)
  stable σ τ h := by
    rw [M.comp_assoc]
    exact A.stable _ _ h
  boundary σ := A.boundary (M.compSubst ρ σ)

theorem Family.get_congr (a : Family A) {σ τ : M.Subst Δ Γ} (e : σ = τ)
    (h : A.guard σ) (k : A.guard τ) : a.get σ h = a.get τ k := by
  subst τ
  rfl

def Family.pull (a : Family A) (ρ : M.Subst Δ Γ) : Family (A.pull ρ) where
  get σ h := a.get (M.compSubst ρ σ) h
  natural σ τ h := (a.natural _ _ h).trans (a.get_congr (M.comp_assoc ρ σ τ).symm _ _)
  satisfies σ h b hb := a.satisfies (M.compSubst ρ σ) h b hb

theorem Step.pull (s : Step A B) (ρ : M.Subst Δ Γ) : Step (A.pull ρ) (B.pull ρ) where
  le := s.le
  includeGuard σ h := s.includeGuard (M.compSubst ρ σ) h
  retain σ h b hb := s.retain (M.compSubst ρ σ) h b hb

def Path.pull (ρ : M.Subst Δ Γ) : {A B : Object U Γ} → Path A B → Path (A.pull ρ) (B.pull ρ)
  | _, _, .id _ => .id _
  | _, _, .step s => .step (s.pull ρ)
  | _, _, .comp g f => .comp (g.pull ρ) (f.pull ρ)

theorem Path.natural (p : Path A B) (ρ : M.Subst Δ Γ) (a : Family A) :
    (p.map a).pull ρ = (p.pull ρ).map (a.pull ρ) := by
  induction p with
  | id => rfl
  | step => rfl
  | comp g f ig ih => rw [map, ig, ih]; rfl

/-- Erase all boundary equations, retaining the shape. -/
def Object.free (A : Object U Γ) : Object U Γ :=
  { A with boundary := fun _ _ => False }

def forget (A : Object U Γ) : Path A A.free :=
  .step ⟨Nat.le_refl _, fun _ h => h, fun _ _ _ hb => False.elim hb⟩

/-- Lift the equation values as well as the section. -/
def Object.raise (A : Object U Γ) (j : Fin height) (le : A.level.val ≤ j.val) : Object U Γ where
  level := j
  guard := A.guard
  stable := A.stable
  boundary σ b := ∃ a, A.boundary σ a ∧ U.universes.liftCode P le a = b

def raise (A : Object U Γ) (j : Fin height) (le : A.level.val ≤ j.val) :
    Path A (A.raise j le) :=
  .step ⟨le, fun _ h => h, fun _ _ _ hb => hb⟩

def freeRaise (A : Object U Γ) (j : Fin height) (le : A.level.val ≤ j.val) :
    Path A.free (A.raise j le).free :=
  .step ⟨le, fun _ h => h, fun _ _ _ hb => False.elim hb⟩

theorem square (A : Object U Γ) (j : Fin height) (le : A.level.val ≤ j.val) :
    ((forget (A.raise j le)).comp (raise A j le)).map =
      ((freeRaise A j le).comp (forget A)).map :=
  Path.coherent _ _

/-- Narrow a shape at fixed level. The boundary test is required only at
arguments in the narrower domain. No permutation or arbitrary domain map. -/
def narrow (A B : Object U Γ) (same : A.level = B.level)
    (inc : ∀ {T : M.Ctx} (σ : M.Subst T Γ), B.guard σ → A.guard σ)
    (kept : ∀ {T : M.Ctx} (σ : M.Subst T Γ), B.guard σ → ∀ b, B.boundary σ b →
      A.boundary σ (same.symm ▸ b)) : Path A B := by
  obtain ⟨i, ga, sa, ca⟩ := A
  obtain ⟨j, gb, sb, cb⟩ := B
  change i = j at same
  subst j
  exact .step ⟨Nat.le_refl _, inc, fun σ h b hb => ⟨b, kept σ h b hb, U.lift_id _ b⟩⟩

/-- Invariant comparison at a common level is a separate obligation.
On the common face each side must prescribe exactly the other side's
values, even if both objects have maps to an unconstrained target. -/
def SameBoundary (A B : Object U Γ) (same : A.level = B.level) : Prop :=
  ∀ {T : M.Ctx} (σ : M.Subst T Γ), A.guard σ → B.guard σ →
    ∀ a, A.boundary σ a ↔ B.boundary σ (same ▸ a)

/-- At a total input guard, a natural family is fixed by its identity value. -/
theorem Family.ext_id {a b : Family A} (h : A.guard (M.idSubst Γ))
    (e : a.get (M.idSubst Γ) h = b.get (M.idSubst Γ) h) : a = b := by
  apply Family.ext
  intro T σ hs
  have eq := congrArg (U.universes.reindexCode P σ) e
  rw [a.natural, b.natural] at eq
  exact (a.get_congr (M.comp_id σ) _ hs).symm.trans (eq.trans (b.get_congr (M.comp_id σ) _ hs))

open RzkCore

/-- A separately interpreted #557 instance before implicit coercions.
The raw header must denote the *source* universe. Validity is local evidence,
not a consequence of the parsing or typing theorem. -/
structure Denotes {env : Source.Environment}
    (I : PartialInterpretation M env.limits)
    (G : InterpretedContext M.toSplitComprehensionCat)
    {A : Object I.universes G.1} (a : Family A) (sub : Source.Submission) : Prop where
  context : I.ContextReady env.ctx G
  total : A.guard (M.idSubst G.1)
  interpreted : ∃ t ty, sub.goal = .hasType env.ctx t ty ∧
    I.interpType env.ctx G ty = some (I.universes.universes.stack.univCode A.level) ∧
    I.TermDenotes env.ctx G _ t (a.get (M.idSubst G.1) total)

theorem source_coherent {env : Source.Environment} {ok : env.Valid}
    {src : Source.Claim} {sub sub' : Source.Submission}
    {I : PartialInterpretation M env.limits}
    {G : InterpretedContext M.toSplitComprehensionCat}
    {A B : Object I.universes G.1} {a b : Family A}
    (h : Source.binds ok src sub = true) (k : Source.binds ok src sub' = true)
    (typed : Derivable env.limits sub.goal)
    (ha : Denotes (env := env) I G a sub) (hb : Denotes (env := env) I G b sub')
    (p q : Path A B) :
    Source.Corresponds env src sub ∧ I.Valid sub.goal ∧ p.map a = q.map b := by
  have same : sub = sub' := by
    unfold Source.binds at h k
    cases e : Source.elaborate ok src with
    | none => simp [e] at h
    | some r =>
      simp only [e, decide_eq_true_eq] at h k
      exact h.trans k.symm
  subst sub'
  obtain ⟨t, T, goal, header, body⟩ := ha.interpreted
  obtain ⟨t', T', goal', _, body'⟩ := hb.interpreted
  obtain ⟨rfl, rfl⟩ := (Judgment.hasType.inj (goal.symm.trans goal')).2
  refine ⟨Source.binds_sound h typed, ?_, ?_⟩
  · rw [goal]
    exact ⟨G, ha.context, _, header, _, body⟩
  · have sameFamily : a = b := Family.ext_id ha.total (I.termDenotes_unique body body')
    rw [sameFamily, p.coherent q]

end Semantics.Implicit
