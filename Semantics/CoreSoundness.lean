import Semantics.Fundamental
import Semantics.Soundness

/-!
# Integration with the partial interpretation

A presentation realizes traces of values by actual types, sections and
maps. The induction is independent of this representation. In particular,
the presentation never receives a derivation or a validity hypothesis.
-/

namespace Semantics.Initial

open RzkCore

variable {L : UniverseLimits} {D : Operations} {M : CCTTWithShapes}
  {I : PartialInterpretation M L} {E : Evaluation D L}

/-- Top-level variable lookup needs a bound even at an empty face, where
pointwise tests alone could say nothing about the index. -/
def InRange (Γ : Context) : Expr → Prop
  | .var i => i < Γ.types.length
  | _ => True

private def Bounds : Judgment → Prop
  | .hasType Γ t _ | .isType Γ t _ => InRange Γ t
  | .convTerm Γ t u _ | .termEq Γ t u _ | .typeEq Γ t u _ => InRange Γ t ∧ InRange Γ u
  | _ => True

private theorem inRange_single {Γ : Context} {A b a : Expr}
    (hb : InRange (Γ.withTerm A) b) (ha : InRange Γ a) :
    InRange Γ (b.substTerm Γ.cubes (.single a)) := by
  cases b <;> try exact True.intro
  case var i =>
    cases i with
    | zero => exact ha
    | succ i => exact Nat.lt_of_succ_lt_succ hb

private theorem bounds {j : Judgment} (d : Derivable L j) : Bounds j := by
  induction d <;> simp only [Bounds, InRange, and_self, true_and, and_true] at *
  all_goals try assumption
  case typeForm h _ | universeMember h _ =>
    obtain ⟨_, p, _⟩ := h
    cases p with
    | univ => trivial
    | var get => exact (List.getElem?_eq_some_iff.mp get).choose
  case var get _ => exact (List.getElem?_eq_some_iff.mp get).choose
  case piBeta Γ A B body arg _ _ _ _ _ _ _ _ _ hf ha =>
    exact inRange_single (Γ := Γ) (A := A) (b := body) (a := arg) hf ha
  case shapeBeta Γ J φ A body _ _ _ _ _ _ _ _ _ hf =>
    cases body <;> try exact True.intro
    simp only [Context.withCubeGuard, Context.substCube, List.length_map] at hf
    exact hf
  case termEqOfBot ha hb | typeEqStep ha hb _ => exact ⟨ha, hb⟩
  case typeSymm h | termSymm h => exact ⟨h.2, h.1⟩
  case typeTrans h k | termTrans h k => exact ⟨h.1, k.2⟩
  case familyTypeCongr Γ A B a b _ _ _ _ _ _ _ _ _ h e =>
    exact ⟨inRange_single (Γ := Γ) (A := A) (b := B) (a := a) h e.1,
      inRange_single (Γ := Γ) (A := A) (b := B) (a := b) h e.2⟩

namespace Evaluation

abbrev Trace (E : Evaluation D L) (Γ : Context) := {ρ // E.sat Γ ρ} → D.V

def trace (E : Evaluation D L) (Γ : Context) (e : Expr) : E.Trace Γ :=
  fun ρ => E.val ρ.val e

theorem Same.trace_eq {Γ a b} (h : E.Same Γ a b) : E.trace Γ a = E.trace Γ b :=
  funext fun ρ => h ρ.property

end Evaluation

/-- Realization in the fixed model. Types factor through traces. Membership
is representable by a section, at codes by the specified classifier. The
read and other equations concern existing model values. In particular
a value cannot override the section obtained by actual variable lookup.
Inclusions must act by the identity on values, including for forgetting. -/
structure Presentation (I : PartialInterpretation M L) (E : Evaluation D L) where
  ctx : Context → InterpretedContext M.toSplitComprehensionCat
  depth (Γ : Context) : (ctx Γ).2.depth = Γ.types.length
  context (Γ : Context) : Γ.checkScope = true → I.interpCtx Γ = some (ctx Γ)
  ty (Γ : Context) : E.Trace Γ → M.Ty (ctx Γ).1
  value (Γ : Context) : E.Trace Γ → I.values.Value (ctx Γ).1
  types (Γ : Context) (A : Expr) : I.interpType Γ (ctx Γ) A = some (ty Γ (E.trace Γ A))
  realize {Γ} (t A : E.Trace Γ) : (∀ ρ, D.mem (t ρ) (A ρ)) →
    ∃ a : Section M.toSplitComprehensionCat (ty Γ A), I.values.encode a = value Γ t
  classifier (Γ : Context) (i : Fin L.height) :
    ty Γ (fun _ => D.univ i.val) = I.universes.universes.stack.univCode i
  decode {Γ} (i : Fin L.height) (A : E.Trace Γ)
      (c : I.universes.universes.Code (ctx Γ).1 i) :
    I.values.encode c = value Γ A → I.universes.decode i c = ty Γ A
  read (Γ : Context) (i : Nat) : i < Γ.types.length →
    I.values.read (ctx Γ).2 i = some (value Γ (E.trace Γ (.var i)))
  other {Γ} {A : M.Ty (ctx Γ).1} (t : Expr) (a : Section M.toSplitComprehensionCat A) :
    (∀ i, t ≠ .var i) → I.values.encode a = value Γ (E.trace Γ t) →
    I.interpOtherTerm Γ (ctx Γ) A t = some a
  inclusion {Γ} (A B : E.Trace Γ) : (∀ ρ x, D.mem x (A ρ) → D.mem x (B ρ)) →
    M.TyHom (ty Γ A) (ty Γ B)
  preserve {Γ} (A B : E.Trace Γ) (h : ∀ ρ x, D.mem x (A ρ) → D.mem x (B ρ))
      (a : Section M.toSplitComprehensionCat (ty Γ A)) :
    I.values.encode (I.comprehension.mapSection (inclusion A B h) a) = I.values.encode a
  coercion (Γ : Context) (A B : Expr) (h : ∀ ρ x, D.mem x (E.trace Γ A ρ) →
      D.mem x (E.trace Γ B ρ)) :
    I.interpCoercion Γ (ctx Γ) (ty Γ (E.trace Γ A)) (ty Γ (E.trace Γ B)) (.lam A (.var 0)) =
      some (inclusion (E.trace Γ A) (E.trace Γ B) h)

namespace Presentation

variable (P : Presentation I E) {Γ : Context} {A a b : Expr}

private theorem ready (h : CheckedContext L Γ) : I.ContextReady Γ (P.ctx Γ) :=
  ⟨P.context Γ h.checkScope, h, P.depth Γ⟩

private theorem small {l : Level} (h : E.Formed Γ A l) :
    ∃ i : Fin L.height, i.val = l.eval L.valuation ∧
      I.universes.Small i (P.ty Γ (E.trace Γ A)) := by
  let i : Fin L.height := ⟨_, h.1.2⟩
  have code := P.realize (E.trace Γ A) (fun _ => D.univ i.val) (fun ρ => h.2 ρ.property)
  rw [P.classifier] at code
  obtain ⟨c, hc⟩ := code
  refine ⟨i, rfl, ?_⟩
  rw [← P.decode i _ c hc]
  exact I.universes.decodeSmall i c

private theorem denotes {T : M.Ty (P.ctx Γ).1} {t : Expr}
    {s : Section M.toSplitComprehensionCat T}
    (ht : InRange Γ t) (hs : I.values.encode s = P.value Γ (E.trace Γ t)) :
    I.TermDenotes Γ (P.ctx Γ) T t s := by
  cases t
  case var i =>
    rw [PartialInterpretation.TermDenotes, P.read Γ i ht, hs]
  all_goals exact P.other _ s (by intro i e; cases e) hs

include P in
private theorem comparison (hc : CheckedContext L Γ) (h : E.Typed Γ a A)
    (e : E.Same Γ a b) (ha : InRange Γ a) (hb : InRange Γ b) :
    I.Valid (.convTerm Γ a b A) := by
  obtain ⟨s, hs⟩ := P.realize (E.trace Γ a) (E.trace Γ A) (fun ρ => h ρ.property)
  exact ⟨_, P.ready hc, _, P.types Γ A, s, P.denotes ha hs,
    P.denotes hb (hs.trans (congrArg (P.value Γ) e.trace_eq))⟩

/-- Soundness of exactly the rules enumerated by the fundamental lemma.
The same valuation, stack, interpretation and evaluation are used throughout. -/
theorem sound (P : Presentation I E) (R : D.Laws L.height) : IsSoundModel I := by
  intro j d
  have h := E.fundamental R d
  have hc := d.checkedContext
  have range := bounds d
  cases j <;> dsimp only [Evaluation.Checks, Bounds, Judgment.context] at h hc range
  case isContext => exact ⟨_, P.ready hc⟩
  case isType Γ A l => exact ⟨_, P.ready hc, _, P.types Γ A, h.1.1, P.small h⟩
  case hasType Γ a A =>
    obtain ⟨s, hs⟩ := P.realize (E.trace Γ a) (E.trace Γ A) (fun ρ => h ρ.property)
    exact ⟨_, P.ready hc, _, P.types Γ A, s, P.denotes range hs⟩
  case convType Γ A B =>
    have b := P.types Γ B
    rw [← h.trace_eq] at b
    exact ⟨_, P.ready hc, _, P.types Γ A, b⟩
  case typeEq Γ A B l =>
    have b := P.types Γ B
    rw [← Evaluation.Same.trace_eq h.2] at b
    exact ⟨_, P.ready hc, _, P.types Γ A, b, h.1.1.1, P.small h.1⟩
  case convTerm | termEq => exact P.comparison hc h.1 h.2 range.1 range.2
  case subType Γ A B c =>
    obtain ⟨rfl, inc⟩ := h
    exact ⟨_, P.ready hc, _, _, P.types Γ A, P.types Γ B, _,
      P.coercion Γ A B fun ρ _ hx => inc ρ.property hx⟩

/-- Extra data for comparing a syntactic substitution with a *particular*
model arrow. Both equations range over expressions, independently of
typing. Term transport will follow from naturality of section values. -/
structure Change (P : Presentation I E) (Δ Γ : Context) (σ : Expr → Expr) where
  map : M.Subst (P.ctx Δ).1 (P.ctx Γ).1
  types (A : Expr) : M.reindexTy map (P.ty Γ (E.trace Γ A)) = P.ty Δ (E.trace Δ (σ A))
  values (t : Expr) : I.values.pull map (P.value Γ (E.trace Γ t)) = P.value Δ (E.trace Δ (σ t))

/-- Both expressions denote the same section, and their substitutions
denote the pullback of that section. -/
def Pulled {Δ : Context} {σ : Expr → Expr} (f : P.Change Δ Γ σ) (a b A : Expr) : Prop :=
    ∃ s : Section M.toSplitComprehensionCat (P.ty Γ (E.trace Γ A)),
      I.TermDenotes Γ (P.ctx Γ) _ a s ∧ I.TermDenotes Γ (P.ctx Γ) _ b s ∧
      let t := (I.comprehension.reindex f.map s).transport (f.types A)
      I.TermDenotes Δ (P.ctx Δ) _ (σ a) t ∧ I.TermDenotes Δ (P.ctx Δ) _ (σ b) t

private theorem transport {Δ : Context} {σ : Expr → Expr} (f : P.Change Δ Γ σ)
    (R : D.Laws L.height) (d : Derivable L (.convTerm Γ a b A))
    (ad : Derivable L (.convTerm Δ (σ a) (σ b) (σ A))) :
    P.Pulled f a b A := by
  have h : E.Typed Γ a A ∧ E.Same Γ a b := E.fundamental R d
  have hs : InRange Γ a ∧ InRange Γ b := bounds d
  have hd : InRange Δ (σ a) ∧ InRange Δ (σ b) := bounds ad
  obtain ⟨s, ha⟩ := P.realize (E.trace Γ a) (E.trace Γ A) (fun ρ => h.1 ρ.property)
  have hb := ha.trans (congrArg (P.value Γ) (Evaluation.Same.trace_eq h.2))
  refine ⟨s, P.denotes hs.1 ha, P.denotes hs.2 hb, P.denotes hd.1 ?_, P.denotes hd.2 ?_⟩
  · rw [encode_transport, I.values.natural, ha, f.values]
  · rw [encode_transport, I.values.natural, hb, f.values]
where
  encode_transport {X} {U V : M.Ty X} (e : U = V) (s : Section M.toSplitComprehensionCat U) :
      I.values.encode (s.transport e) = I.values.encode s := by cases e; rfl

/-- Ordinary substitution, including under a restriction boundary. -/
theorem pullTerm {Δ τ} (f : P.Change (Γ.retype Δ) Γ (Expr.substTerm Γ.cubes τ))
    (R : D.Laws L.height) (d : Derivable L (.convTerm Γ a b A))
    (h : CheckedTermSubst L Γ Δ τ) : P.Pulled f a b A :=
  P.transport f R d (d.substTerm h)

/-- Cube substitution changes the face as well as its section. -/
theorem pullCube {Ξ} {σ : CubeSubst Ξ Γ.cubes}
    (f : P.Change (Γ.substCube σ) Γ (Expr.substCube σ))
    (R : D.Laws L.height) (d : Derivable L (.convTerm Γ a b A)) :
    P.Pulled f a b A :=
  P.transport f R d (d.substCube σ)

include P in
theorem substTerm (R : D.Laws L.height) {j : Judgment} (d : Derivable L j)
    {Δ τ} (h : CheckedTermSubst L j.context Δ τ) : I.Valid (j.substTerm Δ τ) :=
  P.sound R (d.substTerm h)

include P in
theorem substCube (R : D.Laws L.height) {j : Judgment} (d : Derivable L j)
    {Ξ} (σ : CubeSubst Ξ j.context.cubes) :
    I.Valid (j.reindexCube (.substitution σ d.checkedContext.topeScope)) :=
  P.sound R (d.substCube σ)

/-- The interpreted forgetful map applied to the actual restricted section
is the interpreted boundary on an entailed face. This also identifies the
section chosen by the explicit coercion with that map's action. -/
theorem boundary (P : Presentation I E) (R : D.Laws L.height) {φ : Tope} {l : Level}
    (hA : Derivable L (.isType Γ A l))
    (ha : Derivable L (.hasType (Γ.withFace φ) a A))
    (hb : Derivable L (.hasType Γ b (.restrict A φ a)))
    (ent : TopeEntails Γ.cubes Γ.topes φ) :
    let T := Expr.restrict A φ a
    let c := Expr.lam T (.var 0)
    ∃ (m : M.TyHom (P.ty Γ (E.trace Γ T)) (P.ty Γ (E.trace Γ A)))
      (s : Section M.toSplitComprehensionCat (P.ty Γ (E.trace Γ T))),
      I.interpCoercion Γ (P.ctx Γ) _ _ c = some m ∧ I.TermDenotes Γ (P.ctx Γ) _ b s ∧
      I.TermDenotes Γ (P.ctx Γ) _ (.coerce c A b) (I.comprehension.mapSection m s) ∧
      I.TermDenotes Γ (P.ctx Γ) _ a (I.comprehension.mapSection m s) := by
  let T := Expr.restrict A φ a
  let c := Expr.lam T (.var 0)
  have inc : ∀ ρ x, D.mem x (E.trace Γ T ρ) → D.mem x (E.trace Γ A ρ) := by
    intro ρ x hx
    unfold Evaluation.trace T at hx
    rw [E.restrictVal] at hx
    exact (R.restrictMem.mp hx).1
  have typed : E.Typed Γ b T := E.fundamental R hb
  obtain ⟨s, hs⟩ := P.realize (E.trace Γ b) (E.trace Γ T) (fun ρ => typed ρ.property)
  have d := Derivable.restrictBoundary hA ha hb ent
  have e : E.Typed Γ (.coerce c A b) A ∧ E.Same Γ (.coerce c A b) a := E.fundamental R d
  have eq : E.trace Γ b = E.trace Γ (.coerce c A b) := funext fun ρ => (E.coerceVal ρ.val T A b).symm
  have mapped := (P.preserve _ _ inc s).trans (hs.trans (congrArg (P.value Γ) eq))
  have range : InRange Γ (.coerce c A b) ∧ InRange Γ a := bounds d
  exact ⟨_, s, P.coercion Γ T A inc, P.denotes (bounds hb) hs, P.denotes range.1 mapped,
    P.denotes range.2 (mapped.trans (congrArg (P.value Γ) (Evaluation.Same.trace_eq e.2)))⟩

end Presentation

end Semantics.Initial
