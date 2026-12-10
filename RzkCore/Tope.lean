import RzkCore.Cube

/-!
# Tope Layer (`Φ`) and Proof Certificates

Second layer of the 3-layer architecture (`Ξ | Φ ⊢ ψ`).
Designed for certificate-checking: an external solver (e.g., Rzk's tope solver)
emits a `TopeCert`, and `verifyTopeCert` checks it with a soundness proof into
the inductive `TopeEntails` judgment.
-/

namespace RzkCore

/-- Tope formulas over a cube context `Ξ`. -/
inductive Tope where
  | top : Tope
  | bot : Tope
  | eq : CubeTerm → CubeTerm → Tope
  | le : CubeTerm → CubeTerm → Tope
  | conj : Tope → Tope → Tope
  | disj : Tope → Tope → Tope
  deriving Repr, DecidableEq

/-- Tope context `Φ` as a list of assumed tope formulas. -/
abbrev TopeCtx := List Tope

/-- Declarative tope entailment judgment `Ξ | Φ ⊢ ψ` (core structural + intuitionistic rules). -/
inductive TopeEntails : CubeCtx → TopeCtx → Tope → Prop where
  | assume {Ξ : CubeCtx} {Φ : TopeCtx} {ψ : Tope} :
      ψ ∈ Φ → TopeEntails Ξ Φ ψ
  | topIntro {Ξ : CubeCtx} {Φ : TopeCtx} :
      TopeEntails Ξ Φ .top
  | botElim {Ξ : CubeCtx} {Φ : TopeCtx} {ψ : Tope} :
      TopeEntails Ξ Φ .bot → TopeEntails Ξ Φ ψ
  | conjIntro {Ξ : CubeCtx} {Φ : TopeCtx} {φ ψ : Tope} :
      TopeEntails Ξ Φ φ → TopeEntails Ξ Φ ψ → TopeEntails Ξ Φ (.conj φ ψ)
  | conjElimL {Ξ : CubeCtx} {Φ : TopeCtx} {φ ψ : Tope} :
      TopeEntails Ξ Φ (.conj φ ψ) → TopeEntails Ξ Φ φ
  | conjElimR {Ξ : CubeCtx} {Φ : TopeCtx} {φ ψ : Tope} :
      TopeEntails Ξ Φ (.conj φ ψ) → TopeEntails Ξ Φ ψ
  | disjIntroL {Ξ : CubeCtx} {Φ : TopeCtx} {φ ψ : Tope} :
      TopeEntails Ξ Φ φ → TopeEntails Ξ Φ (.disj φ ψ)
  | disjIntroR {Ξ : CubeCtx} {Φ : TopeCtx} {φ ψ : Tope} :
      TopeEntails Ξ Φ ψ → TopeEntails Ξ Φ (.disj φ ψ)
  | disjElim {Ξ : CubeCtx} {Φ : TopeCtx} {φ ψ χ : Tope} :
      TopeEntails Ξ Φ (.disj φ ψ) →
      TopeEntails Ξ (φ :: Φ) χ →
      TopeEntails Ξ (ψ :: Φ) χ →
      TopeEntails Ξ Φ χ
  | eqRefl {Ξ : CubeCtx} {Φ : TopeCtx} {t : CubeTerm} :
      TopeEntails Ξ Φ (.eq t t)
  | leRefl {Ξ : CubeCtx} {Φ : TopeCtx} {t : CubeTerm} :
      TopeEntails Ξ Φ (.le t t)
  | leZero {Ξ : CubeCtx} {Φ : TopeCtx} {t : CubeTerm} :
      CubeTyping Ξ t .interval → TopeEntails Ξ Φ (.le .zero t)
  | leOne {Ξ : CubeCtx} {Φ : TopeCtx} {t : CubeTerm} :
      CubeTyping Ξ t .interval → TopeEntails Ξ Φ (.le t .one)
  | zeroNeOne {Ξ : CubeCtx} {Φ : TopeCtx} :
      TopeEntails Ξ Φ (.eq .zero .one) → TopeEntails Ξ Φ .bot
  | leTrans {Ξ : CubeCtx} {Φ : TopeCtx} {r s t : CubeTerm} :
      TopeEntails Ξ Φ (.le r s) → TopeEntails Ξ Φ (.le s t) → TopeEntails Ξ Φ (.le r t)
  | leAntisym {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} :
      TopeEntails Ξ Φ (.le r s) → TopeEntails Ξ Φ (.le s r) → TopeEntails Ξ Φ (.eq r s)

/-- Apply a well-typed cube substitution `σ : CubeSubst Ξ' Ξ` to a tope formula. -/
def Tope.subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) : Tope → Tope
  | .top => .top
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)

/-- Apply a well-typed cube substitution `σ : CubeSubst Ξ' Ξ` pointwise to a tope context. -/
def TopeCtx.subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) (Φ : TopeCtx) : TopeCtx :=
  Φ.map (Tope.subst σ)

/-- Identity cube substitution acts as the identity on tope formulas. -/
theorem Tope.subst_id {Ξ : CubeCtx} (φ : Tope) :
    φ.subst (CubeSubst.id Ξ) = φ := by
  induction φ with
  | top | bot => rfl
  | eq t₁ t₂ => simp [Tope.subst, CubeTerm.subst_id]
  | le t₁ t₂ => simp [Tope.subst, CubeTerm.subst_id]
  | conj _ _ ih₁ ih₂ => simp [Tope.subst, ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => simp [Tope.subst, ih₁, ih₂]

/-- Composition of cube substitutions acts functorially on tope formulas. -/
theorem Tope.subst_comp {Ξ'' Ξ' Ξ : CubeCtx}
    (τ : CubeSubst Ξ'' Ξ') (σ : CubeSubst Ξ' Ξ) (φ : Tope) :
    φ.subst (τ.comp σ) = (φ.subst σ).subst τ := by
  induction φ with
  | top | bot => rfl
  | eq t₁ t₂ => simp [Tope.subst, CubeTerm.subst_comp]
  | le t₁ t₂ => simp [Tope.subst, CubeTerm.subst_comp]
  | conj _ _ ih₁ ih₂ => simp [Tope.subst, ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => simp [Tope.subst, ih₁, ih₂]

/-- Identity cube substitution acts as the identity on tope contexts. -/
theorem TopeCtx.subst_id {Ξ : CubeCtx} (Φ : TopeCtx) :
    TopeCtx.subst (CubeSubst.id Ξ) Φ = Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih =>
      unfold TopeCtx.subst at ih ⊢
      simp [Tope.subst_id, ih]

/-- Composition of cube substitutions acts functorially on tope contexts. -/
theorem TopeCtx.subst_comp {Ξ'' Ξ' Ξ : CubeCtx}
    (τ : CubeSubst Ξ'' Ξ') (σ : CubeSubst Ξ' Ξ) (Φ : TopeCtx) :
    TopeCtx.subst (τ.comp σ) Φ = TopeCtx.subst τ (TopeCtx.subst σ Φ) := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih =>
      unfold TopeCtx.subst at ih ⊢
      simp [Tope.subst_comp, ih]

/-- Well-typed cube substitution preserves tope entailment:
if `Ξ | Φ ⊢ ψ` and `σ : CubeSubst Ξ' Ξ`, then `Ξ' | Φ[σ] ⊢ ψ[σ]`. -/
theorem TopeEntails.subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {Φ : TopeCtx} {ψ : Tope} (h : TopeEntails Ξ Φ ψ) :
    TopeEntails Ξ' (TopeCtx.subst σ Φ) (ψ.subst σ) := by
  induction h with
  | assume hmem => exact .assume (List.mem_map_of_mem hmem)
  | topIntro => exact .topIntro
  | botElim _ ih => exact .botElim ih
  | conjIntro _ _ ih₁ ih₂ => exact .conjIntro ih₁ ih₂
  | conjElimL _ ih => exact .conjElimL ih
  | conjElimR _ ih => exact .conjElimR ih
  | disjIntroL _ ih => exact .disjIntroL ih
  | disjIntroR _ ih => exact .disjIntroR ih
  | disjElim _ _ _ ihDisj ihL ihR => exact .disjElim ihDisj ihL ihR
  | eqRefl => exact .eqRefl
  | leRefl => exact .leRefl
  | leZero ht => exact .leZero (ht.subst σ)
  | leOne ht => exact .leOne (ht.subst σ)
  | zeroNeOne _ ih => exact .zeroNeOne ih
  | leTrans _ _ ih₁ ih₂ => exact .leTrans ih₁ ih₂
  | leAntisym _ _ ih₁ ih₂ => exact .leAntisym ih₁ ih₂

/-- Explicit proof certificates covering all rules of `TopeEntails`, including interval endpoints. -/
inductive TopeCert where
  | assume (idx : Nat)
  | topIntro
  | botElim (c : TopeCert)
  | conjIntro (c₁ c₂ : TopeCert)
  | conjElimL (ψ : Tope) (c : TopeCert)
  | conjElimR (φ : Tope) (c : TopeCert)
  | disjIntroL (c : TopeCert)
  | disjIntroR (c : TopeCert)
  | disjElim (φ ψ : Tope) (cDisj cL cR : TopeCert)
  | eqRefl
  | leRefl
  | leZero
  | leOne
  | leTrans (mid : CubeTerm) (c₁ c₂ : TopeCert)
  | leAntisym (c₁ c₂ : TopeCert)
  | zeroNeOne (c : TopeCert)
  deriving Repr, DecidableEq

/-- Executable certificate checker for tope entailment `Ξ | Φ ⊢ ψ`. -/
def verifyTopeCert (Ξ : CubeCtx) (Φ : TopeCtx) : TopeCert → Tope → Bool
  | .assume idx, ψ =>
      match Φ[idx]? with
      | some φ => decide (φ = ψ)
      | none => false
  | .topIntro, .top => true
  | .topIntro, _ => false
  | .botElim c, _ => verifyTopeCert Ξ Φ c .bot
  | .conjIntro c₁ c₂, .conj φ ψ =>
      verifyTopeCert Ξ Φ c₁ φ && verifyTopeCert Ξ Φ c₂ ψ
  | .conjIntro _ _, _ => false
  | .conjElimL ψ c, φ => verifyTopeCert Ξ Φ c (.conj φ ψ)
  | .conjElimR φ c, ψ => verifyTopeCert Ξ Φ c (.conj φ ψ)
  | .disjIntroL c, .disj φ _ => verifyTopeCert Ξ Φ c φ
  | .disjIntroL _, _ => false
  | .disjIntroR c, .disj _ ψ => verifyTopeCert Ξ Φ c ψ
  | .disjIntroR _, _ => false
  | .disjElim φ ψ cDisj cL cR, χ =>
      verifyTopeCert Ξ Φ cDisj (.disj φ ψ) &&
      verifyTopeCert Ξ (φ :: Φ) cL χ &&
      verifyTopeCert Ξ (ψ :: Φ) cR χ
  | .eqRefl, .eq t₁ t₂ => decide (t₁ = t₂)
  | .eqRefl, _ => false
  | .leRefl, .le t₁ t₂ => decide (t₁ = t₂)
  | .leRefl, _ => false
  | .leZero, .le .zero t => checkCubeTyping Ξ t .interval
  | .leZero, _ => false
  | .leOne, .le t .one => checkCubeTyping Ξ t .interval
  | .leOne, _ => false
  | .leTrans mid c₁ c₂, .le r t =>
      verifyTopeCert Ξ Φ c₁ (.le r mid) && verifyTopeCert Ξ Φ c₂ (.le mid t)
  | .leTrans _ _ _, _ => false
  | .leAntisym c₁ c₂, .eq r s =>
      verifyTopeCert Ξ Φ c₁ (.le r s) && verifyTopeCert Ξ Φ c₂ (.le s r)
  | .leAntisym _ _, _ => false
  | .zeroNeOne c, .bot => verifyTopeCert Ξ Φ c (.eq .zero .one)
  | .zeroNeOne _, _ => false

/-- Soundness of the executable tope certificate checker. -/
theorem verifyTopeCert_sound {Ξ : CubeCtx} {Φ : TopeCtx} {c : TopeCert} {ψ : Tope}
    (h : verifyTopeCert Ξ Φ c ψ = true) : TopeEntails Ξ Φ ψ := by
  induction c generalizing Φ ψ with
  | assume idx =>
      simp only [verifyTopeCert] at h
      cases hget : Φ[idx]? with
      | none => simp [hget] at h
      | some φ =>
          simp only [hget, decide_eq_true_eq] at h
          subst h
          exact .assume (List.mem_of_getElem? hget)
  | topIntro =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .topIntro
  | botElim c ih =>
      exact .botElim (ih h)
  | conjIntro c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .conjIntro (ih₁ h.1) (ih₂ h.2)
  | conjElimL ψ' c ih =>
      exact .conjElimL (ih h)
  | conjElimR φ' c ih =>
      exact .conjElimR (ih h)
  | disjIntroL c ih =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .disjIntroL (ih h)
  | disjIntroR c ih =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .disjIntroR (ih h)
  | disjElim φ ψ' cDisj cL cR ihDisj ihL ihR =>
      simp only [verifyTopeCert, Bool.and_eq_true] at h
      exact .disjElim (ihDisj h.1.1) (ihL h.1.2) (ihR h.2)
  | eqRefl =>
      cases ψ <;> simp [verifyTopeCert] at h
      subst h
      exact .eqRefl
  | leRefl =>
      cases ψ <;> simp [verifyTopeCert] at h
      subst h
      exact .leRefl
  | leZero =>
      cases ψ with
      | le r t =>
          cases r <;> simp [verifyTopeCert] at h
          exact .leZero (checkCubeTyping_sound h)
      | _ => simp [verifyTopeCert] at h
  | leOne =>
      cases ψ with
      | le t s =>
          cases s <;> simp [verifyTopeCert] at h
          exact .leOne (checkCubeTyping_sound h)
      | _ => simp [verifyTopeCert] at h
  | leTrans mid c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .leTrans (ih₁ h.1) (ih₂ h.2)
  | leAntisym c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .leAntisym (ih₁ h.1) (ih₂ h.2)
  | zeroNeOne c ih =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .zeroNeOne (ih h)

/-!
## Executable Tope Certificate Tests & Substitution Witnesses
-/

namespace TopeTests

/-- 2-simplex lower boundary certificate:
in `(t₁ : 𝕀, t₂ : 𝕀)`, `t₂ ≤ t₁ ∧ t₁ ≤ 0 ⊢ t₂ = 0` via `leZero` + `leTrans` + `leAntisym`. -/
def simplex2LowerBoundaryCert : TopeCert :=
  .leAntisym
    (.leTrans (.var 0)
      (.conjElimL (.le (.var 0) .zero) (.assume 0))
      (.conjElimR (.le (.var 1) (.var 0)) (.assume 0)))
    .leZero

theorem simplex2LowerBoundary_check :
    verifyTopeCert
      [.interval, .interval]
      [.conj (.le (.var 1) (.var 0)) (.le (.var 0) .zero)]
      simplex2LowerBoundaryCert
      (.eq (.var 1) .zero) = true := by
  rfl

theorem simplex2LowerBoundary_entails :
    TopeEntails
      [.interval, .interval]
      [.conj (.le (.var 1) (.var 0)) (.le (.var 0) .zero)]
      (.eq (.var 1) .zero) :=
  verifyTopeCert_sound simplex2LowerBoundary_check

/-- 2-simplex upper boundary certificate:
in `(t₁ : 𝕀, t₂ : 𝕀)`, `t₂ ≤ t₁ ∧ 1 ≤ t₂ ⊢ t₁ = 1` via `leOne` + `leTrans` + `leAntisym`. -/
def simplex2UpperBoundaryCert : TopeCert :=
  .leAntisym
    .leOne
    (.leTrans (.var 1)
      (.conjElimR (.le (.var 1) (.var 0)) (.assume 0))
      (.conjElimL (.le .one (.var 1)) (.assume 0)))

theorem simplex2UpperBoundary_check :
    verifyTopeCert
      [.interval, .interval]
      [.conj (.le (.var 1) (.var 0)) (.le .one (.var 1))]
      simplex2UpperBoundaryCert
      (.eq (.var 0) .one) = true := by
  rfl

theorem simplex2UpperBoundary_entails :
    TopeEntails
      [.interval, .interval]
      [.conj (.le (.var 1) (.var 0)) (.le .one (.var 1))]
      (.eq (.var 0) .one) :=
  verifyTopeCert_sound simplex2UpperBoundary_check

/-- Interval endpoint certificates on projected cube product terms (`fst p`, `snd p`). -/
theorem prodFstLeZero_check :
    verifyTopeCert [.prod .interval .interval] [] .leZero (.le .zero (.fst (.var 0))) = true := by
  rfl

theorem prodSndLeOne_check :
    verifyTopeCert [.prod .interval .interval] [] .leOne (.le (.snd (.var 0)) .one) = true := by
  rfl

/-- Contradiction certificate using interval endpoints and `zeroNeOne`:
`t ≤ 0, 1 ≤ t ⊢ ⊥`. -/
def endpointContradictionCert : TopeCert :=
  .zeroNeOne (.leAntisym .leZero (.leTrans (.var 0) (.assume 1) (.assume 0)))

theorem endpointContradiction_check :
    verifyTopeCert
      [.interval]
      [.le (.var 0) .zero, .le .one (.var 0)]
      endpointContradictionCert
      .bot = true := by
  rfl

theorem endpointContradiction_entails :
    TopeEntails
      [.interval]
      [.le (.var 0) .zero, .le .one (.var 0)]
      .bot :=
  verifyTopeCert_sound endpointContradiction_check

/-- Non-trivial cube substitution witness pulling back the 2-simplex lower boundary
entailment from `[𝕀, 𝕀]` to `[𝕀 × 𝕀]` along `(fst p, snd p)`. -/
def prodToPairSubst : CubeSubst [.prod .interval .interval] [.interval, .interval] :=
  CubeSubst.cons (.fst (.var (i := 0) rfl))
    (CubeSubst.cons (.snd (.var (i := 0) rfl))
      (CubeSubst.empty _))

theorem simplex2LowerBoundary_subst_entails :
    TopeEntails
      [.prod .interval .interval]
      [.conj (.le (.snd (.var 0)) (.fst (.var 0))) (.le (.fst (.var 0)) .zero)]
      (.eq (.snd (.var 0)) .zero) :=
  simplex2LowerBoundary_entails.subst prodToPairSubst

/-- Negative sanity check: `leZero` rejects a variable of sort `unit` (not `interval`). -/
theorem reject_leZero_wrongSort :
    verifyTopeCert [.unit] [] .leZero (.le .zero (.var 0)) = false := by
  rfl

/-- Negative sanity check: `leOne` rejects an out-of-scope variable. -/
theorem reject_leOne_outOfScope :
    verifyTopeCert [] [] .leOne (.le (.var 0) .one) = false := by
  rfl

/-- Negative sanity check: `leZero` rejects reversed inequality `t ≤ 0`. -/
theorem reject_leZero_reversed :
    verifyTopeCert [.interval] [] .leZero (.le (.var 0) .zero) = false := by
  rfl

/-- Negative sanity check: invalid certificate claiming `0 = 1` from empty context is rejected. -/
theorem reject_invalid_zeroEqOne :
    verifyTopeCert [.interval] [] (.assume 0) (.eq .zero .one) = false := by
  rfl

/-- Negative sanity check: `checkCubeTyping` rejects projecting a non-product term. -/
theorem reject_checkCubeTyping_nonProd :
    checkCubeTyping [.unit] (.fst (.var 0)) .unit = false := by
  rfl

end TopeTests

end RzkCore
