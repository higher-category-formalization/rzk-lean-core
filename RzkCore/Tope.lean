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

/-- Explicit proof certificates for the propositional/order fragment of tope entailment. -/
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
  | leTrans (mid : CubeTerm) (c₁ c₂ : TopeCert)
  | leAntisym (c₁ c₂ : TopeCert)
  | zeroNeOne (c : TopeCert)
  deriving Repr, DecidableEq

/-- Executable certificate checker for tope entailment. -/
def verifyTopeCert (Φ : TopeCtx) : TopeCert → Tope → Bool
  | .assume idx, ψ =>
      match Φ[idx]? with
      | some φ => decide (φ = ψ)
      | none => false
  | .topIntro, .top => true
  | .topIntro, _ => false
  | .botElim c, _ => verifyTopeCert Φ c .bot
  | .conjIntro c₁ c₂, .conj φ ψ =>
      verifyTopeCert Φ c₁ φ && verifyTopeCert Φ c₂ ψ
  | .conjIntro _ _, _ => false
  | .conjElimL ψ c, φ => verifyTopeCert Φ c (.conj φ ψ)
  | .conjElimR φ c, ψ => verifyTopeCert Φ c (.conj φ ψ)
  | .disjIntroL c, .disj φ _ => verifyTopeCert Φ c φ
  | .disjIntroL _, _ => false
  | .disjIntroR c, .disj _ ψ => verifyTopeCert Φ c ψ
  | .disjIntroR _, _ => false
  | .disjElim φ ψ cDisj cL cR, χ =>
      verifyTopeCert Φ cDisj (.disj φ ψ) &&
      verifyTopeCert (φ :: Φ) cL χ &&
      verifyTopeCert (ψ :: Φ) cR χ
  | .eqRefl, .eq t₁ t₂ => decide (t₁ = t₂)
  | .eqRefl, _ => false
  | .leRefl, .le t₁ t₂ => decide (t₁ = t₂)
  | .leRefl, _ => false
  | .leTrans mid c₁ c₂, .le r t =>
      verifyTopeCert Φ c₁ (.le r mid) && verifyTopeCert Φ c₂ (.le mid t)
  | .leTrans _ _ _, _ => false
  | .leAntisym c₁ c₂, .eq r s =>
      verifyTopeCert Φ c₁ (.le r s) && verifyTopeCert Φ c₂ (.le s r)
  | .leAntisym _ _, _ => false
  | .zeroNeOne c, .bot => verifyTopeCert Φ c (.eq .zero .one)
  | .zeroNeOne _, _ => false

/-- Soundness of the executable tope certificate checker. -/
theorem verifyTopeCert_sound {Ξ : CubeCtx} {Φ : TopeCtx} {c : TopeCert} {ψ : Tope}
    (h : verifyTopeCert Φ c ψ = true) : TopeEntails Ξ Φ ψ := by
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
  | leTrans mid c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .leTrans (ih₁ h.1) (ih₂ h.2)
  | leAntisym c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .leAntisym (ih₁ h.1) (ih₂ h.2)
  | zeroNeOne c ih =>
      cases ψ <;> simp [verifyTopeCert] at h
      exact .zeroNeOne (ih h)

end RzkCore
