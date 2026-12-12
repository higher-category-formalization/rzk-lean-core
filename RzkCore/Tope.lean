import RzkCore.Cube

/-!
# Tope Layer (`Φ`) and Proof Certificates

Second layer of the 3-layer architecture (`Ξ | Φ ⊢ ψ`).
Designed for certificate-checking: an external solver (e.g., Rzk's tope solver)
emits a `TopeCert`, and `verifyTopeCert` checks it with a soundness proof into
the inductive `TopeEntails` judgment.

Riehl–Shulman (2017), §3.1 gives the ordered cover `r ≤ s ∨ s ≤ r` on
the directed interval. Figure 2 gives equality symmetry, transitivity and
substitution into topes. Order transport is two uses of that substitution,
one per operand. Pair and projection congruence follow by substitution
into reflexive product and projection equalities. The executable verifier
checks the sort of every formula before applying a rule, including the
formulas of local disjunction branches.

For the unit cube any two sorted terms are equal. For products the two
projections compute on pairs and pairing both projections recovers the
product term. These are explicit certificates, with reversed equations
available via symmetry. The auxiliary interval, its lattice and modal
context shifts of v0.11.4 remain outside this calculus. Projection congruence is an
explicit declarative rule. The release solver misses it for equality
between product variables, as shown by `tests/tope/projection-release-gap.rzk`.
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

/-- Equalities compare cube terms of the same sort; inequalities compare interval terms. -/
def Tope.checkScope (Ξ : CubeCtx) : Tope → Bool
  | .top | .bot => true
  | .eq s t =>
      match inferCubeType Ξ s, inferCubeType Ξ t with
      | some I, some J => decide (I = J)
      | _, _ => false
  | .le s t => checkCubeTyping Ξ s .interval && checkCubeTyping Ξ t .interval
  | .conj φ ψ | .disj φ ψ => φ.checkScope Ξ && ψ.checkScope Ξ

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
  | leTotal {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} :
      CubeTyping Ξ r .interval → CubeTyping Ξ s .interval →
      TopeEntails Ξ Φ (.disj (.le r s) (.le s r))
  | eqSymm {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} :
      TopeEntails Ξ Φ (.eq r s) → TopeEntails Ξ Φ (.eq s r)
  | eqTrans {Ξ : CubeCtx} {Φ : TopeCtx} {r s t : CubeTerm} :
      TopeEntails Ξ Φ (.eq r s) → TopeEntails Ξ Φ (.eq s t) → TopeEntails Ξ Φ (.eq r t)
  | leCongr {Ξ : CubeCtx} {Φ : TopeCtx} {r s t u : CubeTerm} :
      TopeEntails Ξ Φ (.eq r t) → TopeEntails Ξ Φ (.eq s u) →
      TopeEntails Ξ Φ (.le r s) → TopeEntails Ξ Φ (.le t u)
  | eqPair {Ξ : CubeCtx} {Φ : TopeCtx} {r s t u : CubeTerm} :
      TopeEntails Ξ Φ (.eq r t) → TopeEntails Ξ Φ (.eq s u) →
      TopeEntails Ξ Φ (.eq (.pair r s) (.pair t u))
  | eqFst {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} :
      TopeEntails Ξ Φ (.eq r s) → TopeEntails Ξ Φ (.eq (.fst r) (.fst s))
  | eqSnd {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} :
      TopeEntails Ξ Φ (.eq r s) → TopeEntails Ξ Φ (.eq (.snd r) (.snd s))
  | unitUnique {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} :
      CubeTyping Ξ r .unit → CubeTyping Ξ s .unit → TopeEntails Ξ Φ (.eq r s)
  | fstBeta {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} {I J : Cube} :
      CubeTyping Ξ r I → CubeTyping Ξ s J → TopeEntails Ξ Φ (.eq (.fst (.pair r s)) r)
  | sndBeta {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} {I J : Cube} :
      CubeTyping Ξ r I → CubeTyping Ξ s J → TopeEntails Ξ Φ (.eq (.snd (.pair r s)) s)
  | prodEta {Ξ : CubeCtx} {Φ : TopeCtx} {p : CubeTerm} {I J : Cube} :
      CubeTyping Ξ p (.prod I J) → TopeEntails Ξ Φ (.eq (.pair (.fst p) (.snd p)) p)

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

/-- Cube substitution preserves the scope and operand sorts of a tope formula. -/
theorem Tope.checkScope_subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) {φ : Tope}
    (h : φ.checkScope Ξ = true) : (φ.subst σ).checkScope Ξ' = true := by
  induction φ with
  | top | bot => rfl
  | eq s t =>
      cases hs : inferCubeType Ξ s <;> cases ht : inferCubeType Ξ t <;>
        simp [checkScope, hs, ht] at h
      simpa [Tope.subst, checkScope, inferCubeType_subst σ hs, inferCubeType_subst σ ht]
        using h
  | le s t =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [Tope.subst, checkScope, Bool.and_eq_true]
      exact ⟨checkCubeTyping_complete ((checkCubeTyping_sound h.1).subst σ),
        checkCubeTyping_complete ((checkCubeTyping_sound h.2).subst σ)⟩
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [Tope.subst, checkScope, Bool.and_eq_true]
      exact ⟨ihφ h.1, ihψ h.2⟩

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
  | leTotal hr hs => exact .leTotal (hr.subst σ) (hs.subst σ)
  | eqSymm _ ih => exact .eqSymm ih
  | eqTrans _ _ ih₁ ih₂ => exact .eqTrans ih₁ ih₂
  | leCongr _ _ _ ih₁ ih₂ ih₃ => exact .leCongr ih₁ ih₂ ih₃
  | eqPair _ _ ih₁ ih₂ => exact .eqPair ih₁ ih₂
  | eqFst _ ih => exact .eqFst ih
  | eqSnd _ ih => exact .eqSnd ih
  | unitUnique hr hs => exact .unitUnique (hr.subst σ) (hs.subst σ)
  | fstBeta hr hs => exact .fstBeta (hr.subst σ) (hs.subst σ)
  | sndBeta hr hs => exact .sndBeta (hr.subst σ) (hs.subst σ)
  | prodEta hp => exact .prodEta (hp.subst σ)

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
  | leTotal
  | eqSymm (c : TopeCert)
  | eqTrans (mid : CubeTerm) (c₁ c₂ : TopeCert)
  | leCongr (left right : CubeTerm) (c₁ c₂ cLe : TopeCert)
  | eqPair (c₁ c₂ : TopeCert)
  | eqFst (c : TopeCert)
  | eqSnd (c : TopeCert)
  | unitUnique
  | fstBeta
  | sndBeta
  | prodEta
  deriving Repr, DecidableEq

/-- Check the goal of each node, including the goals that introduce branch assumptions. -/
private def verifyTopeCertNode (Ξ : CubeCtx) (Φ : TopeCtx) (cert : TopeCert) (goal : Tope) : Bool :=
  goal.checkScope Ξ &&
    match cert, goal with
    | .assume idx, ψ =>
        match Φ[idx]? with
        | some φ => decide (φ = ψ)
        | none => false
    | .topIntro, .top => true
    | .topIntro, _ => false
    | .botElim c, _ => verifyTopeCertNode Ξ Φ c .bot
    | .conjIntro c₁ c₂, .conj φ ψ =>
        verifyTopeCertNode Ξ Φ c₁ φ && verifyTopeCertNode Ξ Φ c₂ ψ
    | .conjIntro _ _, _ => false
    | .conjElimL ψ c, φ => verifyTopeCertNode Ξ Φ c (.conj φ ψ)
    | .conjElimR φ c, ψ => verifyTopeCertNode Ξ Φ c (.conj φ ψ)
    | .disjIntroL c, .disj φ _ => verifyTopeCertNode Ξ Φ c φ
    | .disjIntroL _, _ => false
    | .disjIntroR c, .disj _ ψ => verifyTopeCertNode Ξ Φ c ψ
    | .disjIntroR _, _ => false
    | .disjElim φ ψ cDisj cL cR, χ =>
        verifyTopeCertNode Ξ Φ cDisj (.disj φ ψ) &&
        verifyTopeCertNode Ξ (φ :: Φ) cL χ &&
        verifyTopeCertNode Ξ (ψ :: Φ) cR χ
    | .eqRefl, .eq t₁ t₂ => decide (t₁ = t₂)
    | .eqRefl, _ => false
    | .leRefl, .le t₁ t₂ => decide (t₁ = t₂)
    | .leRefl, _ => false
    | .leZero, .le .zero t => checkCubeTyping Ξ t .interval
    | .leZero, _ => false
    | .leOne, .le t .one => checkCubeTyping Ξ t .interval
    | .leOne, _ => false
    | .leTrans mid c₁ c₂, .le r t =>
        verifyTopeCertNode Ξ Φ c₁ (.le r mid) && verifyTopeCertNode Ξ Φ c₂ (.le mid t)
    | .leTrans _ _ _, _ => false
    | .leAntisym c₁ c₂, .eq r s =>
        verifyTopeCertNode Ξ Φ c₁ (.le r s) && verifyTopeCertNode Ξ Φ c₂ (.le s r)
    | .leAntisym _ _, _ => false
    | .zeroNeOne c, .bot => verifyTopeCertNode Ξ Φ c (.eq .zero .one)
    | .zeroNeOne _, _ => false

    | .leTotal, .disj (.le r s) (.le s' r') =>
        decide (r = r' ∧ s = s') && checkCubeTyping Ξ r .interval && checkCubeTyping Ξ s .interval
    | .leTotal, _ => false
    | .eqSymm c, .eq r s => verifyTopeCertNode Ξ Φ c (.eq s r)
    | .eqSymm _, _ => false
    | .eqTrans mid c₁ c₂, .eq r t =>
        verifyTopeCertNode Ξ Φ c₁ (.eq r mid) && verifyTopeCertNode Ξ Φ c₂ (.eq mid t)
    | .eqTrans _ _ _, _ => false
    | .leCongr r s c₁ c₂ cLe, .le t u =>
        verifyTopeCertNode Ξ Φ c₁ (.eq r t) && verifyTopeCertNode Ξ Φ c₂ (.eq s u) &&
          verifyTopeCertNode Ξ Φ cLe (.le r s)
    | .leCongr _ _ _ _ _, _ => false
    | .eqPair c₁ c₂, .eq (.pair r s) (.pair t u) =>
        verifyTopeCertNode Ξ Φ c₁ (.eq r t) && verifyTopeCertNode Ξ Φ c₂ (.eq s u)
    | .eqPair _ _, _ => false
    | .eqFst c, .eq (.fst r) (.fst s) => verifyTopeCertNode Ξ Φ c (.eq r s)
    | .eqFst _, _ => false
    | .eqSnd c, .eq (.snd r) (.snd s) => verifyTopeCertNode Ξ Φ c (.eq r s)
    | .eqSnd _, _ => false
    | .unitUnique, .eq r s => checkCubeTyping Ξ r .unit && checkCubeTyping Ξ s .unit
    | .unitUnique, _ => false
    -- The node's scope check types the entire pair, including the discarded component.
    | .fstBeta, .eq (.fst (.pair r _)) t => decide (r = t)
    | .fstBeta, _ => false
    | .sndBeta, .eq (.snd (.pair _ s)) t => decide (s = t)
    | .sndBeta, _ => false
    | .prodEta, .eq r p => decide (r = .pair (.fst p) (.snd p))
    | .prodEta, _ => false

/-- Check all initial assumptions and every certificate goal in its local context. -/
def verifyTopeCert (Ξ : CubeCtx) (Φ : TopeCtx) (cert : TopeCert) (goal : Tope) : Bool :=
  Φ.all (Tope.checkScope Ξ) && verifyTopeCertNode Ξ Φ cert goal

private theorem eqLeftTyped {Ξ : CubeCtx} {r s : CubeTerm}
    (h : (Tope.eq r s).checkScope Ξ = true) : ∃ I, CubeTyping Ξ r I := by
  cases hr : inferCubeType Ξ r with
  | none => simp [Tope.checkScope, hr] at h
  | some I => exact ⟨I, inferCubeType_sound hr⟩

private theorem verifyTopeCertNode_sound {Ξ : CubeCtx} {Φ : TopeCtx} {c : TopeCert} {ψ : Tope}
    (h : verifyTopeCertNode Ξ Φ c ψ = true) : TopeEntails Ξ Φ ψ := by
  induction c generalizing Φ ψ <;> rw [verifyTopeCertNode.eq_def] at h <;>
    simp only [Bool.and_eq_true] at h <;> obtain ⟨scope, h⟩ := h
  case assume idx =>
      cases hget : Φ[idx]? with
      | none => simp [hget] at h
      | some φ =>
          simp only [hget, decide_eq_true_eq] at h
          subst h
          exact .assume (List.mem_of_getElem? hget)
  case topIntro =>
      cases ψ <;> simp at h
      exact .topIntro
  case botElim c ih =>
      exact .botElim (ih h)
  case conjIntro c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp at h
      exact .conjIntro (ih₁ h.1) (ih₂ h.2)
  case conjElimL ψ' c ih =>
      exact .conjElimL (ih h)
  case conjElimR φ' c ih =>
      exact .conjElimR (ih h)
  case disjIntroL c ih =>
      cases ψ <;> simp at h
      exact .disjIntroL (ih h)
  case disjIntroR c ih =>
      cases ψ <;> simp at h
      exact .disjIntroR (ih h)
  case disjElim φ ψ' cDisj cL cR ihDisj ihL ihR =>
      exact .disjElim (ihDisj h.1.1) (ihL h.1.2) (ihR h.2)
  case eqRefl =>
      cases ψ <;> simp at h
      subst h
      exact .eqRefl
  case leRefl =>
      cases ψ <;> simp at h
      subst h
      exact .leRefl
  case leZero =>
      cases ψ with
      | le r t =>
          cases r <;> simp at h
          exact .leZero (checkCubeTyping_sound h)
      | _ => simp at h
  case leOne =>
      cases ψ with
      | le t s =>
          cases s <;> simp at h
          exact .leOne (checkCubeTyping_sound h)
      | _ => simp at h
  case leTrans mid c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp at h
      exact .leTrans (ih₁ h.1) (ih₂ h.2)
  case leAntisym c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp at h
      exact .leAntisym (ih₁ h.1) (ih₂ h.2)
  case zeroNeOne c ih =>
      cases ψ <;> simp at h
      exact .zeroNeOne (ih h)
  case leTotal =>
      cases ψ with
      | disj φ χ =>
          cases φ <;> cases χ <;> simp at h
          obtain ⟨⟨heq, hr⟩, hs⟩ := h
          obtain ⟨rfl, rfl⟩ := heq
          exact .leTotal (checkCubeTyping_sound hr) (checkCubeTyping_sound hs)
      | _ => simp at h
  case eqSymm c ih =>
      cases ψ <;> simp at h
      exact .eqSymm (ih h)
  case eqTrans mid c₁ c₂ ih₁ ih₂ =>
      cases ψ <;> simp at h
      exact .eqTrans (ih₁ h.1) (ih₂ h.2)
  case leCongr r s c₁ c₂ cLe ih₁ ih₂ ihLe =>
      cases ψ <;> simp at h
      exact .leCongr (ih₁ h.1.1) (ih₂ h.1.2) (ihLe h.2)
  case eqPair c₁ c₂ ih₁ ih₂ =>
      cases ψ with
      | eq a b =>
          cases a <;> cases b <;> simp at h
          exact .eqPair (ih₁ h.1) (ih₂ h.2)
      | _ => simp at h
  case eqFst c ih =>
      cases ψ with
      | eq a b =>
          cases a <;> cases b <;> simp at h
          exact .eqFst (ih h)
      | _ => simp at h
  case eqSnd c ih =>
      cases ψ with
      | eq a b =>
          cases a <;> cases b <;> simp at h
          exact .eqSnd (ih h)
      | _ => simp at h
  case unitUnique =>
      cases ψ <;> simp at h
      exact .unitUnique (checkCubeTyping_sound h.1) (checkCubeTyping_sound h.2)
  case fstBeta =>
      cases ψ with
      | eq r t =>
          cases r <;> simp at h
          rename_i p
          cases p <;> simp at h
          subst t
          obtain ⟨_, ht⟩ := eqLeftTyped scope
          cases ht with | fst hp =>
            cases hp with | pair hr hs => exact .fstBeta hr hs
      | _ => simp at h
  case sndBeta =>
      cases ψ with
      | eq r t =>
          cases r <;> simp at h
          rename_i p
          cases p <;> simp at h
          subst t
          obtain ⟨_, ht⟩ := eqLeftTyped scope
          cases ht with | snd hp =>
            cases hp with | pair hr hs => exact .sndBeta hr hs
      | _ => simp at h
  case prodEta =>
      cases ψ <;> simp at h
      subst h
      obtain ⟨_, ht⟩ := eqLeftTyped scope
      cases ht with | pair hf _ =>
        cases hf with | fst hp => exact .prodEta hp

/-- An accepted certificate yields an entailment of its checked goal. -/
theorem verifyTopeCert_sound {Ξ : CubeCtx} {Φ : TopeCtx} {c : TopeCert} {ψ : Tope}
    (h : verifyTopeCert Ξ Φ c ψ = true) : TopeEntails Ξ Φ ψ := by
  simp only [verifyTopeCert, Bool.and_eq_true] at h
  exact verifyTopeCertNode_sound h.2

/-- Initial assumptions and the goal of an accepted certificate are sorted. -/
theorem verifyTopeCert_sorted {Ξ : CubeCtx} {Φ : TopeCtx} {c : TopeCert} {ψ : Tope}
    (h : verifyTopeCert Ξ Φ c ψ = true) :
    (∀ φ ∈ Φ, φ.checkScope Ξ = true) ∧ ψ.checkScope Ξ = true := by
  simp only [verifyTopeCert, Bool.and_eq_true, List.all_eq_true] at h
  have hnode := h.2
  rw [verifyTopeCertNode.eq_def] at hnode
  simp only [Bool.and_eq_true] at hnode
  exact ⟨h.1, hnode.1⟩

/-- Substitute the intermediate terms and formulas stored in a certificate. -/
def TopeCert.subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) : TopeCert → TopeCert
  | .assume i => .assume i
  | .topIntro => .topIntro
  | .botElim c => .botElim (c.subst σ)
  | .conjIntro c d => .conjIntro (c.subst σ) (d.subst σ)
  | .conjElimL ψ c => .conjElimL (ψ.subst σ) (c.subst σ)
  | .conjElimR φ c => .conjElimR (φ.subst σ) (c.subst σ)
  | .disjIntroL c => .disjIntroL (c.subst σ)
  | .disjIntroR c => .disjIntroR (c.subst σ)
  | .disjElim φ ψ c d e => .disjElim (φ.subst σ) (ψ.subst σ) (c.subst σ) (d.subst σ) (e.subst σ)
  | .eqRefl => .eqRefl
  | .leRefl => .leRefl
  | .leZero => .leZero
  | .leOne => .leOne
  | .leTrans mid c d => .leTrans (mid.subst σ) (c.subst σ) (d.subst σ)
  | .leAntisym c d => .leAntisym (c.subst σ) (d.subst σ)
  | .zeroNeOne c => .zeroNeOne (c.subst σ)
  | .leTotal => .leTotal
  | .eqSymm c => .eqSymm (c.subst σ)
  | .eqTrans mid c d => .eqTrans (mid.subst σ) (c.subst σ) (d.subst σ)
  | .leCongr r s c d e => .leCongr (r.subst σ) (s.subst σ) (c.subst σ) (d.subst σ) (e.subst σ)
  | .eqPair c d => .eqPair (c.subst σ) (d.subst σ)
  | .eqFst c => .eqFst (c.subst σ)
  | .eqSnd c => .eqSnd (c.subst σ)
  | .unitUnique => .unitUnique
  | .fstBeta => .fstBeta
  | .sndBeta => .sndBeta
  | .prodEta => .prodEta

private theorem verifyTopeCertNode_subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {Φ : TopeCtx} {c : TopeCert} {ψ : Tope} (h : verifyTopeCertNode Ξ Φ c ψ = true) :
    verifyTopeCertNode Ξ' (TopeCtx.subst σ Φ) (c.subst σ) (ψ.subst σ) = true := by
  induction c generalizing Φ ψ <;>
    rw [verifyTopeCertNode.eq_def] at h <;>
    simp only [Bool.and_eq_true] at h <;>
    rw [verifyTopeCertNode.eq_def] <;>
    simp only [Bool.and_eq_true] <;>
    refine ⟨Tope.checkScope_subst σ h.1, ?_⟩ <;>
    replace h := h.2
  case assume idx =>
    cases hget : Φ[idx]? with
    | none => simp [hget] at h
    | some φ =>
        simp only [hget, decide_eq_true_eq] at h
        simp [TopeCert.subst, TopeCtx.subst, hget, h]
  case topIntro =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
  case botElim c ih =>
    exact ih h
  case conjIntro c d ihc ihd =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact ⟨ihc h.1, ihd h.2⟩
  case conjElimL _ c ih | conjElimR _ c ih =>
    exact ih h
  case disjIntroL c ih | disjIntroR c ih =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact ih h
  case disjElim φ χ c d e ihc ihd ihe =>
    simp only [TopeCert.subst, Bool.and_eq_true]
    exact ⟨⟨ihc h.1.1, ihd h.1.2⟩, ihe h.2⟩
  case eqRefl | leRefl =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact congrArg (CubeTerm.subst σ) h
  case leZero =>
    cases ψ with
    | le r s =>
        cases r <;> simp [TopeCert.subst, Tope.subst, CubeTerm.subst] at h ⊢
        exact checkCubeTyping_complete ((checkCubeTyping_sound h).subst σ)
    | _ => simp at h
  case leOne =>
    cases ψ with
    | le r s =>
        cases s <;> simp [TopeCert.subst, Tope.subst, CubeTerm.subst] at h ⊢
        exact checkCubeTyping_complete ((checkCubeTyping_sound h).subst σ)
    | _ => simp at h
  case leTrans mid c d ihc ihd | leAntisym c d ihc ihd =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact ⟨ihc h.1, ihd h.2⟩
  case zeroNeOne c ih =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact ih h
  case leTotal =>
    cases ψ with
    | disj φ χ =>
        cases φ <;> cases χ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
        obtain ⟨⟨⟨rfl, rfl⟩, hr⟩, hs⟩ := h
        simp [checkCubeTyping_complete ((checkCubeTyping_sound hr).subst σ),
          checkCubeTyping_complete ((checkCubeTyping_sound hs).subst σ)]
    | _ => simp at h
  case eqSymm c ih =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact ih h
  case eqTrans mid c d ihc ihd =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact ⟨ihc h.1, ihd h.2⟩
  case leCongr r s c d e ihc ihd ihe =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact ⟨⟨ihc h.1.1, ihd h.1.2⟩, ihe h.2⟩
  case eqPair c d ihc ihd =>
    cases ψ with
    | eq r s =>
        cases r <;> cases s <;> simp [TopeCert.subst, Tope.subst, CubeTerm.subst] at h ⊢
        exact ⟨ihc h.1, ihd h.2⟩
    | _ => simp at h
  case eqFst c ih | eqSnd c ih =>
    cases ψ with
    | eq r s =>
        cases r <;> cases s <;> simp [TopeCert.subst, Tope.subst, CubeTerm.subst] at h ⊢
        exact ih h
    | _ => simp at h
  case unitUnique =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact ⟨checkCubeTyping_complete ((checkCubeTyping_sound h.1).subst σ),
      checkCubeTyping_complete ((checkCubeTyping_sound h.2).subst σ)⟩
  case fstBeta | sndBeta =>
    cases ψ with
    | eq r s =>
        cases r <;> simp at h
        rename_i p
        cases p <;> simp [TopeCert.subst, Tope.subst, CubeTerm.subst] at h ⊢
        exact congrArg (CubeTerm.subst σ) h
    | _ => simp at h
  case prodEta =>
    cases ψ <;> simp [TopeCert.subst, Tope.subst] at h ⊢
    exact congrArg (CubeTerm.subst σ) h

/-- An accepted certificate stays accepted under well-typed cube substitution. -/
theorem verifyTopeCert_subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {Φ : TopeCtx} {c : TopeCert} {ψ : Tope} (h : verifyTopeCert Ξ Φ c ψ = true) :
    verifyTopeCert Ξ' (TopeCtx.subst σ Φ) (c.subst σ) (ψ.subst σ) = true := by
  simp only [verifyTopeCert, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨?_, verifyTopeCertNode_subst σ h.2⟩
  intro ψ' hmem
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hmem
  exact Tope.checkScope_subst σ (h.1 φ hφ)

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

/-- The two orders of distinct variables give a cover of the directed square. -/
theorem orderedSquare_check :
    verifyTopeCert [.interval, .interval] [] .leTotal
      (.disj (.le (.var 0) (.var 1)) (.le (.var 1) (.var 0))) = true := rfl

theorem orderedSquare_subst_check :
    verifyTopeCert [.prod .interval .interval] [] .leTotal
      (.disj (.le (.fst (.var 0)) (.snd (.var 0))) (.le (.snd (.var 0)) (.fst (.var 0)))) = true :=
  verifyTopeCert_subst prodToPairSubst orderedSquare_check

private def orderedSquareBranches : TopeCert :=
  .disjElim (.le (.var 0) (.var 1)) (.le (.var 1) (.var 0)) .leTotal
    (.disjIntroL (.assume 0)) (.disjIntroR (.assume 0))

example : verifyTopeCert [.interval, .interval] [] orderedSquareBranches
    (.disj (.le (.var 0) (.var 1)) (.le (.var 1) (.var 0))) = true := rfl

/-- Equality in a branch transports the lower endpoint comparison. -/
theorem transportedEndpoint_check :
    verifyTopeCert [.interval, .interval] [.eq (.var 0) .zero]
      (.leCongr .zero (.var 1) (.eqSymm (.assume 0)) .eqRefl .leZero)
      (.le (.var 0) (.var 1)) = true := rfl

/-- Pair equality can be constructed from its coordinates and projected to an endpoint. -/
theorem pairEndpoint_check :
    verifyTopeCert [.interval] [.eq (.var 0) .zero]
      (.eqSnd (.eqPair .eqRefl (.assume 0)))
      (.eq (.snd (.pair .star (.var 0))) (.snd (.pair .star .zero))) = true := rfl

example : verifyTopeCert [.prod .interval .interval, .prod .interval .interval]
    [.eq (.var 0) (.var 1)] (.eqFst (.assume 0))
    (.eq (.fst (.var 0)) (.fst (.var 1))) = true := rfl

example : verifyTopeCert [.interval, .unit] [.eq (.var 0) (.var 1)]
    (.assume 0) (.eq (.var 0) (.var 1)) = false := rfl

example : verifyTopeCert [.unit, .unit] [] .leTotal
    (.disj (.le (.var 0) (.var 1)) (.le (.var 1) (.var 0))) = false := rfl

example : verifyTopeCert [.interval, .interval] [] .leTotal
    (.disj (.le (.var 0) (.var 1)) (.le (.var 0) (.var 1))) = false := rfl

example : verifyTopeCert [.interval] []
    (.disjElim .top (.eq (.var 1) .zero) (.disjIntroL .topIntro) .topIntro .topIntro)
    .top = false := rfl

end TopeTests

end RzkCore
