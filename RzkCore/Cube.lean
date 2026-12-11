/-!
# Cube Layer (`Ξ`) of Rzk Core

First layer of the 3-layer RSTT / Rzk architecture:
`Type/Term --π₁--> Tope --π₀--> Cube`.
Supports the directed interval `2` (`𝕀`), unit cube `1`, and cube products.
-/

namespace RzkCore

/-- Cube sorts (simplicial / cubical base objects). -/
inductive Cube where
  | unit : Cube
  | interval : Cube
  | prod : Cube → Cube → Cube
  deriving Repr, DecidableEq

/-- Cube context `Ξ` represented via de Bruijn levels / list of cube sorts. -/
abbrev CubeCtx := List Cube

/-- Cube terms `Ξ ⊢ t : I`. -/
inductive CubeTerm where
  | var : Nat → CubeTerm
  | star : CubeTerm
  | zero : CubeTerm
  | one : CubeTerm
  | pair : CubeTerm → CubeTerm → CubeTerm
  | fst : CubeTerm → CubeTerm
  | snd : CubeTerm → CubeTerm
  deriving Repr, DecidableEq

/-- Cube typing judgment `Ξ ⊢ t : I`. -/
inductive CubeTyping : CubeCtx → CubeTerm → Cube → Prop where
  | var {Ξ : CubeCtx} {i : Nat} {I : Cube} :
      Ξ[i]? = some I → CubeTyping Ξ (.var i) I
  | star {Ξ : CubeCtx} :
      CubeTyping Ξ .star .unit
  | zero {Ξ : CubeCtx} :
      CubeTyping Ξ .zero .interval
  | one {Ξ : CubeCtx} :
      CubeTyping Ξ .one .interval
  | pair {Ξ : CubeCtx} {t₁ t₂ : CubeTerm} {I J : Cube} :
      CubeTyping Ξ t₁ I → CubeTyping Ξ t₂ J →
      CubeTyping Ξ (.pair t₁ t₂) (.prod I J)
  | fst {Ξ : CubeCtx} {t : CubeTerm} {I J : Cube} :
      CubeTyping Ξ t (.prod I J) → CubeTyping Ξ (.fst t) I
  | snd {Ξ : CubeCtx} {t : CubeTerm} {I J : Cube} :
      CubeTyping Ξ t (.prod I J) → CubeTyping Ξ (.snd t) J

/-- Infer the unique cube sort of a cube term in context `Ξ`, if well-typed. -/
def inferCubeType (Ξ : CubeCtx) : CubeTerm → Option Cube
  | .var i => Ξ[i]?
  | .star => some .unit
  | .zero => some .interval
  | .one => some .interval
  | .pair t₁ t₂ =>
      match inferCubeType Ξ t₁, inferCubeType Ξ t₂ with
      | some I, some J => some (.prod I J)
      | _, _ => none
  | .fst t =>
      match inferCubeType Ξ t with
      | some (.prod I _) => some I
      | _ => none
  | .snd t =>
      match inferCubeType Ξ t with
      | some (.prod _ J) => some J
      | _ => none

/-- Executable cube typing checker `Ξ ⊢ t : I`. -/
def checkCubeTyping (Ξ : CubeCtx) (t : CubeTerm) (I : Cube) : Bool :=
  decide (inferCubeType Ξ t = some I)

/-- Soundness of cube sort inference. -/
theorem inferCubeType_sound {Ξ : CubeCtx} {t : CubeTerm} {I : Cube}
    (h : inferCubeType Ξ t = some I) : CubeTyping Ξ t I := by
  induction t generalizing I with
  | var i =>
      exact .var h
  | star =>
      simp [inferCubeType] at h
      subst h
      exact .star
  | zero =>
      simp [inferCubeType] at h
      subst h
      exact .zero
  | one =>
      simp [inferCubeType] at h
      subst h
      exact .one
  | pair t₁ t₂ ih₁ ih₂ =>
      simp only [inferCubeType] at h
      cases h₁ : inferCubeType Ξ t₁ with
      | none => simp [h₁] at h
      | some I₁ =>
          cases h₂ : inferCubeType Ξ t₂ with
          | none => simp [h₁, h₂] at h
          | some I₂ =>
              simp [h₁, h₂] at h
              subst h
              exact .pair (ih₁ h₁) (ih₂ h₂)
  | fst t ih =>
      simp only [inferCubeType] at h
      cases ht : inferCubeType Ξ t with
      | none => simp [ht] at h
      | some K =>
          cases K with
          | prod I₁ I₂ =>
              simp [ht] at h
              subst h
              exact .fst (ih ht)
          | unit => simp [ht] at h
          | interval => simp [ht] at h
  | snd t ih =>
      simp only [inferCubeType] at h
      cases ht : inferCubeType Ξ t with
      | none => simp [ht] at h
      | some K =>
          cases K with
          | prod I₁ I₂ =>
              simp [ht] at h
              subst h
              exact .snd (ih ht)
          | unit => simp [ht] at h
          | interval => simp [ht] at h

/-- Completeness of cube sort inference. -/
theorem inferCubeType_complete {Ξ : CubeCtx} {t : CubeTerm} {I : Cube}
    (h : CubeTyping Ξ t I) : inferCubeType Ξ t = some I := by
  induction h with
  | var hget => exact hget
  | star => rfl
  | zero => rfl
  | one => rfl
  | pair _ _ ih₁ ih₂ => simp [inferCubeType, ih₁, ih₂]
  | fst _ ih => simp [inferCubeType, ih]
  | snd _ ih => simp [inferCubeType, ih]

/-- Soundness of the executable cube typing checker. -/
theorem checkCubeTyping_sound {Ξ : CubeCtx} {t : CubeTerm} {I : Cube}
    (h : checkCubeTyping Ξ t I = true) : CubeTyping Ξ t I := by
  simp only [checkCubeTyping, decide_eq_true_eq] at h
  exact inferCubeType_sound h

/-- Completeness of the executable cube typing checker. -/
theorem checkCubeTyping_complete {Ξ : CubeCtx} {t : CubeTerm} {I : Cube}
    (h : CubeTyping Ξ t I) : checkCubeTyping Ξ t I = true := by
  simp only [checkCubeTyping, decide_eq_true_eq]
  exact inferCubeType_complete h

/-- Uniqueness of cube sorts for well-typed cube terms. -/
theorem CubeTyping.unique {Ξ : CubeCtx} {t : CubeTerm} {I J : Cube}
    (h₁ : CubeTyping Ξ t I) (h₂ : CubeTyping Ξ t J) : I = J := by
  have hi := inferCubeType_complete h₁
  have hj := inferCubeType_complete h₂
  rw [hi] at hj
  injection hj

/--
Well-typed cube substitution `σ : CubeSubst Ξ' Ξ` (a morphism `Ξ' → Ξ` in the
category of cube contexts), assigning to each variable `(i : I)` declared in `Ξ`
a well-typed cube term `Ξ' ⊢ σ.apply i : I`.
-/
structure CubeSubst (Ξ' Ξ : CubeCtx) where
  /-- Action of the substitution on cube variable indices. -/
  apply : Nat → CubeTerm
  /-- Every variable declared in `Ξ` maps to a well-typed cube term in `Ξ'`. -/
  typing : ∀ {i : Nat} {I : Cube}, Ξ[i]? = some I → CubeTyping Ξ' (apply i) I

/-- Apply a well-typed cube substitution `σ : CubeSubst Ξ' Ξ` to a cube term. -/
def CubeTerm.subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) : CubeTerm → CubeTerm
  | .var i => σ.apply i
  | .star => .star
  | .zero => .zero
  | .one => .one
  | .pair t₁ t₂ => .pair (t₁.subst σ) (t₂.subst σ)
  | .fst t => .fst (t.subst σ)
  | .snd t => .snd (t.subst σ)

/-- Well-typed cube substitution preserves cube typing:
if `Ξ ⊢ t : I` and `σ : CubeSubst Ξ' Ξ`, then `Ξ' ⊢ t[σ] : I`. -/
theorem CubeTyping.subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {t : CubeTerm} {I : Cube} (ht : CubeTyping Ξ t I) :
    CubeTyping Ξ' (t.subst σ) I := by
  induction ht with
  | var h => exact σ.typing h
  | star => exact .star
  | zero => exact .zero
  | one => exact .one
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

/-- Identity cube substitution `CubeSubst Ξ Ξ`. -/
def CubeSubst.id (Ξ : CubeCtx) : CubeSubst Ξ Ξ where
  apply := CubeTerm.var
  typing h := CubeTyping.var h

/-- Empty-target cube substitution `CubeSubst Ξ []` (terminal morphism into the empty context). -/
def CubeSubst.empty (Ξ : CubeCtx) : CubeSubst Ξ [] where
  apply := CubeTerm.var
  typing h := by cases h

/-- Composition of well-typed cube substitutions `τ ∘ σ : CubeSubst Ξ'' Ξ`. -/
def CubeSubst.comp {Ξ'' Ξ' Ξ : CubeCtx} (τ : CubeSubst Ξ'' Ξ') (σ : CubeSubst Ξ' Ξ) :
    CubeSubst Ξ'' Ξ where
  apply i := (σ.apply i).subst τ
  typing h := (σ.typing h).subst τ

/-- Weakening cube substitution `CubeSubst (J :: Ξ) Ξ` shifting all variable indices by `1`. -/
def CubeSubst.weaken (J : Cube) (Ξ : CubeCtx) : CubeSubst (J :: Ξ) Ξ where
  apply i := .var (i + 1)
  typing h := CubeTyping.var (by simpa using h)

/-- Extend a substitution `σ : CubeSubst Ξ' Ξ` by binding index `0` of sort `I` to `t`. -/
def CubeSubst.cons {Ξ' Ξ : CubeCtx} {I : Cube} {t : CubeTerm}
    (ht : CubeTyping Ξ' t I) (σ : CubeSubst Ξ' Ξ) : CubeSubst Ξ' (I :: Ξ) where
  apply
    | 0 => t
    | i + 1 => σ.apply i
  typing {i J} h := by
    cases i with
    | zero =>
        simp at h
        subst h
        exact ht
    | succ i =>
        exact σ.typing (by simpa using h)

/-- Single-variable substitution `CubeSubst Ξ (I :: Ξ)` instantiating variable `0` with `t`. -/
def CubeSubst.single {Ξ : CubeCtx} {I : Cube} {t : CubeTerm}
    (ht : CubeTyping Ξ t I) : CubeSubst Ξ (I :: Ξ) :=
  CubeSubst.cons ht (CubeSubst.id Ξ)

/-- Identity substitution acts as the identity on cube terms. -/
theorem CubeTerm.subst_id {Ξ : CubeCtx} (t : CubeTerm) :
    t.subst (CubeSubst.id Ξ) = t := by
  induction t with
  | var _ | star | zero | one => rfl
  | pair _ _ ih₁ ih₂ => simp [CubeTerm.subst, ih₁, ih₂]
  | fst _ ih => simp [CubeTerm.subst, ih]
  | snd _ ih => simp [CubeTerm.subst, ih]

/-- Composition of cube substitutions acts functorially on cube terms. -/
theorem CubeTerm.subst_comp {Ξ'' Ξ' Ξ : CubeCtx}
    (τ : CubeSubst Ξ'' Ξ') (σ : CubeSubst Ξ' Ξ) (t : CubeTerm) :
    t.subst (τ.comp σ) = (t.subst σ).subst τ := by
  induction t with
  | var _ | star | zero | one => rfl
  | pair _ _ ih₁ ih₂ => simp [CubeTerm.subst, ih₁, ih₂]
  | fst _ ih => simp [CubeTerm.subst, ih]
  | snd _ ih => simp [CubeTerm.subst, ih]

/-- Inferred cube sorts are unchanged under well-typed substitution. -/
theorem inferCubeType_subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {t : CubeTerm} {I : Cube} (h : inferCubeType Ξ t = some I) :
    inferCubeType Ξ' (t.subst σ) = some I :=
  inferCubeType_complete ((inferCubeType_sound h).subst σ)

end RzkCore
