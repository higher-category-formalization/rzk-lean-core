import RzkCore.TermSubstitution
import RzkCore.UniverseBounds

/-!
# Declarative Judgments & Certifying Checker Contract

The initial trusted fragment checks contexts, universe formation, variables,
and cumulativity for a fixed level valuation and stack height. Membership in
a universe is a typing judgment. Cumulativity changes its classifier without
adding an equality rule. Further type formers, conversion, and typed
substitution in #5 must supply their own premises at these same bounds.
-/

namespace RzkCore

/-- Judgment forms of Stratified Rzk Core. -/
inductive Judgment where
  | isType (ctx : Context) (A : Expr) (l : Level)
  | hasType (ctx : Context) (t A : Expr)
  | convType (ctx : Context) (A B : Expr)
  | convTerm (ctx : Context) (t u A : Expr)
  /-- Proof-relevant coercive subtyping `ctx ⊢ A ≤_c B` (CCTT interface). -/
  | subType (ctx : Context) (A B c : Expr)
  deriving Repr, DecidableEq

/-- The scoped level variables, a fixed valuation, and finite stack height of a derivation. -/
structure UniverseLimits where
  arity : Nat
  valuation : Nat → Nat
  height : Nat

/-- A level expression denotes an available classifier. -/
def UniverseLimits.Allows (limits : UniverseLimits) (l : Level) : Prop :=
  l.WellScoped limits.arity ∧ l.eval limits.valuation < limits.height

/-- The principal level of a type in the initial universe fragment. A variable is a type
at level `l` when its declaration has the universe annotation `U_l`. -/
inductive PrincipalLevel (Γ : TyCtx) : Expr → Level → Prop where
  | univ (l : Level) : PrincipalLevel Γ (.univ l) (.succ l)
  | var {i : Nat} {l : Level} :
      Γ[i]? = some (.id, .univ l) → PrincipalLevel Γ (.var i) l

/-- A type can use its principal classifier or a higher classifier within the stack. -/
def UniverseType (limits : UniverseLimits) (Γ : TyCtx) (A : Expr) (l : Level) : Prop :=
  ∃ k, PrincipalLevel Γ A k ∧ limits.Allows k ∧ limits.Allows l ∧
    k.eval limits.valuation ≤ l.eval limits.valuation

/-- A principal classifier supplies a type at its own level. -/
theorem PrincipalLevel.universeType {limits : UniverseLimits} {Γ : TyCtx} {A : Expr} {l : Level}
    (h : PrincipalLevel Γ A l) (hl : limits.Allows l) : UniverseType limits Γ A l :=
  ⟨l, h, hl, hl, Nat.le_refl _⟩

/-- Cumulativity retains the principal classifier and checks the new classifier's bound. -/
theorem UniverseType.lift {limits : UniverseLimits} {Γ : TyCtx} {A : Expr} {l j : Level}
    (h : UniverseType limits Γ A l) (hj : limits.Allows j)
    (hle : l.eval limits.valuation ≤ j.eval limits.valuation) : UniverseType limits Γ A j := by
  obtain ⟨k, hk, hbound, _, hkl⟩ := h
  exact ⟨k, hk, hbound, hj, Nat.le_trans hkl hle⟩

/-- Each telescope annotation must be a type over its older entries. The initial fragment
admits ordinary binders. Modal binders require their own lock and typing rules. -/
inductive CheckedTelescope (limits : UniverseLimits) : TyCtx → Prop where
  | nil : CheckedTelescope limits []
  | cons {Γ : TyCtx} {A : Expr} {l : Level} :
      CheckedTelescope limits Γ → UniverseType limits Γ A l → CheckedTelescope limits ((.id, A) :: Γ)

/-- Cube sorts are intrinsically scoped. Check the tope formulas and type the telescope. -/
def CheckedContext (limits : UniverseLimits) (ctx : Context) : Prop :=
  ctx.topes.all (Tope.checkScope ctx.cubes) = true ∧ CheckedTelescope limits ctx.types

/-- Bounded judgments in the initial universe fragment, with the existing subtyping forms. -/
inductive Derivable (limits : UniverseLimits) : Judgment → Prop where
  | typeForm {ctx : Context} {A : Expr} {l : Level} :
      CheckedContext limits ctx → UniverseType limits ctx.types A l →
      Derivable limits (.isType ctx A l)
  | universeMember {ctx : Context} {A : Expr} {l : Level} :
      CheckedContext limits ctx → UniverseType limits ctx.types A l →
      Derivable limits (.hasType ctx A (.univ l))
  /-- Move the annotation from the variable's older prefix into the full telescope. -/
  | var {ctx : Context} {i : Nat} {A : Expr} :
      CheckedContext limits ctx → ctx.types[i]? = some (.id, A) →
      Derivable limits (.hasType ctx (.var i) (A.renameTerm (fun j => j + (i + 1))))
  | subRefl {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.subType ctx A A (.lam A (.var 0)))
  | restrictForget {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.subType ctx (.restrict A φ a) A (.lam (.restrict A φ a) (.var 0)))

/-- Form `U_l` at the successor classifier in a checked context. -/
theorem Derivable.univForm {limits : UniverseLimits} {ctx : Context} {l : Level}
    (hctx : CheckedContext limits ctx) (h : limits.Allows (.succ l)) :
    Derivable limits (.isType ctx (.univ l) (.succ l)) :=
  .typeForm hctx ((PrincipalLevel.univ l).universeType h)

/-- Universe formation is stable under raising the result classifier. -/
theorem Derivable.liftType {limits : UniverseLimits} {ctx : Context} {A : Expr} {l j : Level}
    (h : Derivable limits (.isType ctx A l)) (hj : limits.Allows j)
    (hle : l.eval limits.valuation ≤ j.eval limits.valuation) :
    Derivable limits (.isType ctx A j) := by
  cases h with
  | typeForm hctx htype => exact .typeForm hctx (htype.lift hj hle)

/-- Contract for a certifying checker targeting `Derivable`. -/
structure CertifyingChecker (limits : UniverseLimits) (Cert : Type) where
  verify : Judgment → Cert → Bool
  sound : ∀ {j : Judgment} {c : Cert}, verify j c = true → Derivable limits j

end RzkCore
