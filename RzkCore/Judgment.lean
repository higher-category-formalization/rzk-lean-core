import RzkCore.Syntax

/-!
# Declarative Judgments & Certifying Checker Contract

Defines the judgment forms for Stratified Rzk Core, including proof-relevant
coercive subtyping (`subType`) aligned with Path 2 (CCTT / comprehension categories).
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

/-- Minimal kernel derivation skeleton for Stratified Rzk Core. -/
inductive Derivable : Judgment → Prop where
  | univForm {ctx : Context} {l : Level} :
      Derivable (.isType ctx (.univ l) (.succ l))
  | subRefl {ctx : Context} {A : Expr} {l : Level} :
      Derivable (.isType ctx A l) →
      Derivable (.subType ctx A A (.lam A (.var 0)))
  | restrictForget {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivable (.isType ctx (.restrict A φ a) l) →
      Derivable (.subType ctx (.restrict A φ a) A (.lam (.restrict A φ a) (.var 0)))

/-- Contract for a certifying checker targeting `Derivable`. -/
structure CertifyingChecker (Cert : Type) where
  verify : Judgment → Cert → Bool
  sound : ∀ {j : Judgment} {c : Cert}, verify j c = true → Derivable j

end RzkCore
