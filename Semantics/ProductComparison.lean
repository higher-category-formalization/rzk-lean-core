import Semantics.ValueAlgebra
import RzkCore.ProductComparison

/-!
# Model hypotheses for product comparisons

The value algebra allows products with unobservable data. The extra
hypotheses below separate functions by application and reconstruct
dependent pairs from their projections. They speak only
about the operations, the current bounds and two binder equations.
They say nothing about identity types or propositional function extensionality.
-/

namespace Semantics.Initial

open RzkCore

variable {D : Operations} {L : UniverseLimits}

/-- Additional model data for judgmental product comparison. The extensionality
laws apply only to members of a common product over an admissible family.
The cube equations are the counterparts of ordinary newest and weakening. -/
structure ProductComparison (E : Evaluation D L) : Prop where
  /-- Reconstruction only for members of a formed dependent sum.
  The two projection beta laws alone do not imply this equation. -/
  sigma {i k A B p} : i < L.height → k < L.height → D.Code i A → D.Family A B k →
    D.mem p (D.sigma A B) → D.pair (D.fst p) (D.snd p) = p
  pi {i k A B f g} : i < L.height → k < L.height → D.Code i A → D.Family A B k →
    D.mem f (D.pi A B) → D.mem g (D.pi A B) →
    (∀ x, D.mem x A → D.app f x = D.app g x) → f = g
  shape {i P B f g} : i < L.height → D.On P B i →
    D.mem f (D.prod P B) → D.mem g (D.prod P B) →
    (∀ r, P r → D.atPoint f r = D.atPoint g r) → f = g
  point {Γ ρ r J} : E.sat Γ ρ → D.inside J r → E.point (E.add ρ r) (.var 0) = r
  weaken {Γ ρ r J} (f : Expr) : E.sat Γ ρ → D.inside J r →
    E.val (E.add ρ r) (f.substCube (CubeSubst.weaken J Γ.cubes)) = E.val ρ f

namespace ProductComparison

variable {E : Evaluation D L} {Γ : Context} {ρ : E.Env} {f g : Expr}

/-- Testing the ordinary generic argument specializes to every assignment
of an actual member of the domain. -/
theorem applyTerm {A : Expr}
    (h : ∀ {δ}, E.sat (Γ.withTerm A) δ →
      E.val δ f.atTermVar = E.val δ g.atTermVar) (s : E.sat Γ ρ)
    (x : D.V) (hx : D.mem x (E.val ρ A)) :
    D.app (E.val ρ f) x = D.app (E.val ρ g) x := by
  have eq := h (E.extend s hx)
  simp only [Expr.atTermVar, E.appVal, E.weaken, E.newest] at eq
  exact eq

/-- Testing in the guarded extension specializes precisely on the guard.
There is no obligation to realize a point outside it. -/
theorem applyCube (C : ProductComparison E) {J : Cube} {φ : Tope}
    (h : ∀ {δ}, E.sat (Γ.withCubeGuard J φ) δ →
      E.val δ (f.atCubeVar J Γ.cubes) = E.val δ (g.atCubeVar J Γ.cubes))
    (s : E.sat Γ ρ) (r : D.Point) (hr : D.inside J r ∧ E.holds (E.add ρ r) φ) :
    D.atPoint (E.val ρ f) r = D.atPoint (E.val ρ g) r := by
  have eq := h (E.guard s hr)
  simp only [Expr.atCubeVar, E.atVal, C.weaken _ s hr.1, C.point s hr.1] at eq
  exact eq

end ProductComparison
end Semantics.Initial
