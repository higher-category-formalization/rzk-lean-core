import Semantics.CCTT

/-!
# Concrete Bisimplicial Set Model Skeleton (`ssSet`)

Target concrete model for Rzk / RSTT: bisimplicial sets
`Fun (Δᵒᵖ × Δᵒᵖ, Type u)` with Reedy fibrations, Segal spaces, and complete
Segal (Rezk) spaces.
-/

namespace Semantics

universe u

/-- Finite non-empty ordinals `[n] = {0, ..., n}` representing objects of `Δ`. -/
abbrev SimplexObj := Nat

/-- Monotone maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexHom (m n : SimplexObj) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ {i j : Fin (m + 1)}, i ≤ j → toFun i ≤ toFun j

/-- Raw bisimplicial set `X : Δᵒᵖ × Δᵒᵖ → Type u` (simplicial space). -/
structure BisimplicialSet where
  /-- `(p, q)`-bisimplices: `p` is the directed (categorical) direction, `q` the homotopy direction. -/
  obj : SimplexObj → SimplexObj → Type u
  map : ∀ {p₁ p₂ q₁ q₂}, SimplexHom p₂ p₁ → SimplexHom q₂ q₁ → obj p₁ q₁ → obj p₂ q₂

/-- Morphism of bisimplicial sets (natural transformation). -/
structure BisimplicialHom (X Y : BisimplicialSet.{u}) where
  app : ∀ p q, X.obj p q → Y.obj p q
  naturality : ∀ {p₁ p₂ q₁ q₂} (f : SimplexHom p₂ p₁) (g : SimplexHom q₂ q₁) (x : X.obj p₁ q₁),
    app p₂ q₂ (X.map f g x) = Y.map f g (app p₁ q₁ x)

end Semantics
