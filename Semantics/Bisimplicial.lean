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

def SimplexHom.id (n : SimplexObj) : SimplexHom n n where
  toFun i := i
  monotone h := h

def SimplexHom.comp {l m n : SimplexObj} (f : SimplexHom m n) (g : SimplexHom l m) :
    SimplexHom l n where
  toFun i := f.toFun (g.toFun i)
  monotone h := f.monotone (g.monotone h)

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

def BisimplicialHom.id (X : BisimplicialSet.{u}) : BisimplicialHom X X where
  app _ _ x := x
  naturality _ _ _ := rfl

def BisimplicialHom.comp {X Y Z : BisimplicialSet.{u}}
    (g : BisimplicialHom Y Z) (f : BisimplicialHom X Y) : BisimplicialHom X Z where
  app p q x := g.app p q (f.app p q x)
  naturality h k x := by rw [f.naturality, g.naturality]

theorem BisimplicialHom.ext {X Y : BisimplicialSet.{u}} {f g : BisimplicialHom X Y}
    (h : ∀ p q x, f.app p q x = g.app p q x) : f = g := by
  have apps : f.app = g.app := by
    funext p q x
    exact h p q x
  cases f
  cases g
  cases apps
  rfl

/-- Functor laws for the restriction maps in the two simplicial directions. -/
structure BisimplicialSet.IsDiagram (X : BisimplicialSet.{u}) : Prop where
  map_id : ∀ {p q} (x : X.obj p q), X.map (SimplexHom.id p) (SimplexHom.id q) x = x
  map_comp : ∀ {p p' p'' q q' q''} (f : SimplexHom p' p) (g : SimplexHom q' q)
    (f' : SimplexHom p'' p') (g' : SimplexHom q'' q') (x : X.obj p q),
    X.map (f.comp f') (g.comp g') x = X.map f' g' (X.map f g x)

end Semantics
