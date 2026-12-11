import Semantics.ShapeContexts

/-!
# The horizontal directed interval

In degree (p,q) a point is a monotone map [p] → [1]. Restriction is
precomposition in the horizontal direction. The vertical direction acts
as the identity. Two such maps are comparable because each is a binary
threshold on the same finite chain.
-/

namespace Semantics

private theorem simplex_ext {p q : Nat} {a b : SimplexHom p q} (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  cases h
  rfl

private def endpoint (p : Nat) (e : Fin 2) : SimplexHom p 1 where
  toFun _ := e
  monotone _ := Nat.le_refl _

private def horizontalDiagram : BisimplicialSet where
  obj p _ := SimplexHom p 1
  map f _ a := a.comp f

private def pointwiseLE {p : Nat} (a b : SimplexHom p 1) : Prop :=
  ∀ i, a.toFun i ≤ b.toFun i

private theorem threshold_total {p : Nat} (a b : SimplexHom p 1) :
    pointwiseLE a b ∨ pointwiseLE b a := by
  classical
  by_cases h : ∀ i, a.toFun i ≤ b.toFun i
  · exact Or.inl h
  obtain ⟨i, hi⟩ := Classical.not_forall.mp h
  right
  have aOne : (a.toFun i).val = 1 := by omega
  have bZero : (b.toFun i).val = 0 := by omega
  intro j
  rcases Nat.le_total j.val i.val with hji | hij
  · have hj := b.monotone (i := j) (j := i) hji
    omega
  · have hj := a.monotone (i := i) (j := j) hij
    omega

/-- The standard horizontal Δ[1], discrete in the vertical direction. -/
def horizontalInterval : DirectedInterval where
  diagram := horizontalDiagram
  laws := ⟨fun _ => simplex_ext rfl, fun _ _ _ _ _ => simplex_ext rfl⟩
  zero p _ := endpoint p 0
  one p _ := endpoint p 1
  le := pointwiseLE
  refl a i := Nat.le_refl (a.toFun i)
  trans h₁ h₂ i := Nat.le_trans (h₁ i) (h₂ i)
  antisymm h₁ h₂ := simplex_ext (funext (fun i => Fin.le_antisymm (h₁ i) (h₂ i)))
  total := threshold_total
  zero_le a i := Nat.zero_le (a.toFun i)
  le_one a i := Nat.le_of_lt_succ (a.toFun i).isLt
  zero_ne_one p _ h := by
    have he := congrArg (fun a : SimplexHom p 1 => a.toFun ⟨0, Nat.zero_lt_succ p⟩) h
    change (0 : Fin 2) = 1 at he
    contradiction
  map_zero _ _ := simplex_ext rfl
  map_one _ _ := simplex_ext rfl
  map_le f _ _ _ h i := h (f.toFun i)

end Semantics
