import RzkCore.Syntax

/-!
# Cube substitution in core expressions

The cube component of a substitution acts on the outer cube context of a raw
expression. Shape function types and abstractions extend the cube context for
their extent and body. This action supplies syntax for the substitution rules
of the layered judgments. See Riehl–Shulman, *A type theory for synthetic
∞-categories*, §3, and the existing Rzk shape and restriction syntax.
-/

namespace RzkCore

/-- Lift a cube substitution under a binder of sort `J`. Index zero remains
bound, and every replacement for an old variable is weakened into the extended
source context. -/
def CubeSubst.lift {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) (J : Cube) :
    CubeSubst (J :: Ξ') (J :: Ξ) :=
  CubeSubst.cons (t := .var 0) (.var rfl) ((CubeSubst.weaken J Ξ').comp σ)

private theorem cubeSubst_eq {Ξ' Ξ : CubeCtx} {σ τ : CubeSubst Ξ' Ξ}
    (h : ∀ n, σ.apply n = τ.apply n) : σ = τ := by
  cases σ
  cases τ
  congr
  exact funext h

/-- Lifting the identity substitution yields the identity on the extended context. -/
theorem CubeSubst.lift_id (J : Cube) (Ξ : CubeCtx) :
    (CubeSubst.id Ξ).lift J = CubeSubst.id (J :: Ξ) := by
  apply cubeSubst_eq
  intro n
  cases n <;> rfl

/-- Lifting respects composition of cube substitutions. -/
theorem CubeSubst.lift_comp {Ξ'' Ξ' Ξ : CubeCtx}
    (τ : CubeSubst Ξ'' Ξ') (σ : CubeSubst Ξ' Ξ) (J : Cube) :
    (τ.comp σ).lift J = (τ.lift J).comp (σ.lift J) := by
  apply cubeSubst_eq
  intro n
  cases n with
  | zero => rfl
  | succ n =>
      change ((σ.apply n).subst τ).subst (CubeSubst.weaken J Ξ'') =
        ((σ.apply n).subst (CubeSubst.weaken J Ξ')).subst (τ.lift J)
      rw [← CubeTerm.subst_comp, ← CubeTerm.subst_comp]
      rfl

/-- Weakening an outer substitution is the same as lifting it and weakening its domain. -/
theorem CubeSubst.lift_weaken {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) (J : Cube) :
    (σ.lift J).comp (CubeSubst.weaken J Ξ) = (CubeSubst.weaken J Ξ').comp σ := by
  apply cubeSubst_eq
  intro n
  rfl

/-- Instantiating the new cube variable cancels weakening of the old variables. -/
theorem CubeSubst.single_weaken {Ξ : CubeCtx} {J : Cube} {arg : CubeTerm}
    (sorted : CubeTyping Ξ arg J) :
    (CubeSubst.single sorted).comp (CubeSubst.weaken J Ξ) = CubeSubst.id Ξ := by
  apply cubeSubst_eq
  intro n
  rfl

/-- Weakening an outer context, lifting it under the binder and
applying at the fresh variable recovers the original extended context. -/
theorem CubeSubst.fresh_lift_weaken (J : Cube) (Ξ : CubeCtx) :
    (CubeSubst.single (show CubeTyping (J :: Ξ) (.var 0) J from .var rfl)).comp
      ((CubeSubst.weaken J Ξ).lift J) = CubeSubst.id (J :: Ξ) := by
  apply cubeSubst_eq
  intro i
  cases i <;> rfl

/-- Substitution commutes with instantiation under a shape binder. -/
theorem CubeSubst.comp_single {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {J : Cube} {arg : CubeTerm} (sorted : CubeTyping Ξ arg J) :
    σ.comp (CubeSubst.single sorted) =
      (CubeSubst.single (sorted.subst σ)).comp (σ.lift J) := by
  apply cubeSubst_eq
  intro n
  cases n with
  | zero => rfl
  | succ n =>
      change σ.apply n =
        ((σ.apply n).subst (CubeSubst.weaken J Ξ')).subst (CubeSubst.single (sorted.subst σ))
      rw [← CubeTerm.subst_comp, CubeSubst.single_weaken, CubeTerm.subst_id]

/-- Apply a cube substitution to an expression without changing its ordinary
term variables. Shape binders lift the substitution in both the extent and body. -/
def Expr.substCube {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) : Expr → Expr
  | .var i => .var i
  | .univ l => .univ l
  | .unitType => .unitType
  | .unit => .unit
  | .recBot => .recBot
  | .recOr φ a ψ b => .recOr (φ.subst σ) (a.substCube σ) (ψ.subst σ) (b.substCube σ)
  | .pi A B => .pi (A.substCube σ) (B.substCube σ)
  | .lam A t => .lam (A.substCube σ) (t.substCube σ)
  | .app f t => .app (f.substCube σ) (t.substCube σ)
  | .sigma A B => .sigma (A.substCube σ) (B.substCube σ)
  | .pair a b => .pair (a.substCube σ) (b.substCube σ)
  | .fst t => .fst (t.substCube σ)
  | .snd t => .snd (t.substCube σ)
  | .id A t s => .id (A.substCube σ) (t.substCube σ) (s.substCube σ)
  | .idElim A a B d y p =>
      .idElim (A.substCube σ) (a.substCube σ) (B.substCube σ) (d.substCube σ) (y.substCube σ) (p.substCube σ)
  | .refl t => .refl (t.substCube σ)
  | .shapePi J φ A => .shapePi J (φ.subst (σ.lift J)) (A.substCube (σ.lift J))
  | .shapeLam J φ t => .shapeLam J (φ.subst (σ.lift J)) (t.substCube (σ.lift J))
  | .shapeApp f s => .shapeApp (f.substCube σ) (s.subst σ)
  | .restrict A φ a => .restrict (A.substCube σ) (φ.subst σ) (a.substCube σ)
  | .coerce c A t => .coerce (c.substCube σ) (A.substCube σ) (t.substCube σ)
  | .modal m A => .modal m (A.substCube σ)
  | .modIntro m t => .modIntro m (t.substCube σ)

/-- The identity cube substitution fixes every raw expression. -/
theorem Expr.substCube_id {Ξ : CubeCtx} (e : Expr) :
    e.substCube (CubeSubst.id Ξ) = e := by
  induction e generalizing Ξ <;>
    simp_all [Expr.substCube, CubeSubst.lift_id, CubeTerm.subst_id, Tope.subst_id]

/-- Iterated cube substitution agrees with substitution by the composite. -/
theorem Expr.substCube_comp {Ξ'' Ξ' Ξ : CubeCtx}
    (τ : CubeSubst Ξ'' Ξ') (σ : CubeSubst Ξ' Ξ) (e : Expr) :
    e.substCube (τ.comp σ) = (e.substCube σ).substCube τ := by
  induction e generalizing Ξ'' Ξ' Ξ <;>
    simp_all [Expr.substCube, CubeSubst.lift_comp, CubeTerm.subst_comp, Tope.subst_comp]

-- Substitute the interval endpoint for an outer cube variable, leaving the
-- new shape variable and both ordinary term indices in place.
example :
    (Expr.shapeLam .interval (.eq (.var 1) (.var 0))
      (.restrict (.var 0) (.le (.var 0) (.var 1)) (.shapeApp (.var 1) (.var 1)))).substCube
      (CubeSubst.single (Ξ := []) CubeTyping.zero) =
    .shapeLam .interval (.eq .zero (.var 0))
      (.restrict (.var 0) (.le (.var 0) .zero) (.shapeApp (.var 1) .zero)) := rfl

end RzkCore
