import RzkCore.ShapeSubstitution

/-!
# Scope in the cube, tope, and ordinary term layers

Cube sorts contain no variables. Cube terms and tope formulas can refer to cube
variables, but have no constructors for ordinary term variables or references
to tope assumptions. Ordinary expressions can contain cube terms and tope
formulas. A tope assumption licenses entailment via `TopeEntails`; scope
checking only checks the formula itself.

The ordinary component of scope is the de Bruijn depth. Universe level variables
have a separate scope. All checks here operate on raw syntax before type checking.
-/

namespace RzkCore

/-- Equalities compare cube terms of the same sort; inequalities compare interval terms. -/
def Tope.checkScope (Ξ : CubeCtx) : Tope → Bool
  | .top | .bot => true
  | .eq s t =>
      match inferCubeType Ξ s, inferCubeType Ξ t with
      | some I, some J => decide (I = J)
      | _, _ => false
  | .le s t => checkCubeTyping Ξ s .interval && checkCubeTyping Ξ t .interval
  | .conj φ ψ | .disj φ ψ => φ.checkScope Ξ && ψ.checkScope Ξ

private theorem inferCubeType_subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {t : CubeTerm} {I : Cube} (h : inferCubeType Ξ t = some I) :
    inferCubeType Ξ' (t.subst σ) = some I :=
  inferCubeType_complete ((inferCubeType_sound h).subst σ)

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

/-- Check a raw expression at a cube context and ordinary variable depth. Ordinary binders
extend only the depth. Shape binders extend the cube context for their extent and body. -/
def Expr.checkScope (Ξ : CubeCtx) (depth : Nat) : Expr → Bool
  | .var i => decide (i < depth)
  | .univ _ => true
  | .pi A B | .sigma A B | .lam A B => A.checkScope Ξ depth && B.checkScope Ξ (depth + 1)
  | .app f t | .pair f t => f.checkScope Ξ depth && t.checkScope Ξ depth
  | .fst t | .snd t | .refl t | .modal _ t | .modIntro _ t => t.checkScope Ξ depth
  | .id A t u | .coerce A t u =>
      A.checkScope Ξ depth && t.checkScope Ξ depth && u.checkScope Ξ depth
  | .shapePi J φ A | .shapeLam J φ A => φ.checkScope (J :: Ξ) && A.checkScope (J :: Ξ) depth
  | .shapeApp f s => f.checkScope Ξ depth && (inferCubeType Ξ s).isSome
  | .restrict A φ a => A.checkScope Ξ depth && φ.checkScope Ξ && a.checkScope Ξ depth

/-- The lifted cube action under each shape binder preserves structural expression scope. -/
theorem Expr.checkScope_substCube {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) {depth : Nat} {e : Expr}
    (h : e.checkScope Ξ depth = true) : (e.substCube σ).checkScope Ξ' depth = true := by
  induction e generalizing Ξ' Ξ depth with
  | var i => exact h
  | univ l => rfl
  | pi A B ihA ihB | sigma A B ihA ihB | lam A B ihA ihB
  | app A B ihA ihB | pair A B ihA ihB =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substCube, checkScope, Bool.and_eq_true]
      exact ⟨ihA σ h.1, ihB σ h.2⟩
  | fst t ih | snd t ih | refl t ih | modal _ t ih | modIntro _ t ih => exact ih σ h
  | id A t u ihA iht ihu | coerce A t u ihA iht ihu =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substCube, checkScope, Bool.and_eq_true]
      exact ⟨⟨ihA σ h.1.1, iht σ h.1.2⟩, ihu σ h.2⟩
  | shapePi J φ A ih | shapeLam J φ A ih =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substCube, checkScope, Bool.and_eq_true]
      exact ⟨φ.checkScope_subst (σ.lift J) h.1, ih (σ.lift J) h.2⟩
  | shapeApp f s ih =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substCube, checkScope, Bool.and_eq_true]
      refine ⟨ih σ h.1, ?_⟩
      cases hs : inferCubeType Ξ s with
      | none => simp [hs] at h
      | some I => simp [inferCubeType_subst σ hs]
  | restrict A φ a ihA iha =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substCube, checkScope, Bool.and_eq_true]
      exact ⟨⟨ihA σ h.1.1, φ.checkScope_subst σ h.1.2⟩, iha σ h.2⟩

/-- A telescope is stored newest first. Each type can use only the older entries in its tail. -/
def TyCtx.checkScope (Ξ : CubeCtx) : TyCtx → Bool
  | [] => true
  | (_, A) :: Γ => checkScope Ξ Γ && A.checkScope Ξ Γ.length

/-- Check the tope assumptions over `Ξ` and the ordinary telescope over `Ξ | Φ`. -/
def Context.checkScope (ctx : Context) : Bool :=
  ctx.topes.all (Tope.checkScope ctx.cubes) && TyCtx.checkScope ctx.cubes ctx.types

/-- Reindex all tope assumptions and telescope types along the same cube substitution. -/
def Context.substCube {Ξ' : CubeCtx} (ctx : Context) (σ : CubeSubst Ξ' ctx.cubes) : Context where
  cubes := Ξ'
  topes := TopeCtx.subst σ ctx.topes
  types := ctx.types.map fun (m, A) => (m, A.substCube σ)

private theorem checkTelescope_substCube {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) {Γ : TyCtx}
    (h : TyCtx.checkScope Ξ Γ = true) :
    TyCtx.checkScope Ξ' (Γ.map fun (m, A) => (m, A.substCube σ)) = true := by
  induction Γ with
  | nil => rfl
  | cons entry Γ ih =>
      rcases entry with ⟨m, A⟩
      simp only [TyCtx.checkScope, Bool.and_eq_true] at h
      simp only [List.map_cons, TyCtx.checkScope, List.length_map, Bool.and_eq_true]
      exact ⟨ih h.1, A.checkScope_substCube σ h.2⟩

/-- Reindexing a well-scoped stratified context preserves scope. -/
theorem Context.checkScope_substCube {Ξ' : CubeCtx} {ctx : Context}
    (σ : CubeSubst Ξ' ctx.cubes) (h : ctx.checkScope = true) :
    (ctx.substCube σ).checkScope = true := by
  simp only [checkScope, Bool.and_eq_true, List.all_eq_true] at h
  simp only [substCube, checkScope, Bool.and_eq_true, TopeCtx.subst, List.all_eq_true]
  refine ⟨?_, checkTelescope_substCube σ h.2⟩
  intro φ hφ
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
  exact ψ.checkScope_subst σ (h.1 ψ hψ)

private def nestedShapeTerm : Expr :=
  .shapeLam .interval (.eq (.var 1) (.var 0))
    (.lam (.univ .zero)
      (.shapeLam .interval (.le (.var 2) (.var 0)) (.shapeApp (.var 1) (.var 2))))

example : nestedShapeTerm.checkScope [.interval] 1 = true := rfl

example :
    (nestedShapeTerm.substCube (CubeSubst.single (Ξ := []) CubeTyping.zero)).checkScope [] 1 =
      true :=
  Expr.checkScope_substCube _ rfl

-- A representable boundary can still refer to an undeclared cube variable.
example :
    (Expr.shapePi .interval (.eq (.var 1) (.var 0)) (.univ .zero)).checkScope [] 0 = false := rfl

-- The newest telescope entry can use the older one, but cannot refer to itself.
example : TyCtx.checkScope [] [(.id, .var 0), (.id, .univ .zero)] = true := rfl
example : TyCtx.checkScope [] [(.id, .var 1), (.id, .univ .zero)] = false := rfl

end RzkCore
