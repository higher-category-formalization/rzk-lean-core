import RzkCore.TermSubstitution

/-!
# Applications at the newest variable

The two product comparisons bind different kinds of variable. Only
the function is weakened. Ordinary substitution under a shape binder
also changes the cube context of every replacement.
-/

namespace RzkCore.Expr

def atTermVar (f : Expr) : Expr :=
  .app (f.renameTerm Nat.succ) (.var 0)

def atCubeVar (f : Expr) (J : Cube) (Ξ : CubeCtx) : Expr :=
  .shapeApp (f.substCube (CubeSubst.weaken J Ξ)) (.var 0)

theorem atTermVar_substTerm (f : Expr) (Ξ : CubeCtx) (τ : TermSubst) :
    f.atTermVar.substTerm Ξ τ.lift = (f.substTerm Ξ τ).atTermVar := by
  simp only [atTermVar, substTerm, substTerm_renameTerm, renameTerm_substTerm]
  rfl

theorem atTermVar_substCube (f : Expr) {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) :
    f.atTermVar.substCube σ = (f.substCube σ).atTermVar := by
  simp only [atTermVar, substCube, renameTerm_substCube]

theorem atCubeVar_substTerm (f : Expr) (J : Cube) (Ξ : CubeCtx) (τ : TermSubst) :
    (f.atCubeVar J Ξ).substTerm (J :: Ξ) (τ.reindexCube (.weaken J Ξ)) =
      (f.substTerm Ξ τ).atCubeVar J Ξ := by
  simp only [atCubeVar, substTerm, substTerm_substCube]

theorem atCubeVar_substCube (f : Expr) (J : Cube) {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) :
    (f.atCubeVar J Ξ).substCube (σ.lift J) = (f.substCube σ).atCubeVar J Ξ' := by
  simp only [atCubeVar, substCube, ← substCube_comp, CubeSubst.lift_weaken]
  rfl

end RzkCore.Expr
