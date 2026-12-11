import RzkCore.Scope

/-!
# Ordinary substitution in stratified core syntax

An ordinary binder shifts the free ordinary variables of every replacement. A
shape binder shifts their free cube variables instead. Tope formulas have no
ordinary variables, so only the expression components change under ordinary
substitution. The laws below concern raw syntax and structural scope.
-/

namespace RzkCore

/-- A map on ordinary de Bruijn indices. -/
abbrev TermRenaming := Nat → Nat

/-- Lift under an ordinary binder, fixing the new index zero. -/
def TermRenaming.lift (ρ : TermRenaming) : TermRenaming
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Rename ordinary variables without changing the cube component. -/
def Expr.renameTerm (ρ : TermRenaming) : Expr → Expr
  | .var i => .var (ρ i)
  | .univ l => .univ l
  | .unitType => .unitType
  | .unit => .unit
  | .recBot => .recBot
  | .recOr φ a ψ b => .recOr φ (a.renameTerm ρ) ψ (b.renameTerm ρ)
  | .pi A B => .pi (A.renameTerm ρ) (B.renameTerm ρ.lift)
  | .lam A t => .lam (A.renameTerm ρ) (t.renameTerm ρ.lift)
  | .app f t => .app (f.renameTerm ρ) (t.renameTerm ρ)
  | .sigma A B => .sigma (A.renameTerm ρ) (B.renameTerm ρ.lift)
  | .pair a b => .pair (a.renameTerm ρ) (b.renameTerm ρ)
  | .fst t => .fst (t.renameTerm ρ)
  | .snd t => .snd (t.renameTerm ρ)
  | .id A t u => .id (A.renameTerm ρ) (t.renameTerm ρ) (u.renameTerm ρ)
  | .idElim A a B d y p =>
      .idElim (A.renameTerm ρ) (a.renameTerm ρ) (B.renameTerm ρ.lift.lift)
        (d.renameTerm ρ) (y.renameTerm ρ) (p.renameTerm ρ)
  | .refl t => .refl (t.renameTerm ρ)
  | .shapePi J φ A => .shapePi J φ (A.renameTerm ρ)
  | .shapeLam J φ t => .shapeLam J φ (t.renameTerm ρ)
  | .shapeApp f s => .shapeApp (f.renameTerm ρ) s
  | .restrict A φ a => .restrict (A.renameTerm ρ) φ (a.renameTerm ρ)
  | .coerce c A t => .coerce (c.renameTerm ρ) (A.renameTerm ρ) (t.renameTerm ρ)
  | .modal m A => .modal m (A.renameTerm ρ)
  | .modIntro m t => .modIntro m (t.renameTerm ρ)

/-- Simultaneous replacements for ordinary de Bruijn indices. -/
abbrev TermSubst := Nat → Expr

/-- Lift under an ordinary binder, weakening each old image in the ordinary context. -/
def TermSubst.lift (τ : TermSubst) : TermSubst
  | 0 => .var 0
  | i + 1 => (τ i).renameTerm Nat.succ

/-- Reindex all substitution images along a cube substitution. -/
def TermSubst.reindexCube {Ξ' Ξ : CubeCtx} (τ : TermSubst) (σ : CubeSubst Ξ' Ξ) : TermSubst :=
  fun i => (τ i).substCube σ

/-- Substitute ordinary variables simultaneously and lift the images at each binder. -/
def Expr.substTerm (Ξ : CubeCtx) (τ : TermSubst) : Expr → Expr
  | .var i => τ i
  | .univ l => .univ l
  | .unitType => .unitType
  | .unit => .unit
  | .recBot => .recBot
  | .recOr φ a ψ b => .recOr φ (a.substTerm Ξ τ) ψ (b.substTerm Ξ τ)
  | .pi A B => .pi (A.substTerm Ξ τ) (B.substTerm Ξ τ.lift)
  | .lam A t => .lam (A.substTerm Ξ τ) (t.substTerm Ξ τ.lift)
  | .app f t => .app (f.substTerm Ξ τ) (t.substTerm Ξ τ)
  | .sigma A B => .sigma (A.substTerm Ξ τ) (B.substTerm Ξ τ.lift)
  | .pair a b => .pair (a.substTerm Ξ τ) (b.substTerm Ξ τ)
  | .fst t => .fst (t.substTerm Ξ τ)
  | .snd t => .snd (t.substTerm Ξ τ)
  | .id A t u => .id (A.substTerm Ξ τ) (t.substTerm Ξ τ) (u.substTerm Ξ τ)
  | .idElim A a B d y p =>
      .idElim (A.substTerm Ξ τ) (a.substTerm Ξ τ) (B.substTerm Ξ τ.lift.lift)
        (d.substTerm Ξ τ) (y.substTerm Ξ τ) (p.substTerm Ξ τ)
  | .refl t => .refl (t.substTerm Ξ τ)
  | .shapePi J φ A => .shapePi J φ (A.substTerm (J :: Ξ) (τ.reindexCube (CubeSubst.weaken J Ξ)))
  | .shapeLam J φ t => .shapeLam J φ (t.substTerm (J :: Ξ) (τ.reindexCube (CubeSubst.weaken J Ξ)))
  | .shapeApp f s => .shapeApp (f.substTerm Ξ τ) s
  | .restrict A φ a => .restrict (A.substTerm Ξ τ) φ (a.substTerm Ξ τ)
  | .coerce c A t => .coerce (c.substTerm Ξ τ) (A.substTerm Ξ τ) (t.substTerm Ξ τ)
  | .modal m A => .modal m (A.substTerm Ξ τ)
  | .modIntro m t => .modIntro m (t.substTerm Ξ τ)

private theorem TermRenaming.lift_comp (ρ η : TermRenaming) :
    TermRenaming.lift (fun i => η (ρ i)) = fun i => η.lift (ρ.lift i) := by
  funext i
  cases i <;> rfl

/-- Ordinary renaming acts by composition of the index maps. -/
theorem Expr.renameTerm_comp (e : Expr) (ρ η : TermRenaming) :
    (e.renameTerm ρ).renameTerm η = e.renameTerm (fun i => η (ρ i)) := by
  induction e generalizing ρ η <;> simp [Expr.renameTerm, TermRenaming.lift_comp, *]

/-- Ordinary renaming commutes with cube substitution. -/
theorem Expr.renameTerm_substCube {Ξ' Ξ : CubeCtx} (e : Expr) (ρ : TermRenaming)
    (σ : CubeSubst Ξ' Ξ) :
    (e.renameTerm ρ).substCube σ = (e.substCube σ).renameTerm ρ := by
  induction e generalizing Ξ' Ξ ρ <;> simp [Expr.renameTerm, Expr.substCube, *]

private theorem TermSubst.lift_precomp (τ : TermSubst) (ρ : TermRenaming) :
    TermSubst.lift (fun i => τ (ρ i)) = fun i => τ.lift (ρ.lift i) := by
  funext i
  cases i <;> rfl

private theorem TermSubst.reindex_precomp {Ξ' Ξ : CubeCtx} (τ : TermSubst) (ρ : TermRenaming)
    (σ : CubeSubst Ξ' Ξ) :
    TermSubst.reindexCube (fun i => τ (ρ i)) σ = fun i => τ.reindexCube σ (ρ i) := rfl

/-- Renaming before substitution selects the corresponding images. -/
theorem Expr.substTerm_renameTerm (e : Expr) (Ξ : CubeCtx) (τ : TermSubst) (ρ : TermRenaming) :
    (e.renameTerm ρ).substTerm Ξ τ = e.substTerm Ξ (fun i => τ (ρ i)) := by
  induction e generalizing Ξ τ ρ <;>
    simp [Expr.renameTerm, Expr.substTerm, TermSubst.lift_precomp, TermSubst.reindex_precomp, *]

private theorem TermSubst.lift_mapRename (τ : TermSubst) (ρ : TermRenaming) :
    TermSubst.lift (fun i => (τ i).renameTerm ρ) = fun i => (τ.lift i).renameTerm ρ.lift := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      change ((τ i).renameTerm ρ).renameTerm Nat.succ =
        ((τ i).renameTerm Nat.succ).renameTerm ρ.lift
      rw [Expr.renameTerm_comp, Expr.renameTerm_comp]
      rfl

private theorem TermSubst.reindex_mapRename {Ξ' Ξ : CubeCtx} (τ : TermSubst) (ρ : TermRenaming)
    (σ : CubeSubst Ξ' Ξ) :
    TermSubst.reindexCube (fun i => (τ i).renameTerm ρ) σ =
      fun i => (τ.reindexCube σ i).renameTerm ρ := by
  funext i
  exact Expr.renameTerm_substCube _ _ _

/-- Renaming after substitution renames each image. -/
theorem Expr.renameTerm_substTerm (e : Expr) (Ξ : CubeCtx) (τ : TermSubst) (ρ : TermRenaming) :
    (e.substTerm Ξ τ).renameTerm ρ = e.substTerm Ξ (fun i => (τ i).renameTerm ρ) := by
  induction e generalizing Ξ τ ρ <;>
    simp [Expr.renameTerm, Expr.substTerm, TermSubst.lift_mapRename, TermSubst.reindex_mapRename, *]

private theorem TermSubst.reindex_lift {Ξ' Ξ : CubeCtx} (τ : TermSubst) (σ : CubeSubst Ξ' Ξ) :
    (τ.reindexCube σ).lift = τ.lift.reindexCube σ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (Expr.renameTerm_substCube _ _ _).symm

private theorem TermSubst.reindex_weaken {Ξ' Ξ : CubeCtx} (τ : TermSubst) (σ : CubeSubst Ξ' Ξ)
    (J : Cube) :
    (τ.reindexCube σ).reindexCube (CubeSubst.weaken J Ξ') =
      (τ.reindexCube (CubeSubst.weaken J Ξ)).reindexCube (σ.lift J) := by
  funext i
  simp only [reindexCube, ← Expr.substCube_comp]
  rfl

/-- Cube substitution through an ordinary substitution reindexes each replacement. -/
theorem Expr.substTerm_substCube {Ξ' Ξ : CubeCtx} (e : Expr) (τ : TermSubst) (σ : CubeSubst Ξ' Ξ) :
    (e.substTerm Ξ τ).substCube σ = (e.substCube σ).substTerm Ξ' (τ.reindexCube σ) := by
  induction e generalizing Ξ' Ξ τ <;>
    simp [Expr.substTerm, Expr.substCube, TermSubst.reindex_lift, TermSubst.reindex_weaken, *]
  rfl

private theorem TermSubst.lift_id : TermSubst.lift Expr.var = Expr.var := by
  funext i
  cases i <;> rfl

private theorem TermSubst.reindex_id {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) :
    TermSubst.reindexCube Expr.var σ = Expr.var := rfl

/-- The ordinary identity substitution leaves the expression unchanged. -/
theorem Expr.substTerm_id (e : Expr) (Ξ : CubeCtx) : e.substTerm Ξ Expr.var = e := by
  induction e generalizing Ξ <;>
    simp [Expr.substTerm, TermSubst.lift_id, TermSubst.reindex_id, *]

private theorem TermSubst.lift_comp (Ξ : CubeCtx) (τ η : TermSubst) :
    TermSubst.lift (fun i => (τ i).substTerm Ξ η) =
      fun i => (τ.lift i).substTerm Ξ η.lift := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      change ((τ i).substTerm Ξ η).renameTerm Nat.succ =
        ((τ i).renameTerm Nat.succ).substTerm Ξ η.lift
      rw [Expr.renameTerm_substTerm, Expr.substTerm_renameTerm]
      rfl

private theorem TermSubst.reindex_comp {Ξ' Ξ : CubeCtx} (τ η : TermSubst) (σ : CubeSubst Ξ' Ξ) :
    TermSubst.reindexCube (fun i => (τ i).substTerm Ξ η) σ =
      fun i => (τ.reindexCube σ i).substTerm Ξ' (η.reindexCube σ) := by
  funext i
  exact Expr.substTerm_substCube _ _ _

/-- Ordinary substitutions compose by substituting the second map into each image of the first. -/
theorem Expr.substTerm_comp (e : Expr) (Ξ : CubeCtx) (τ η : TermSubst) :
    (e.substTerm Ξ τ).substTerm Ξ η = e.substTerm Ξ (fun i => (τ i).substTerm Ξ η) := by
  induction e generalizing Ξ τ η <;>
    simp [Expr.substTerm, TermSubst.lift_comp, TermSubst.reindex_comp, *]

private theorem TermRenaming.lift_scoped {ρ : TermRenaming} {source target : Nat}
    (h : ∀ ⦃i⦄, i < source → ρ i < target) :
    ∀ ⦃i⦄, i < source + 1 → ρ.lift i < target + 1 := by
  intro i hi
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i => exact Nat.succ_lt_succ (h (Nat.lt_of_succ_lt_succ hi))

/-- Renaming into a new ordinary variable range preserves scope. -/
theorem Expr.checkScope_renameTerm {Ξ : CubeCtx} {source target : Nat} {e : Expr}
    {ρ : TermRenaming} (hρ : ∀ ⦃i⦄, i < source → ρ i < target)
    (h : e.checkScope Ξ source = true) : (e.renameTerm ρ).checkScope Ξ target = true := by
  induction e generalizing Ξ source target ρ with
  | var i => exact decide_eq_true (hρ (of_decide_eq_true h))
  | univ | unitType | unit | recBot => rfl
  | recOr _ _ _ _ iha ihb =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [renameTerm, checkScope, Bool.and_eq_true]
      exact ⟨⟨⟨h.1.1.1, iha hρ h.1.1.2⟩, h.1.2⟩, ihb hρ h.2⟩
  | pi A B ihA ihB | sigma A B ihA ihB | lam A B ihA ihB =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [renameTerm, checkScope, Bool.and_eq_true]
      exact ⟨ihA hρ h.1, ihB (TermRenaming.lift_scoped hρ) h.2⟩
  | app f t ihf iht | pair f t ihf iht =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [renameTerm, checkScope, Bool.and_eq_true]
      exact ⟨ihf hρ h.1, iht hρ h.2⟩
  | fst t ih | snd t ih | refl t ih | modal _ t ih | modIntro _ t ih => exact ih hρ h
  | id A t u ihA iht ihu | coerce A t u ihA iht ihu =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [renameTerm, checkScope, Bool.and_eq_true]
      exact ⟨⟨ihA hρ h.1.1, iht hρ h.1.2⟩, ihu hρ h.2⟩
  | idElim _ _ _ _ _ _ ihA iha ihB ihd ihy ihp =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [renameTerm, checkScope, Bool.and_eq_true]
      obtain ⟨⟨⟨⟨⟨hA, ha⟩, hB⟩, hd⟩, hy⟩, hp⟩ := h
      exact ⟨⟨⟨⟨⟨ihA hρ hA, iha hρ ha⟩, ihB (TermRenaming.lift_scoped (TermRenaming.lift_scoped hρ)) hB⟩,
        ihd hρ hd⟩, ihy hρ hy⟩, ihp hρ hp⟩
  | shapePi J φ A ih | shapeLam J φ A ih =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [renameTerm, checkScope, Bool.and_eq_true]
      exact ⟨h.1, ih hρ h.2⟩
  | shapeApp f s ih =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [renameTerm, checkScope, Bool.and_eq_true]
      exact ⟨ih hρ h.1, h.2⟩
  | restrict A φ a ihA iha =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [renameTerm, checkScope, Bool.and_eq_true]
      exact ⟨⟨ihA hρ h.1.1, h.1.2⟩, iha hρ h.2⟩

/-- Each declared source variable maps to an expression scoped in the replacement context. -/
def TermSubst.Scoped (τ : TermSubst) (Ξ : CubeCtx) (source target : Nat) : Prop :=
  ∀ ⦃i⦄, i < source → (τ i).checkScope Ξ target = true

theorem TermSubst.Scoped.lift {Ξ : CubeCtx} {τ : TermSubst} {source target : Nat}
    (h : τ.Scoped Ξ source target) : τ.lift.Scoped Ξ (source + 1) (target + 1) := by
  intro i hi
  cases i with
  | zero => exact decide_eq_true (Nat.zero_lt_succ _)
  | succ i =>
      exact Expr.checkScope_renameTerm (fun {_} hlt => Nat.succ_lt_succ hlt)
        (h (Nat.lt_of_succ_lt_succ hi))

theorem TermSubst.Scoped.reindexCube {Ξ' Ξ : CubeCtx} {τ : TermSubst} {source target : Nat}
    (h : τ.Scoped Ξ source target) (σ : CubeSubst Ξ' Ξ) :
    (τ.reindexCube σ).Scoped Ξ' source target := by
  intro i hi
  exact Expr.checkScope_substCube σ (h hi)

/-- Checked replacements preserve structural scope through both forms of binder. -/
theorem Expr.checkScope_substTerm {Ξ : CubeCtx} {source target : Nat} {e : Expr} {τ : TermSubst}
    (hτ : τ.Scoped Ξ source target) (h : e.checkScope Ξ source = true) :
    (e.substTerm Ξ τ).checkScope Ξ target = true := by
  induction e generalizing Ξ source target τ with
  | var i => exact hτ (of_decide_eq_true h)
  | univ | unitType | unit | recBot => rfl
  | recOr _ _ _ _ iha ihb =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substTerm, checkScope, Bool.and_eq_true]
      exact ⟨⟨⟨h.1.1.1, iha hτ h.1.1.2⟩, h.1.2⟩, ihb hτ h.2⟩
  | pi A B ihA ihB | sigma A B ihA ihB | lam A B ihA ihB =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substTerm, checkScope, Bool.and_eq_true]
      exact ⟨ihA hτ h.1, ihB hτ.lift h.2⟩
  | app f t ihf iht | pair f t ihf iht =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substTerm, checkScope, Bool.and_eq_true]
      exact ⟨ihf hτ h.1, iht hτ h.2⟩
  | fst t ih | snd t ih | refl t ih | modal _ t ih | modIntro _ t ih => exact ih hτ h
  | id A t u ihA iht ihu | coerce A t u ihA iht ihu =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substTerm, checkScope, Bool.and_eq_true]
      exact ⟨⟨ihA hτ h.1.1, iht hτ h.1.2⟩, ihu hτ h.2⟩
  | idElim _ _ _ _ _ _ ihA iha ihB ihd ihy ihp =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substTerm, checkScope, Bool.and_eq_true]
      obtain ⟨⟨⟨⟨⟨hA, ha⟩, hB⟩, hd⟩, hy⟩, hp⟩ := h
      exact ⟨⟨⟨⟨⟨ihA hτ hA, iha hτ ha⟩, ihB hτ.lift.lift hB⟩, ihd hτ hd⟩, ihy hτ hy⟩, ihp hτ hp⟩
  | shapePi J φ A ih | shapeLam J φ A ih =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substTerm, checkScope, Bool.and_eq_true]
      exact ⟨h.1, ih (hτ.reindexCube (CubeSubst.weaken J Ξ)) h.2⟩
  | shapeApp f s ih =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substTerm, checkScope, Bool.and_eq_true]
      exact ⟨ih hτ h.1, h.2⟩
  | restrict A φ a ihA iha =>
      simp only [checkScope, Bool.and_eq_true] at h
      simp only [substTerm, checkScope, Bool.and_eq_true]
      exact ⟨⟨ihA hτ h.1.1, h.1.2⟩, iha hτ h.2⟩

private def boundaryTerm : Expr :=
  .lam (.univ .zero) (.shapeLam .interval (.eq (.var 1) (.var 0))
    (.restrict (.var 1) (.le (.var 0) (.var 1)) (.shapeApp (.var 0) (.var 0))))

private def boundarySubst : TermSubst := fun _ => .shapeApp (.var 0) (.var 0)
private def endpointSubst := CubeSubst.single (Ξ := []) CubeTyping.zero

-- The inserted image depends on outer ordinary and cube variables. Both move to index one
-- before the outer cube variable is instantiated. The local variables at zero stay bound.
example : (boundaryTerm.substTerm [.interval] boundarySubst).checkScope [.interval] 1 = true := by
  apply Expr.checkScope_substTerm (source := 1) (h := rfl)
  intro _ _
  rfl

private def boundaryResult : Expr :=
  .lam (.univ .zero) (.shapeLam .interval (.eq .zero (.var 0))
    (.restrict (.shapeApp (.var 1) .zero) (.le (.var 0) .zero) (.shapeApp (.var 0) (.var 0))))

example : (boundaryTerm.substTerm [.interval] boundarySubst).substCube endpointSubst =
    boundaryResult := rfl

example : (boundaryTerm.substCube endpointSubst).substTerm [] (boundarySubst.reindexCube endpointSubst) =
    boundaryResult := rfl

end RzkCore
