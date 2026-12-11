import RzkCore.Judgment

/-!
# Invariants of the bounded universe judgments

The checked telescope implies raw structural scope. For a universe expression
`U_l`, every admitted classifier is strictly above `l` and within the stack.
The finite bound is shared by the certificate and semantic interfaces.
-/

namespace RzkCore

theorem PrincipalLevel.checkScope {Ξ : CubeCtx} {Γ : TyCtx} {A : Expr} {l : Level}
    (h : PrincipalLevel Γ A l) : A.checkScope Ξ Γ.length = true := by
  cases h with
  | univ => rfl
  | var hi => exact decide_eq_true (List.getElem?_eq_some_iff.mp hi).choose

theorem CheckedTelescope.checkScope {limits : UniverseLimits} {Ξ : CubeCtx} {Γ : TyCtx}
    (h : CheckedTelescope limits Γ) : TyCtx.checkScope Ξ Γ = true := by
  induction h with
  | nil => rfl
  | cons _ hA ih =>
      obtain ⟨_, hlevel, _, _, _⟩ := hA
      simp [TyCtx.checkScope, ih, hlevel.checkScope (Ξ := Ξ)]

/-- Checked contexts satisfy the structural scope check. -/
theorem CheckedContext.checkScope {limits : UniverseLimits} {ctx : Context}
    (h : CheckedContext limits ctx) : ctx.checkScope = true := by
  simp [Context.checkScope, h.1, h.2.checkScope]

/-- Every classifier of `U_l` is strictly higher than `l` and below the stack height. -/
theorem UniverseType.univ_bounds {limits : UniverseLimits} {Γ : TyCtx} {l j : Level}
    (h : UniverseType limits Γ (.univ l) j) :
    l.eval limits.valuation < j.eval limits.valuation ∧ j.eval limits.valuation < limits.height := by
  obtain ⟨k, hk, _, hj, hle⟩ := h
  cases hk
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle, hj.2⟩

theorem Derivable.univMember_bounds {limits : UniverseLimits} {ctx : Context} {l j : Level}
    (h : Derivable limits (.hasType ctx (.univ l) (.univ j))) :
    l.eval limits.valuation < j.eval limits.valuation ∧ j.eval limits.valuation < limits.height := by
  cases h with
  | universeMember _ htype => exact htype.univ_bounds

private theorem Expr.univ_of_renameTerm {A : Expr} {ρ : TermRenaming} {l : Level}
    (h : A.renameTerm ρ = .univ l) : A = .univ l := by
  cases A <;> simp_all [Expr.renameTerm]

private theorem CheckedTelescope.allows_univ_annotation {limits : UniverseLimits} {Γ : TyCtx}
    {i : Nat} {l : Level} (h : CheckedTelescope limits Γ) (hget : Γ[i]? = some (.id, .univ l)) :
    limits.Allows l := by
  induction h generalizing i with
  | nil => simp at hget
  | @cons Γ A k _ hA ih =>
      cases i with
      | zero =>
          simp at hget
          subst A
          obtain ⟨_, hp, hk, _, _⟩ := hA
          cases hp
          exact ⟨hk.1, Nat.lt_trans (Nat.lt_succ_self _) hk.2⟩
      | succ i => exact ih (by simpa using hget)

/-- Raising a universe classifier also preserves membership, including for a variable. -/
theorem Derivable.liftUniverseMember {limits : UniverseLimits} {ctx : Context} {A : Expr} {l j : Level}
    (h : Derivable limits (.hasType ctx A (.univ l))) (hj : limits.Allows j)
    (hle : l.eval limits.valuation ≤ j.eval limits.valuation) :
    Derivable limits (.hasType ctx A (.univ j)) := by
  generalize heq : Judgment.hasType ctx A (.univ l) = judgment at h
  cases h with
  | universeMember hctx htype =>
      cases heq
      exact .universeMember hctx (htype.lift hj hle)
  | @var ctx' i annotation hctx hget =>
      injection heq with hctxEq hterm htype
      subst ctx'
      subst A
      have hann := Expr.univ_of_renameTerm htype.symm
      rw [hann] at hget
      have hl := hctx.2.allows_univ_annotation hget
      exact .universeMember hctx ((PrincipalLevel.var hget).universeType hl |>.lift hj hle)
  | typeForm | subRefl | restrictForget => cases heq

/-- Type-in-type is unavailable even after raising a classifier. -/
theorem Derivable.no_univ_self {limits : UniverseLimits} {ctx : Context} {l : Level} :
    ¬ Derivable limits (.hasType ctx (.univ l) (.univ l)) :=
  fun h => Nat.lt_irrefl _ h.univMember_bounds.1

/-- Forming a universe requires room in the stack for its classifier. -/
theorem Derivable.univForm_bound {limits : UniverseLimits} {ctx : Context} {l j : Level}
    (h : Derivable limits (.isType ctx (.univ l) j)) :
    l.eval limits.valuation + 1 < limits.height := by
  cases h with
  | typeForm _ htype =>
      have hb := htype.univ_bounds
      exact Nat.lt_of_le_of_lt hb.1 hb.2

private def twoLevels : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def emptyContext : Context := ⟨[], [], []⟩
private theorem emptyChecked (limits : UniverseLimits) : CheckedContext limits emptyContext :=
  ⟨rfl, .nil⟩

private theorem allowsOne : twoLevels.Allows (.succ .zero) := ⟨trivial, by decide⟩

example : Derivable twoLevels (.isType emptyContext (.univ .zero) (.succ .zero)) :=
  Derivable.univForm (emptyChecked _) allowsOne

example : Derivable twoLevels (.hasType emptyContext (.univ .zero) (.univ (.succ .zero))) :=
  .universeMember (emptyChecked _) ((PrincipalLevel.univ .zero).universeType allowsOne)

example : ¬ Derivable twoLevels (.isType emptyContext (.univ (.succ .zero)) (.succ (.succ .zero))) :=
  fun h => Nat.lt_irrefl 2 h.univForm_bound

private def dependentContext : Context := ⟨[], [], [(.id, .var 0), (.id, .univ .zero)]⟩

private theorem dependentChecked : CheckedContext twoLevels dependentContext := by
  refine ⟨rfl, .cons (l := .zero) (.cons .nil ((PrincipalLevel.univ .zero).universeType allowsOne)) ?_⟩
  exact (PrincipalLevel.var (i := 0) rfl).universeType ⟨trivial, by decide⟩

-- The newest variable's annotation refers to the older variable at index one after weakening.
example : Derivable twoLevels (.hasType dependentContext (.var 0) (.var 1)) :=
  .var (A := .var 0) dependentChecked rfl

private def invalidContext : Context := ⟨[], [], [(.id, .var 0)]⟩

example : ¬ Derivable twoLevels (.isType invalidContext (.univ .zero) (.succ .zero)) := by
  intro h
  cases h with
  | typeForm hctx _ =>
      have hscope := hctx.checkScope
      change false = true at hscope
      contradiction

end RzkCore
