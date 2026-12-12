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

private theorem Derivable.contextScope {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) :
    match j with
    | .isContext ctx => ctx.checkScope = true
    | _ => True := by
  induction h
  case boundedContext htopes htelescope =>
    exact Bool.and_eq_true_iff.mpr ⟨htopes, htelescope.checkScope⟩
  case extendContext _ _ hscope ih _ =>
    simpa only [Context.checkScope, Context.withTerm, TyCtx.checkScope, Bool.and_eq_true] using
      ⟨(Bool.and_eq_true_iff.mp ih).1,
       (Bool.and_eq_true_iff.mp ih).2, hscope⟩
  all_goals trivial

/-- Checked contexts satisfy the structural scope check. -/
theorem CheckedContext.checkScope {limits : UniverseLimits} {ctx : Context}
    (h : CheckedContext limits ctx) : ctx.checkScope = true :=
  h.contextScope

/-- The topes of a checked context are scoped and sorted. -/
theorem CheckedContext.topeScope {limits : UniverseLimits} {ctx : Context}
    (h : CheckedContext limits ctx) : ctx.topes.all (Tope.checkScope ctx.cubes) = true :=
  (Bool.and_eq_true_iff.mp h.checkScope).1

/-- Every classifier of `U_l` is strictly higher than `l` and below the stack height. -/
theorem UniverseType.univ_bounds {limits : UniverseLimits} {Γ : TyCtx} {l j : Level}
    (h : UniverseType limits Γ (.univ l) j) :
    l.eval limits.valuation < j.eval limits.valuation ∧ j.eval limits.valuation < limits.height := by
  obtain ⟨k, hk, _, hj, hle⟩ := h
  cases hk
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle, hj.2⟩

private theorem Derivable.univBoundsAux {limits : UniverseLimits} {judgment : Judgment}
    (h : Derivable limits judgment) :
    match judgment with
    | .isType _ (.univ l) j | .hasType _ (.univ l) (.univ j) =>
        l.eval limits.valuation < j.eval limits.valuation ∧ j.eval limits.valuation < limits.height
    | _ => True := by
  induction h
  case typeForm _ A _ _ htype _ | universeMember _ A _ _ htype _ =>
    cases A <;> first | trivial | exact htype.univ_bounds
  case typeLift _ t _ _ _ hj hle ih | memberLift _ t _ _ _ hj hle ih =>
    cases t <;> first | trivial | exact ⟨Nat.lt_of_lt_of_le ih.1 hle, hj.2⟩
  case typeOfMember _ t _ _ _ ih | memberOfType _ t _ _ ih =>
    cases t <;> first | trivial | exact ih
  case transport a _ B _ _ _ h _ _ =>
    cases a <;> try trivial
    cases B <;> first | trivial | contradiction
  case sigmaSndConvert _ B _ b _ _ _ _ ih _ _ =>
    cases b <;> try trivial
    cases B with
    | univ => exact ih
    | var i => cases i <;> trivial
    | _ => trivial
  case restrictIntro _ _ _ t _ _ _ _ _ _ _ _ | restrictIntroEq _ _ _ t _ _ _ _ _ _ _ _ =>
    cases t <;> trivial
  all_goals trivial

theorem Derivable.univMember_bounds {limits : UniverseLimits} {ctx : Context} {l j : Level}
    (h : Derivable limits (.hasType ctx (.univ l) (.univ j))) :
    l.eval limits.valuation < j.eval limits.valuation ∧ j.eval limits.valuation < limits.height :=
  h.univBoundsAux

/-- Raising a universe classifier also preserves membership, including for a variable. -/
theorem Derivable.liftUniverseMember {limits : UniverseLimits} {ctx : Context} {A : Expr} {l j : Level}
    (h : Derivable limits (.hasType ctx A (.univ l))) (hj : limits.Allows j)
    (hle : l.eval limits.valuation ≤ j.eval limits.valuation) :
    Derivable limits (.hasType ctx A (.univ j)) :=
  .memberLift h hj hle

/-- Type-in-type is unavailable even after raising a classifier. -/
theorem Derivable.no_univ_self {limits : UniverseLimits} {ctx : Context} {l : Level} :
    ¬ Derivable limits (.hasType ctx (.univ l) (.univ l)) :=
  fun h => Nat.lt_irrefl _ h.univMember_bounds.1

/-- Forming a universe requires room in the stack for its classifier. -/
theorem Derivable.univForm_bound {limits : UniverseLimits} {ctx : Context} {l j : Level}
    (h : Derivable limits (.isType ctx (.univ l) j)) :
    l.eval limits.valuation + 1 < limits.height :=
  Nat.lt_of_le_of_lt h.univBoundsAux.1 h.univBoundsAux.2

private def twoLevels : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def emptyContext : Context := ⟨[], [], []⟩
private theorem emptyChecked (limits : UniverseLimits) : CheckedContext limits emptyContext :=
  .boundedContext rfl .nil

private theorem allowsOne : twoLevels.Allows (.succ .zero) := ⟨trivial, by decide⟩

example : Derivable twoLevels (.isType emptyContext (.univ .zero) (.succ .zero)) :=
  Derivable.univForm (emptyChecked _) allowsOne

example : Derivable twoLevels (.hasType emptyContext (.univ .zero) (.univ (.succ .zero))) :=
  .universeMember (emptyChecked _) ((PrincipalLevel.univ .zero).universeType allowsOne)

example : ¬ Derivable twoLevels (.isType emptyContext (.univ (.succ .zero)) (.succ (.succ .zero))) :=
  fun h => Nat.lt_irrefl 2 h.univForm_bound

private def dependentContext : Context := ⟨[], [], [(.id, .var 0), (.id, .univ .zero)]⟩

private theorem dependentChecked : CheckedContext twoLevels dependentContext := by
  refine .boundedContext rfl (.cons (l := .zero)
    (.cons .nil ((PrincipalLevel.univ .zero).universeType allowsOne)) ?_)
  exact (PrincipalLevel.var (i := 0) rfl).universeType ⟨trivial, by decide⟩

-- The newest variable's annotation refers to the older variable at index one after weakening.
example : Derivable twoLevels (.hasType dependentContext (.var 0) (.var 1)) :=
  .var (A := .var 0) dependentChecked rfl

private def invalidContext : Context := ⟨[], [], [(.id, .var 0)]⟩

example : ¬ CheckedContext twoLevels invalidContext := by
  intro h
  have hscope := h.checkScope
  change false = true at hscope
  contradiction

end RzkCore
