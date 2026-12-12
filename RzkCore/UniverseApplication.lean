import RzkCore.Bounded
import RzkCore.FullVerify

/-!
# Universe arguments of polymorphic functions

A product whose domain or codomain is `U i` cannot itself be passed
as an argument in `U i`. This is a bound on a resolved argument judgment.
It applies to every valuation and every certificate, independently of
the schematic-kind diagnostic in Rzk.
-/

namespace RzkCore

private def aboveUniverse (L : UniverseLimits) (A B : Expr) (j : Level) : Prop :=
  ∀ i, A = .univ i ∨ B = .univ i →
    i.eval L.valuation < j.eval L.valuation ∧ j.eval L.valuation < L.height

private theorem Derivable.aboveUniverseAux {L : UniverseLimits} {J : Judgment}
    (d : Derivable L J) :
    match J with
    | .isType _ (.pi A B) j | .hasType _ (.pi A B) (.univ j) => aboveUniverse L A B j
    | _ => True := by
  induction d
  case typeForm _ _ _ _ ht _ | universeMember _ _ _ _ ht _ =>
    obtain ⟨_, p, _⟩ := ht
    cases p <;> trivial
  case typeLift _ t _ _ _ hj le ih | memberLift _ t _ _ _ hj le ih =>
    cases t <;> try trivial
    exact fun i hi => ⟨Nat.lt_of_lt_of_le (ih i hi).1 le, hj.2⟩
  case typeOfMember _ t _ _ _ ih | memberOfType _ t _ _ ih =>
    cases t <;> first | trivial | exact ih
  case piForm hA hB allowed _ _ =>
    intro i hi
    refine ⟨?_, allowed.2⟩
    rcases hi with rfl | rfl
    · exact Nat.lt_of_lt_of_le (Derivable.memberOfType hA).univMember_bounds.1 (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (Derivable.memberOfType hB).univMember_bounds.1 (Nat.le_max_right _ _)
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

/-- A product with a universe as its domain or codomain belongs to a
strictly higher universe, even after lifting and decoding. -/
theorem Derivable.piUnivMember_bounds {L : UniverseLimits} {Γ : Context}
    {i j : Level} {A B : Expr} (h : Derivable L (.hasType Γ (.pi A B) (.univ j)))
    (hi : A = .univ i ∨ B = .univ i) :
    i.eval L.valuation < j.eval L.valuation ∧ j.eval L.valuation < L.height :=
  h.aboveUniverseAux i hi

/-- Neither the predicate type `X → U i` nor the quantified type
`Π X : U i, B X` can itself be an argument at `U i`. -/
theorem FullVerify.reject_sameLevelProduct (L : UniverseLimits) (Γ : Context)
    (i : Level) (A B : Expr) (hi : A = .univ i ∨ B = .univ i) (p : FullVerify.Proof) :
    (FullVerify.checker L).verify (.hasType Γ (.pi A B) (.univ i)) p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.lt_irrefl _ (((FullVerify.checker L).sound h).piUnivMember_bounds hi).1

end RzkCore
