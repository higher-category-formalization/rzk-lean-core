import RzkCore.ShapeRealization
import Semantics.Examples.HorizontalInterval

open RzkCore RzkCore.RealizedShape

namespace RealizationTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def Γ : Context := ⟨[], [], []⟩
private def face : Tope := .eq (.var 0) .zero
private theorem ctx : CheckedContext L Γ := .boundedContext rfl .nil
private def env : PointData.Environment L := ⟨[], []⟩
private theorem total : Formation L Γ .interval .top := (declaration (env := env) ctx rfl).1
private theorem cut : Formation L Γ .interval face := (declaration (env := env) ctx rfl).1

example : check {L with height := 1} Γ .interval face = false := rfl
example : check L Γ .interval (.eq (.var 1) .zero) = false := rfl
example : check L Γ .unit face = false := rfl
example : checkField Γ .interval .top .one .topIntro = true := rfl
example : checkField Γ .interval face .zero .eqRefl = true := rfl
example : checkField Γ .interval face .one .eqRefl = false := rfl
example : checkField Γ .interval .top .star .topIntro = false := rfl
example : checkPointMethod cut cut (.var 0) (.assume 0) = true := rfl
example : checkPointMethod total cut (.var 0) (.assume 0) = false := rfl
example : checkPointMethod total cut .zero .eqRefl = true := rfl

private def z : Shape cut := .point (fieldOfCheck (u := .zero) (c := .eqRefl) rfl)
private def identity : PointMethod cut cut :=
  pointMethodOfCheck (u := .var 0) (c := .assume 0) rfl
example : mapPoints identity z = z := rfl

private def pt (t : CubeTerm) (h : CubeTyping Γ.cubes t .interval) : Shape total :=
  .point ⟨t, h, .topIntro⟩
example : pt .zero .zero ≠ pt .one .one := by
  intro e
  cases e

-- The result restriction really mentions the new cube coordinate.
private theorem scopedCtx : CheckedContext L (Γ.withCubeGuard .interval .top) :=
  .boundedContext rfl .nil
private def varying : Method total :=
  ⟨.restrict .unitType face .unit, .unit,
    .restrictForm (.unitForm scopedCtx total.small)
      (.unitIntro (.boundedContext rfl .nil) total.small),
    Derivable.restrictSelf (.unitForm scopedCtx total.small)
      (.unitIntro scopedCtx total.small) rfl⟩

example : varying.motive (pt .zero .zero) = .restrict .unitType (.eq .zero .zero) .unit := rfl
example : varying.motive (pt .one .one) = .restrict .unitType (.eq .one .zero) .unit := rfl
example : Derivable L (.convTerm Γ (varying.apply (pt .one .one)) .unit
    (.restrict .unitType (.eq .one .zero) .unit)) := varying.beta _
example (x : Shape total) : Derivable L (.hasType Γ (varying.apply x)
    (.restrict (varying.motive x) .top (varying.result x))) := varying.onFace x rfl

-- u ≤ s admits the generic edge over s = 1. Pullback to zero excludes u = 1.
private def outer : Context := ⟨[.interval], [], []⟩
private def below : Tope := .le (.var 0) (.var 1)
private theorem triangle : Formation L outer .interval below :=
  formation (.boundedContext rfl .nil) rfl
private def diagonal : Shape triangle :=
  .point (fieldOfCheck (u := .var 0) (c := .leRefl) rfl)
private def endMap (t : CubeTerm) (h : CubeTyping Γ.cubes t .interval) :
    ShapeContextMap Γ outer :=
  ShapeContextMap.substitution (Γ := outer) (CubeSubst.single h) rfl

example : diagonal.pull (endMap .zero .zero) =
    .point (fieldOfCheck (u := .zero) (c := .leRefl) rfl) := rfl
example : checkField Γ .interval (below.subst ((endMap .zero .zero).cubes.lift .interval))
    .one .leOne = false := rfl
example : checkField Γ .interval (below.subst ((endMap .one .one).cubes.lift .interval))
    .one .leOne = true := rfl
example : checkField outer .interval (.le (.var 0) .one) (.var 0) .leOne = true := rfl

-- Ordinary substitution changes the body and leaves the shape argument fixed.
private def plus := Γ.withTerm .unitType
private theorem plusCtx : CheckedContext L plus :=
  .extendContext ctx (.unitForm ctx total.small) rfl
private theorem small : Formation L plus .interval face := formation plusCtx rfl
private theorem extended : CheckedContext L (plus.withCubeGuard .interval face) :=
  .extendContext (ctx := Γ.withCubeGuard .interval face) (.boundedContext rfl .nil)
    (.unitForm (.boundedContext rfl .nil) total.small) rfl
private def const : Method small :=
  ⟨.unitType, .var 0, .unitForm extended total.small, .var (A := .unitType) extended rfl⟩
private theorem subst : CheckedTermSubst L plus [] (TermSubst.single .unit) :=
  CheckedTermSubst.single (.unitIntro ctx total.small) rfl
private theorem constProof : const.Constant .unitType := ⟨.unitForm plusCtx total.small, rfl⟩
example : (const.retype subst).Constant .unitType := constProof.retype subst
example : (const.retype subst).result z = .unit := rfl
example : Derivable L (.convTerm Γ ((const.retype subst).apply z) .unit .unitType) :=
  (const.retype subst).rec_beta (constProof.retype subst) z

-- The two rejected goals fail for every possible certificate.
open Semantics Semantics.ShapeContexts

private theorem noOne (t : RealizedShape.Field Γ .interval face) : t.term ≠ .one := by
  rcases t with ⟨t, ht, hg⟩
  change t ≠ .one
  intro he
  subst t
  let p : Points (horizontalInterval.diagram.obj 0 0) [] :=
    ⟨fun _ => .star, fun _ => .star⟩
  have h := entails_sound horizontalInterval hg p (by simp [satisfies, Γ])
  change Value.point (horizontalInterval.one 0 0) = Value.point (horizontalInterval.zero 0 0) at h
  exact horizontalInterval.zero_ne_one 0 0 (Value.point.inj h.symm)

example (c : TopeCert) : checkField Γ .interval face .one c ≠ true :=
  fun h => noOne (fieldOfCheck (u := .one) (c := c) h) rfl

example (c : TopeCert) : checkPointMethod total cut (.var 0) c ≠ true := by
  intro h
  let d : PointMethod total cut := pointMethodOfCheck (u := .var 0) (c := c) h
  exact noOne (instantiatePoint d ⟨.one, .one, .topIntro⟩) rfl

#print axioms RzkCore.RealizedShape.formation
#print axioms RzkCore.RealizedShape.declaration
#print axioms RzkCore.RealizedShape.ind_point
#print axioms RzkCore.RealizedShape.rec_point
#print axioms RzkCore.RealizedShape.Method.domain
#print axioms RzkCore.RealizedShape.Method.sectionTyping
#print axioms RzkCore.RealizedShape.Method.motive_formed
#print axioms RzkCore.RealizedShape.Method.apply_typed
#print axioms RzkCore.RealizedShape.Method.result_typed
#print axioms RzkCore.RealizedShape.Method.beta
#print axioms RzkCore.RealizedShape.Method.constant_motive
#print axioms RzkCore.RealizedShape.Method.rec_beta
#print axioms RzkCore.RealizedShape.Formation.pull
#print axioms RzkCore.RealizedShape.Method.Constant.pull
#print axioms RzkCore.RealizedShape.Method.pull_commutes
#print axioms RzkCore.RealizedShape.Formation.retype
#print axioms RzkCore.RealizedShape.Method.Constant.retype
#print axioms RzkCore.RealizedShape.Method.retype_commutes
#print axioms RzkCore.RealizedShape.Method.onFace
#print axioms RzkCore.RealizedShape.Method.boundary
#print axioms RzkCore.RealizedShape.map_point
#print axioms RzkCore.RealizedShape.map_pull
#print axioms RzkCore.RealizedShape.map_retype
#print axioms RzkCore.CheckedTermSubst.liftCube
#print axioms RzkCore.ShapeContextMap.mapEntails
#print axioms RzkCore.verifyTopeCert_sound

end RealizationTests
