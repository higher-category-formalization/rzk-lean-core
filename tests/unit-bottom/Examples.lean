import RzkCore.UnitAndBottom

open RzkCore

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def emptyContext : Context := ⟨[], [], []⟩
private def zeroFace := Tope.eq (.var 0) .zero
private def oneFace := Tope.eq (.var 0) .one
private def inconsistent : Context := ⟨[.interval], [zeroFace, oneFace], []⟩
private def U₀ : Expr := .univ .zero

private theorem zero : limits.Allows .zero := ⟨trivial, by decide⟩
private theorem one : limits.Allows (.succ .zero) := ⟨trivial, by decide⟩
private theorem emptyChecked : CheckedContext limits emptyContext := .boundedContext rfl .nil
private theorem zeroGuard : CheckedContext limits (emptyContext.withCubeGuard .interval zeroFace) :=
  .boundedContext rfl .nil
private theorem inconsistentChecked : CheckedContext limits inconsistent := .boundedContext rfl .nil

example : Derivable limits (.hasType emptyContext .unitType U₀) :=
  .memberOfType (.unitForm emptyChecked zero)

example : Derivable limits (.hasType emptyContext .unitType (.univ (.succ .zero))) :=
  .memberLift (.memberOfType (.unitForm emptyChecked zero)) one (by decide)

example : Derivable limits
    (.convTerm (emptyContext.withTerm .unitType) (.var 0) .unit .unitType) :=
  .unitEta (.var (A := .unitType) (.extendContext emptyChecked (.unitForm emptyChecked zero) rfl) rfl)

example : Derivable limits
    (.hasType emptyContext (.shapeLam .interval zeroFace .unit) (.shapePi .interval zeroFace .unitType)) :=
  .shapeLam emptyChecked (.unitForm zeroGuard zero) (.unitIntro zeroGuard zero)

private def contradictionCert : TopeCert :=
  .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 0)) (.assume 1))

private theorem contradictionChecked :
    verifyTopeCert inconsistent.cubes inconsistent.topes contradictionCert .bot = true := rfl

private theorem abortInFamily :
    Derivable limits (.hasType (inconsistent.withTerm U₀) .recBot (.var 0)) := by
  have checked := Derivable.extendContext inconsistentChecked (.univForm inconsistentChecked one) rfl
  exact .recBotOfCert (.typeOfMember (.var (A := U₀) checked rfl) zero) contradictionChecked

example : Derivable limits (.hasType inconsistent .recBot .unitType) :=
  abortInFamily.substTerm
    (CheckedTermSubst.single (.memberOfType (.unitForm inconsistentChecked zero)) rfl)

private def substituteZero : CubeSubst [] [.interval] := CubeSubst.single (Ξ := []) .zero

example : Derivable limits
    (.hasType ((inconsistent.withTerm U₀).substCube substituteZero) .recBot (.var 0)) :=
  abortInFamily.substCube substituteZero

example : verifyTopeCert [.interval] [] contradictionCert .bot = false := rfl

#print axioms Derivable.recBotOfCert
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms Derivable.no_univ_self
