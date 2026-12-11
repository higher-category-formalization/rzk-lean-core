import RzkCore.Certificate

open RzkCore

private def empty : Context := ⟨[], [], []⟩
private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def dep : Context := ⟨[], [], [(.id, .var 0), (.id, .univ .zero)]⟩
private def varGoal : Judgment := .hasType dep (.var 0) (.var 1)
private def varCert : BoundedCertificate := .variable dep 0 (.var 0)

example : (boundedCertifyingChecker limits).verify varGoal varCert = true := rfl
example : Derivable limits varGoal := (boundedCertifyingChecker limits).sound (c := varCert) rfl
example : (boundedCertifyingChecker limits).verify (.hasType dep (.var 0) (.var 0)) varCert =
    false := rfl

private def goal : Judgment := .isType empty (.univ .zero) (.succ .zero)
private def form : BoundedCertificate := .formation empty (.univ .zero) (.succ .zero)

private def declaration (name : String) (j : Judgment := goal) (values : List Nat := [])
    (height : Nat := 2) : DeclarationInstance :=
  ⟨⟨"test/repo", "test-commit", "Bounded.rzk", [], name⟩, [],
    ⟨values.length, [], [], []⟩, ⟨values, height, [], j⟩⟩

private def submit (d : DeclarationInstance) (cert : BoundedCertificate)
    (refs : List CertificateReference := []) : DeclarationSubmission BoundedDeclarationCertificate :=
  ⟨d, some ⟨cert, refs⟩⟩

private def first : DeclarationInstance := declaration "first"
private def later : DeclarationInstance := declaration "later"
private def useFirst : DeclarationUse := ⟨first.key, goal⟩
private def useLater : DeclarationUse := ⟨later.key, goal⟩
private def viaFirst : BoundedCertificate := .reference (.earlier useFirst)

private def ordered :=
  checkDeclarations boundedDeclarationVerifier []
    [submit first form, submit later viaFirst, submit (declaration "shared") viaFirst]

example : ordered.isSome = true := rfl
example : (ordered.map (List.map (·.dependencyClosure))) =
    some [[first.key], [first.key], []] := rfl

-- The same reference is absent before its declaration. Self and mutual cycles have no first proof.
example : checkDeclarations boundedDeclarationVerifier [] [submit later viaFirst] = none := rfl
example : checkDeclarations boundedDeclarationVerifier [] [submit first viaFirst] = none := rfl
example : checkDeclarations boundedDeclarationVerifier []
    [submit first (.reference (.earlier useLater)), submit later viaFirst] = none := rfl

example : checkDeclarations boundedDeclarationVerifier []
    [submit (declaration "short" (height := 1)) form] = none := rfl

example : checkDeclarations boundedDeclarationVerifier []
    [submit (declaration "swapped" (.isType empty (.univ .zero) .zero)) form] = none := rfl

private def valued : DeclarationInstance := declaration "valued" (values := [0])
example : checkDeclarations boundedDeclarationVerifier []
    [submit valued form, submit (declaration "differentValuation" (values := [1]))
      (.reference (.earlier ⟨valued.key, goal⟩))] = none := rfl

private def premisedGoal : Judgment :=
  .subType empty (.univ .zero) (.univ .zero) (.lam (.univ .zero) (.var 0))

example : (checkDeclarations boundedDeclarationVerifier []
    [submit first form, submit (declaration "subtype" premisedGoal) (.subRefl viaFirst)]).isSome =
    true := rfl
example : (boundedCertifyingChecker limits).verify premisedGoal (.subRefl form) = true := rfl
example : (boundedCertifyingChecker limits).verify premisedGoal (.subRefl varCert) = false := rfl

private def assumption : ExternalAssumption := ⟨.postulate, ⟨(declaration "axiom").key, goal⟩⟩
private def assumes : BoundedCertificate := .reference (.external assumption)

example : (boundedCertifyingChecker limits).verify goal assumes = false := rfl
example : checkDeclarations boundedDeclarationVerifier [] [submit later assumes] = none := rfl
example : Option.map (List.map (·.reportedAssumptions))
    (checkDeclarations boundedDeclarationVerifier [assumption] [submit later assumes]) =
    some [[assumption]] := rfl

private def withNamed (name : String) (binding : DeclarationId) : DeclarationInstance :=
  ⟨(declaration name).source, [⟨binding, .objectType⟩], ⟨0, [], [], [.objectType]⟩,
    ⟨[], 2, [.decl 0], goal⟩⟩

example : Option.map (List.map (·.dependencyClosure))
    (checkDeclarations boundedDeclarationVerifier []
      [submit first form, submit (withNamed "named" first.source) form [.earlier useFirst]]) =
    some [[first.key], []] := rfl

example : checkDeclarations boundedDeclarationVerifier []
    [submit first form, submit (withNamed "missing" first.source) form] = none := rfl
example : checkDeclarations boundedDeclarationVerifier []
    [submit first form, submit (withNamed "mismatch" later.source) form [.earlier useFirst]] =
    none := rfl

private def badPremise : ExternalAssumption :=
  ⟨.postulate, ⟨(declaration "badLevel").key, .isType empty (.univ .zero) (.succ (.succ .zero))⟩⟩

example : checkDeclarations boundedDeclarationVerifier [badPremise]
    [submit (declaration "badPremise" premisedGoal) (.subRefl (.reference (.external badPremise)))] =
    none := rfl

private def application (argument : Expr) : DeclarationInstance :=
  ⟨(declaration "applied").source, [], ⟨0, [], [], [.objectType]⟩,
    ⟨[], 2, [.objectType argument], goal⟩⟩

private def applicationZero := application (.univ .zero)
private def applicationOne := application (.univ (.succ .zero))
private def useApplicationZero : DeclarationUse := ⟨applicationZero.key, goal⟩
private def useApplicationOne : DeclarationUse := ⟨applicationOne.key, goal⟩
private def namedApplied := withNamed "namedApplied" applicationZero.source
private def applications : List (DeclarationSubmission BoundedDeclarationCertificate) :=
  [submit applicationZero form, submit applicationOne assumes]

example : checkDeclarations boundedDeclarationVerifier [assumption]
    (applications ++ [submit namedApplied form [.earlier useApplicationZero]]) = none := rfl
example : checkDeclarations boundedDeclarationVerifier [assumption]
    (applications ++ [submit namedApplied form [.earlier useApplicationOne]]) = none := rfl

private def rebound := declaration "A-at-zero"
private def useRebound : DeclarationUse := ⟨rebound.key, goal⟩

example : Option.map (List.map (·.dependencyClosure))
    (checkDeclarations boundedDeclarationVerifier [assumption] (applications ++
      [submit rebound (.reference (.earlier useApplicationZero)),
       submit (withNamed "namedRebound" rebound.source) form [.earlier useRebound]])) =
    some [[rebound.key, applicationZero.key], [applicationZero.key], [], []] := rfl

#print axioms boundedCertifyingChecker
#print axioms boundedDeclarationVerifier
#print axioms checkDeclarations_sound
