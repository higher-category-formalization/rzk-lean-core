import RzkCore.ConversionCertificate

open RzkCore

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def empty : Context := ⟨[], [], []⟩
private def U₀ : Expr := .univ .zero

-- The conversion checker receives independently checked typing premises.
-- This fixture adapter uses a finite selection of closed Lean derivations.
-- The ordinary bounded premise adapter is also exercised below.
private structure Fixture where
  goal : Judgment
  prove : ∀ {l : UniverseLimits}, l.Allows .zero → l.Allows (.succ .zero) → Derivable l goal

private abbrev Cert := Fixture ⊕ BoundedCertificate
private abbrev Trace := ConversionTrace Cert

private def premises : ConversionPremiseChecker Cert where
  check l earlier goal
    | .inr certificate => BoundedCertificate.checkAt l earlier goal certificate
    | .inl fixture =>
      if h : l.checkLevel .zero = true ∧ l.checkLevel (.succ .zero) = true ∧ fixture.goal = goal then
        some (SupportedJudgment.closed
          (h.2.2 ▸ fixture.prove (UniverseLimits.checkLevel_sound h.1) (UniverseLimits.checkLevel_sound h.2.1)))
      else none

private def run (goal : Judgment) (trace : Trace) : Bool :=
  (conversionCertifyingChecker premises limits).verify goal trace

private def fromFixture (f : Fixture) : Trace := .premise (.inl f)

private def node (Γ : Context) (rule : ConversionRule) (children : List Trace) : Trace :=
  .step Γ rule (.ofList children)

private def onFace (f : Fixture) (φ : Tope) (sorted : φ.checkScope f.goal.context.cubes = true) : Fixture :=
  ⟨f.goal.withContext (f.goal.context.withFace φ), fun lo hi => (f.prove lo hi).assumeFace sorted⟩

private def unitForm (Γ : Context) (wellScoped : Γ.topes.all (Tope.checkScope Γ.cubes) = true)
    (noTerms : Γ.types = []) : Fixture :=
  ⟨.isType Γ .unitType .zero,
    fun lo _ => .unitForm (.boundedContext wellScoped (noTerms.symm ▸ CheckedTelescope.nil)) lo⟩

private def unitIntro (Γ : Context) (wellScoped : Γ.topes.all (Tope.checkScope Γ.cubes) = true) : Fixture :=
  ⟨.hasType (Γ.retype []) .unit .unitType, fun lo _ => .unitIntro (.boundedContext wellScoped .nil) lo⟩

private def redex : Expr := .app (.lam .unitType (.var 0)) .unit

private def beta (Γ : Context) (wellScoped : Γ.topes.all (Tope.checkScope Γ.cubes) = true)
    (noTerms : Γ.types = []) : Trace :=
  let u := unitForm Γ wellScoped noTerms
  let body := Γ.withTerm .unitType
  node Γ (.piBeta .unitType .unitType (.var 0) .unit .zero .zero)
    [fromFixture u,
     fromFixture ⟨.isType body .unitType .zero, fun lo hi =>
        .unitForm (.extendContext (u.prove lo hi).checkedContext (u.prove lo hi) rfl) lo⟩,
     fromFixture ⟨.hasType body (.var 0) .unitType, fun lo hi =>
        .var (A := .unitType) (.extendContext (u.prove lo hi).checkedContext (u.prove lo hi) rfl) rfl⟩,
     fromFixture ⟨.hasType Γ .unit .unitType, fun lo hi => .unitIntro (u.prove lo hi).checkedContext lo⟩]

example : run (.termEq empty redex .unit .unitType) (beta empty rfl rfl) = true := rfl

-- A valid certificate does not authorize a different requested endpoint.
example : run (.termEq empty redex redex .unitType) (beta empty rfl rfl) = false := rfl

private def boundaryBase : Context := ⟨[.interval], [], []⟩
private def zeroGuard : Tope := .eq (.var 0) .zero
private def localΓ := boundaryBase.withFace zeroGuard
private def restricted := Expr.restrict .unitType zeroGuard .unit
private def boundaryCtx := localΓ.withTerm restricted
private def offBoundaryCtx := boundaryBase.withTerm restricted

private def boundaryArgs (Γ : Context) (wellScoped : Γ.topes.all (Tope.checkScope Γ.cubes) = true)
    (cubes : Γ.cubes = [.interval]) (types : Γ.types = []) : List Trace :=
  let u := unitForm Γ wellScoped types
  let localBoundary : Fixture := ⟨.hasType (Γ.withFace zeroGuard) .unit .unitType, fun lo hi =>
    (Derivable.unitIntro (u.prove lo hi).checkedContext lo).assumeFace (cubes.symm ▸ (rfl : zeroGuard.checkScope [.interval] = true))⟩
  let c := Γ.withTerm restricted
  [fromFixture ⟨.isType c .unitType .zero, fun lo hi =>
    let h := u.prove lo hi
    let formation := Derivable.restrictForm h (localBoundary.prove lo hi)
    .unitForm (.extendContext h.checkedContext formation (cubes.symm ▸ rfl)) lo⟩,
   fromFixture ⟨.hasType (c.withFace zeroGuard) .unit .unitType, fun lo hi =>
    let h := u.prove lo hi
    let formation := Derivable.restrictForm h (localBoundary.prove lo hi)
    (Derivable.unitIntro (.extendContext h.checkedContext formation (cubes.symm ▸ rfl)) lo).assumeFace (cubes.symm ▸ rfl)⟩,
   fromFixture ⟨.hasType c (.var 0) restricted, fun lo hi =>
    let h := u.prove lo hi
    let formation := Derivable.restrictForm h (localBoundary.prove lo hi)
    .var (A := restricted) (.extendContext h.checkedContext formation (cubes.symm ▸ rfl)) rfl⟩]

private def boundaryStep := ConversionRule.boundary .unitType .unit (.var 0) zeroGuard .zero (.assume 0)

example : run (.termEq boundaryCtx ((.var 0 : Expr).cast restricted .unitType) .unit .unitType)
    (node boundaryCtx boundaryStep (boundaryArgs localΓ rfl rfl rfl)) = true := rfl

example : run (.termEq offBoundaryCtx ((.var 0 : Expr).cast restricted .unitType) .unit .unitType)
    (node offBoundaryCtx boundaryStep (boundaryArgs boundaryBase rfl rfl rfl)) = false := rfl

private def shapeFace : Tope := .eq (.var 0) .zero
private def shapeCtx := empty.withCubeGuard .interval shapeFace
private def shapeInputs : List Trace :=
  [fromFixture ⟨.isContext empty, fun _ _ => .boundedContext rfl .nil⟩,
   fromFixture (unitForm shapeCtx rfl rfl), fromFixture (unitIntro shapeCtx rfl)]

example : run (.termEq empty (.shapeApp (.shapeLam .interval shapeFace .unit) .zero) .unit .unitType)
    (node empty (.shapeBeta .interval shapeFace .unitType .unit .zero .zero .eqRefl) shapeInputs) =
    true := rfl

example : run (.termEq empty (.shapeApp (.shapeLam .interval shapeFace .unit) .one) .unit .unitType)
    (node empty (.shapeBeta .interval shapeFace .unitType .unit .one .zero .eqRefl) shapeInputs) =
    false := rfl

private def covers : Context := ⟨[.interval, .interval], [], []⟩
private def left : Tope := .le (.var 0) (.var 1)
private def right : Tope := .le (.var 1) (.var 0)
private def forward := Expr.recOr left redex right .unit
private def reversed := Expr.recOr right .unit left redex

private def redexTyped (Γ : Context) (wellScoped : Γ.topes.all (Tope.checkScope Γ.cubes) = true)
    (noTerms : Γ.types = []) : Fixture :=
  ⟨.hasType Γ redex .unitType, fun lo hi =>
    let u := (unitForm Γ wellScoped noTerms).prove lo hi
    let under := Derivable.extendContext u.checkedContext u rfl
    .piApp (.piLam u (.unitForm under lo) (.var (A := .unitType) under rfl))
      (Derivable.unitIntro u.checkedContext lo)⟩

private theorem coveredChoices {l : UniverseLimits} (lo : l.Allows .zero) (hi : l.Allows (.succ .zero)) :
    Derivable l (.hasType covers forward .unitType) ∧ Derivable l (.hasType covers reversed .unitType) := by
  have u := (unitForm covers rfl rfl).prove lo hi
  have leftTyped := (redexTyped (covers.withFace left) rfl rfl).prove lo hi
  have rightTyped := (unitIntro (covers.withFace right) rfl).prove lo hi
  let both := (covers.withFace left).withFace right
  have bothU := (unitForm both rfl rfl).prove lo hi
  have bothContext := bothU.checkedContext
  have arg := Derivable.unitIntro bothContext lo
  have bind := Derivable.extendContext bothContext bothU rfl
  have body := Derivable.var (A := .unitType) (i := 0) bind rfl
  have overlap : Derivable l (.termEq both redex .unit .unitType) :=
    .termEqStep ((redexTyped both rfl rfl).prove lo hi) arg
      (.piBeta bothU (.unitForm bind lo) body arg rfl)
  exact (Derivable.recOrSwap u leftTyped rightTyped overlap (.leTotal (.var rfl) (.var rfl))).termEqTyped

private def forwardTyped : Fixture :=
  ⟨.hasType covers forward .unitType, fun lo hi => (coveredChoices lo hi).1⟩

private def reversedTyped : Fixture :=
  ⟨.hasType covers reversed .unitType, fun lo hi => (coveredChoices lo hi).2⟩

private def atLeft : Trace :=
  let Γ := covers.withFace left
  let fwd := node Γ (.recOrBetaLeft .unitType redex .unit left right (.assume 0))
    [fromFixture (onFace forwardTyped left rfl),
      fromFixture (redexTyped (Γ.withFace left) rfl rfl)]
  let rev := node Γ (.recOrBetaRight .unitType .unit redex right left (.assume 0))
    [fromFixture (onFace reversedTyped left rfl),
      fromFixture (redexTyped (Γ.withFace left) rfl rfl)]
  node Γ (.termTrans forward redex reversed .unitType)
    [fwd, node Γ (.termSymm reversed redex .unitType) [rev]]

private def atRight : Trace :=
  let Γ := covers.withFace right
  let fwd := node Γ (.recOrBetaRight .unitType redex .unit left right (.assume 0))
    [fromFixture (onFace forwardTyped right rfl),
      fromFixture (unitIntro (Γ.withFace right) rfl)]
  let rev := node Γ (.recOrBetaLeft .unitType .unit redex right left (.assume 0))
    [fromFixture (onFace reversedTyped right rfl),
      fromFixture (unitIntro (Γ.withFace right) rfl)]
  node Γ (.termTrans forward .unit reversed .unitType)
    [fwd, node Γ (.termSymm reversed .unit .unitType) [rev]]

private def cover : Trace :=
  node covers (.cover .unitType forward reversed left right .leTotal)
    [fromFixture forwardTyped, fromFixture reversedTyped, atLeft, atRight]

example : run (.termEq covers forward reversed .unitType) cover = true := rfl
example : run (.termEq covers reversed forward .unitType)
    (node covers (.termSymm forward reversed .unitType) [cover]) = true := rfl

-- In the refined context the original left guard is checked from index one.
private def refined := (covers.withFace left).withFace right

example : run (.termEq refined forward reversed .unitType)
    (node (covers.withFace left) (.refineTerm forward reversed .unitType [right, left] [.assume 1])
      [atLeft]) = true := rfl

example : run (.termEq refined forward reversed .unitType)
    (node (covers.withFace left) (.refineTerm forward reversed .unitType [right, left] [.assume 0])
      [atLeft]) = false := rfl

private def afterA := empty.withTerm U₀
-- A type-valued cover can be lifted to the top available classifier.
-- Branch replay uses its typed inputs without forming that universe as an object.
private def topCover := Expr.recOr .top .unitType .top .unitType
private def U₁ : Expr := .univ (.succ .zero)

private def liftedBranch : Fixture :=
  ⟨.hasType (empty.withFace .top) .unitType U₁,
    fun lo hi => (.memberOfType ((unitForm (empty.withFace .top) rfl rfl).prove lo hi) :
      Derivable _ (.hasType (empty.withFace .top) .unitType U₀)).memberLift hi (by
        exact Nat.zero_le _)⟩

private def liftedChoice : Fixture :=
  ⟨.hasType empty topCover U₁, fun {levels} lo hi => by
    have Γ : CheckedContext levels empty := .boundedContext rfl .nil
    have originalBranch := Derivable.memberOfType ((unitForm (empty.withFace .top) rfl rfl).prove lo hi)
    have overlap := Derivable.termRefl (originalBranch.assumeFace (φ := .top) rfl)
    have original := Derivable.recOr (.univForm Γ hi) originalBranch originalBranch overlap (.disjIntroL .topIntro)
    exact original.memberLift hi (Nat.zero_le _)⟩

example : run (.termEq empty topCover .unitType U₁)
    (node empty (.recOrBetaLeft U₁ .unitType .unitType .top .top .topIntro)
      [fromFixture liftedChoice, fromFixture liftedBranch]) = true := rfl

example : run (.termEq empty topCover .unitType U₁)
    (node empty (.recOrBetaRight U₁ .unitType .unitType .top .top .topIntro)
      [fromFixture liftedChoice, fromFixture liftedBranch]) = true := rfl

private def variance := afterA.withTerm (.var 0)
private def ambient : Expr := .var 1
private def boundaryValue : Expr := .var 0
private def R := Expr.restrict ambient .top boundaryValue

private theorem varianceContext {l : UniverseLimits} (lo : l.Allows .zero)
    (hi : l.Allows (.succ .zero)) : CheckedContext l variance := by
  have h₀ : CheckedContext l empty := .boundedContext rfl .nil
  have h₁ := Derivable.extendContext h₀ (.univForm h₀ hi) rfl
  exact .extendContext h₁ (.typeOfMember (.var (A := U₀) h₁ rfl) lo) rfl

private def ambientForm : Fixture :=
  ⟨.isType variance ambient .zero, fun lo hi =>
    .typeOfMember (.var (A := U₀) (varianceContext lo hi) rfl) lo⟩

private def boundaryTyped : Fixture :=
  ⟨.hasType variance boundaryValue ambient, fun lo hi =>
    .var (A := .var 0) (varianceContext lo hi) rfl⟩

private def RForm : Fixture :=
  ⟨.isType variance R .zero, fun lo hi =>
    .restrictForm (ambientForm.prove lo hi) ((boundaryTyped.prove lo hi).assumeFace (φ := .top) rfl)⟩

private def forgets : Fixture :=
  ⟨.subType variance R ambient (.lam R (.var 0)),
    fun lo hi => .restrictForget (RForm.prove lo hi)⟩

private def codeUniverse : Fixture :=
  ⟨.isType variance U₀ (.succ .zero), fun lo hi =>
    .univForm (varianceContext lo hi) hi⟩

private def restrictedCode : Fixture :=
  ⟨.hasType variance R U₀, fun lo hi => .memberOfType (RForm.prove lo hi)⟩

private def idInput : Fixture :=
  ⟨.isType variance (.id U₀ R R) (.succ .zero), fun lo hi =>
    .idForm (codeUniverse.prove lo hi) (restrictedCode.prove lo hi) (restrictedCode.prove lo hi)⟩

private def idOutput : Fixture :=
  ⟨.isType variance (.id U₀ R ambient) (.succ .zero), fun lo hi =>
    .idForm (codeUniverse.prove lo hi) (restrictedCode.prove lo hi)
      (.memberOfType (ambientForm.prove lo hi))⟩

private def idArguments : List Trace :=
  [fromFixture idInput, fromFixture idOutput,
   node variance (.typeRefl U₀ (.succ .zero)) [fromFixture codeUniverse],
   node variance (.termRefl R U₀) [fromFixture restrictedCode]]

-- Both Id types form. The checked forgetful judgment is available at
-- precisely its source and target, including when the raw witness is shared.
example : (premises.check limits [] idInput.goal (.inl idInput)).isSome = true := rfl
example : (premises.check limits [] idOutput.goal (.inl idOutput)).isSome = true := rfl
example : (premises.check limits [] forgets.goal (.inl forgets)).isSome = true := rfl

example : run (.typeEq variance U₀ U₀ (.succ .zero))
    (node variance (.typeRefl U₀ (.succ .zero)) [fromFixture codeUniverse]) = true := rfl
example : run (.termEq variance R R U₀)
    (node variance (.termRefl R U₀) [fromFixture restrictedCode]) = true := rfl

-- The first bad comparison in all-equal requires R ≡ A as codes in U₀.
-- Its first four inputs pass. The final input is only a directed map.
example : run (.termEq variance R ambient U₀) (fromFixture forgets) = false := rfl

example :
    run (.typeEq variance (.id U₀ R R) (.id U₀ R ambient) (.succ .zero))
      (node variance (.idCongr U₀ U₀ R R R ambient (.succ .zero))
        (idArguments ++ [fromFixture forgets])) = false := rfl

private def unitVariance : Fixture :=
  ⟨.isType variance .unitType .zero, fun lo hi => .unitForm (varianceContext lo hi) lo⟩

private def inLambda := variance.withTerm .unitType
private def weakenUnit (premise : Fixture) (context : premise.goal.context = variance) : Fixture :=
  ⟨premise.goal.substTerm inLambda.types (fun i => .var (i + 1)), fun {l} lo hi => by
    have unit : Derivable l (.isType premise.goal.context .unitType .zero) := by
      rw [context]
      exact unitVariance.prove lo hi
    have weakened := (premise.prove lo hi).weakenTerm unit (by rw [context]; rfl)
    simpa only [context, inLambda] using weakened⟩

private def lambdaCtx := inLambda.withFace .top
private def aLambda : Expr := ambient.renameTerm Nat.succ
private def rLambda : Expr := R.renameTerm Nat.succ
private def codeInLambda := onFace (weakenUnit codeUniverse rfl) .top rfl
private def forgettingInLambda := onFace (weakenUnit forgets rfl) .top rfl

private def validLambda : Fixture :=
  ⟨.hasType (variance.withFace .top) (.lam .unitType rLambda) (.pi .unitType U₀),
    fun lo hi => by
      have domain := unitVariance.prove lo hi
      have result := (weakenUnit codeUniverse rfl).prove lo hi
      have body := (weakenUnit restrictedCode rfl).prove lo hi
      exact (Derivable.piLam domain result body).assumeFace (φ := .top) rfl⟩

private def otherLambda : Fixture :=
  ⟨.hasType (variance.withFace .top) (.lam .unitType aLambda) (.pi .unitType U₀),
    fun lo hi => by
      have domain := unitVariance.prove lo hi
      have result := (weakenUnit codeUniverse rfl).prove lo hi
      let member : Fixture :=
        ⟨.hasType variance ambient U₀, fun lo hi => .memberOfType (ambientForm.prove lo hi)⟩
      have body := (weakenUnit member rfl).prove lo hi
      exact (Derivable.piLam domain result body).assumeFace (φ := .top) rfl⟩

example : (premises.check limits [] validLambda.goal (.inl validLambda)).isSome = true := rfl
example : (premises.check limits [] otherLambda.goal (.inl otherLambda)).isSome = true := rfl

-- The lambda fixture reaches the same code comparison inside the binder.
example : run (.termEq lambdaCtx rLambda aLambda U₀)
    (fromFixture forgettingInLambda) = false := rfl

example : run (.termEq (variance.withFace .top) (.lam .unitType rLambda) (.lam .unitType aLambda)
      (.pi .unitType U₀))
    (node (variance.withFace .top) (.lamCongr .unitType U₀ rLambda aLambda .zero (.succ .zero))
      [fromFixture (onFace unitVariance .top rfl),
       fromFixture codeInLambda, fromFixture forgettingInLambda]) = false := rfl

-- A real declaration can be cited only by the exact earlier identity,
-- judgment, level values, and height. An unfolding reports conversion use.
private def declaration (name : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"test/repo", "test-commit", "Conversion.rzk", [], name⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩

private def unitEquality : Judgment := .typeEq empty .unitType .unitType .zero
private def first := declaration "definitional-equality" unitEquality
private def later := declaration "uses-definitional-equality" unitEquality
private def useFirst : DeclarationUse := ⟨first.key, unitEquality⟩
private def missing : DeclarationUse := ⟨(declaration "unavailable" unitEquality).key, unitEquality⟩
private def firstTrace : Trace := node empty (.typeRefl .unitType .zero) [fromFixture (unitForm empty rfl rfl)]
private def laterTrace : Trace := node empty (.typeSymm .unitType .unitType .zero) [.unfold useFirst]

private def submit (d : DeclarationInstance) (trace : Trace) :
    DeclarationSubmission (ConversionDeclarationCertificate Cert) :=
  ⟨d, some ⟨trace, []⟩⟩

private def audited := checkDeclarations (conversionDeclarationVerifier premises) []
  [submit first firstTrace, submit later laterTrace]

example : audited.isSome = true := rfl
example : audited.map (List.map (·.footprint.conversionDeps.declarations)) =
    some [[useFirst], []] := rfl
example : audited.map (List.map (·.footprint.proofDeps.declarations)) = some [[], []] := rfl
example : audited.map (List.map (·.dependencyClosure)) = some [[first.key], []] := rfl

example : (checkDeclarations (conversionDeclarationVerifier premises) []
    [submit later laterTrace, submit first firstTrace]).isNone = true := rfl
example : (checkDeclarations (conversionDeclarationVerifier premises) []
    [submit first firstTrace, submit later (.unfold missing)]).isNone = true := rfl

private def aTerm : Judgment := .hasType afterA (.var 0) U₀
private def assumed : ExternalAssumption := ⟨.postulate, ⟨(declaration "typed-code" aTerm).key, aTerm⟩⟩
private def dependent := declaration "reflexive-code" (.termEq afterA (.var 0) (.var 0) U₀)
private def assumedTrace : Trace :=
  node afterA (.termRefl (.var 0) U₀) [.premise (.inr (.reference (.external assumed)))]

example : (verifyConversion boundedConversionPremises limits [] (.termEq afterA (.var 0) (.var 0) U₀)
    (.step afterA (.termRefl (.var 0) U₀) (.ofList [.premise (.variable afterA 0 U₀)]))).isSome =
    true := rfl

example : (checkDeclarations (conversionDeclarationVerifier premises) []
    [submit dependent assumedTrace]).isNone = true := rfl

example : run dependent.instanceData.judgment assumedTrace = false := rfl

example : (checkDeclarations (conversionDeclarationVerifier premises) [assumed]
    [submit dependent assumedTrace]).map (List.map (·.reportedAssumptions)) = some [[assumed]] := rfl

#print axioms verifyConversion
#print axioms verifyConversion_sound
#print axioms conversionCertifyingChecker
#print axioms conversionDeclarationVerifier
#print axioms checkDeclarations_sound
