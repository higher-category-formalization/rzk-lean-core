import RzkCore.ConversionCertificate

namespace ConversionCertificateBoundsTest
open RzkCore

private def empty : Context := ⟨[], [], []⟩
private def membership : Judgment := .hasType empty (.univ .zero) (.univ (.var 0))
private def goal : Judgment := .termEq empty (.univ .zero) (.univ .zero) (.univ (.var 0))

private def declaration (name : String) (value : Nat) (height : Nat) (j : Judgment) :
    DeclarationInstance :=
  ⟨⟨"test/repo", "probe", "Probe.rzk", [], name⟩, [], ⟨1, [], [], []⟩, ⟨[value], height, [], j⟩⟩

private def validFormation := declaration "formation" 1 2 membership
private def invalidConversion := declaration "conversion" 0 1 goal
private def formationUse : DeclarationUse := ⟨validFormation.key, membership⟩
private def boundedCert : BoundedCertificate := .universeMember empty (.univ .zero) (.var 0)

-- This callback meets the documented conditional soundness contract.
-- It checks the actual prefix and exact target and reports the precise dependency.
-- The conversion verifier checks the dependency at its current limits after this call.
private def parameterChecker : ConversionPremiseChecker DeclarationUse where
  check _limits earlier j u := do
    guard (earlier.any fun d => decide (d.key = u.key ∧ d.declaration.instanceData.judgment = u.expected))
    if eq : u.expected = j then
      return ⟨⟨[u], []⟩, fun h => eq ▸ h.1 u (by simp)⟩
    else
      none

private def cert : ConversionDeclarationCertificate DeclarationUse :=
  ⟨.step empty (.termRefl (.univ .zero) (.univ (.var 0))) (.ofList [.premise formationUse]), []⟩

private def earlier := checkDeclarations boundedDeclarationVerifier []
  [⟨validFormation, some ⟨boundedCert, []⟩⟩]

-- The earlier instance has really been checked.
example : earlier.isSome = true := rfl

example : Derivable validFormation.instanceData.limits membership :=
  (boundedCertifyingChecker validFormation.instanceData.limits).sound (c := boundedCert) rfl

-- The accepted target cannot be derived at the requested stack.
example : ¬ Derivable invalidConversion.instanceData.limits goal := by
  intro h
  exact Nat.lt_irrefl 0 h.termEqTyped.1.univMember_bounds.1

-- The same dependency is rejected at the conversion's changed bounds
-- and retained when both its valuation and its height match.
example : (earlier.bind fun ds =>
    (conversionDeclarationVerifier parameterChecker).verify ds invalidConversion cert).isNone = true := rfl

private def validConversion := declaration "valid-conversion" 1 2 goal

example : (earlier.bind fun ds =>
    (conversionDeclarationVerifier parameterChecker).verify ds validConversion cert).map
    (·.conversionDeps.declarations) = some [formationUse] := rfl

-- Use the same adapters through a single history, so exact key-and-judgment resolution
-- and the authorization gate are exercised as well.
private def unified :
    DeclarationVerifier (BoundedDeclarationCertificate ⊕ ConversionDeclarationCertificate DeclarationUse)
      ConversionDeclarationValid where
  verify before d c := match c with
    | .inl b => boundedDeclarationVerifier.verify before d b
    | .inr c => (conversionDeclarationVerifier parameterChecker).verify before d c
  sound := by
    intro before d c fp h
    cases c with
    | inl b =>
      exact fun p _ => boundedDeclarationVerifier.sound h p
    | inr c =>
      exact (conversionDeclarationVerifier parameterChecker).sound h

private def checked := checkDeclarations unified []
  [⟨validFormation, some (.inl ⟨boundedCert, []⟩)⟩, ⟨invalidConversion, some (.inr cert)⟩]

example : checked.isNone = true := rfl

example : (checkDeclarations unified []
    [⟨validFormation, some (.inl ⟨boundedCert, []⟩)⟩, ⟨validConversion, some (.inr cert)⟩]).map
    (List.map (·.dependencyClosure)) = some [[validFormation.key], []] := rfl

private def assumed : ExternalAssumption := ⟨.postulate, formationUse⟩

private def externalChecker : ConversionPremiseChecker ExternalAssumption where
  check _limits _earlier j a :=
    if e : a.use.expected = j then
      some ⟨⟨[], [a]⟩, fun h => e ▸ h.2 a (by simp)⟩
    else none

private def externalCert : ConversionDeclarationCertificate ExternalAssumption :=
  ⟨.step empty (.termRefl (.univ .zero) (.univ (.var 0))) (.ofList [.premise assumed]), []⟩

-- Authorization does not change the fixed universe bounds of a trace.
example : (checkDeclarations (conversionDeclarationVerifier externalChecker) [assumed]
    [⟨invalidConversion, some externalCert⟩]).isNone = true := rfl
example : (checkDeclarations (conversionDeclarationVerifier externalChecker) [assumed]
    [⟨validConversion, some externalCert⟩]).map (List.map (·.reportedAssumptions)) =
    some [[assumed]] := rfl

end ConversionCertificateBoundsTest
