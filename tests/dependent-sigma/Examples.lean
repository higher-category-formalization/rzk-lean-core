import RzkCore.DependentSigma

open RzkCore

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def U₀ : Expr := .univ .zero
private def emptyContext : Context := ⟨[], [], []⟩
private def afterP := emptyContext.withTerm U₀
private def afterQ := afterP.withTerm U₀
private def context := afterQ.withTerm (.var 0)
private def sumType : Expr := .sigma U₀ (.var 0)
private def pairTerm : Expr := .pair (.var 1) (.var 0)

private theorem one : limits.Allows (.succ .zero) := ⟨trivial, by decide⟩
private theorem zero : limits.Allows .zero := ⟨trivial, by decide⟩
private theorem maxBound : limits.Allows (.max (.succ .zero) .zero) :=
  ⟨⟨trivial, trivial⟩, by decide⟩
private theorem emptyChecked : CheckedContext limits emptyContext := .boundedContext rfl .nil
private theorem pChecked : CheckedContext limits afterP :=
  .extendContext emptyChecked (.univForm emptyChecked one) rfl
private theorem qChecked : CheckedContext limits afterQ :=
  .extendContext pChecked (.univForm pChecked one) rfl
private theorem contextChecked : CheckedContext limits context :=
  .extendContext qChecked (.typeOfMember (.var (A := U₀) qChecked rfl) zero) rfl
private theorem baseForm : Derivable limits (.isType context U₀ (.succ .zero)) :=
  .univForm contextChecked one
private theorem familyForm : Derivable limits (.isType (context.withTerm U₀) (.var 0) .zero) :=
  .typeOfMember (.var (A := U₀) (.extendContext contextChecked baseForm rfl) rfl) zero
private theorem sumForm : Derivable limits (.isType context sumType (.max (.succ .zero) .zero)) :=
  .sigmaForm baseForm familyForm maxBound
private theorem qType : Derivable limits (.hasType context (.var 1) U₀) :=
  .var (A := U₀) contextChecked rfl
private theorem qTerm : Derivable limits (.hasType context (.var 0) (.var 1)) :=
  .var (A := .var 0) contextChecked rfl
private theorem pairTyping : Derivable limits (.hasType context pairTerm sumType) :=
  .sigmaPair baseForm familyForm qType qTerm

example : Derivable limits (.hasType context (.fst pairTerm) U₀) := .sigmaFst pairTyping
example : Derivable limits (.hasType context (.snd pairTerm) (.fst pairTerm)) := .sigmaSnd pairTyping
example : Derivable limits (.convTerm context (.fst pairTerm) (.var 1) U₀) :=
  .sigmaFstBeta pairTyping qType
example : Derivable limits (.hasType context (.var 0) (.fst pairTerm)) :=
  Derivable.sigmaSndBetaRhs baseForm familyForm qType qTerm rfl rfl rfl
private theorem sndBeta : Derivable limits (.convTerm context (.snd pairTerm) (.var 0) (.fst pairTerm)) :=
  Derivable.sigmaPairSndBeta baseForm familyForm qType qTerm rfl rfl rfl

example : Derivable limits (.convTerm (context.withTerm U₀)
    (.snd (.pair (.var 2) (.var 1))) (.var 1) (.fst (.pair (.var 2) (.var 1)))) :=
  sndBeta.weakenTerm baseForm rfl

-- The third term is an actual replacement for p, rather than a renamed variable.
example : Derivable limits (.hasType context (.snd pairTerm) (.fst pairTerm)) := by
  have p : Derivable limits (.hasType (context.withTerm sumType) (.var 0) sumType) :=
    .var (A := sumType) (.extendContext contextChecked sumForm rfl) rfl
  exact (Derivable.sigmaSnd p).substTerm (CheckedTermSubst.single pairTyping rfl)

-- A bare variable checked against a bare variable type still comes from its
-- lookup. A second-projection conversion either retains that type or has a
-- first projection at its head.
private theorem varLookup {limits : UniverseLimits} {j : Judgment} (h : Derivable limits j) :
    match j with
    | .hasType Γ (.var i) (.var k) =>
      ∃ A, Γ.types[i]? = some (.id, A) ∧ A.renameTerm (fun j => j + (i + 1)) = .var k
    | _ => True := by
  induction h
  case var _ _ A _ lookup _ =>
    cases A <;> first | trivial | exact ⟨_, lookup, rfl⟩
  case transport _ a _ B _ _ _ target _ _ =>
    cases B <;> first | contradiction | cases a <;> trivial
  case sigmaSndConvert _ B _ b _ _ _ _ ih _ _ =>
    cases b <;> try trivial
    cases B with
    | var i => cases i <;> first | trivial | exact ih
    | _ => trivial
  case universeMember _ e _ _ _ _ | memberOfType _ e _ _ _ | memberLift _ e _ _ _ _ _ _ =>
    cases e <;> trivial
  case restrictIntro _ _ _ t _ _ _ _ _ _ _ _ | restrictIntroEq _ _ _ t _ _ _ _ _ _ _ _ =>
    cases t <;> trivial
  all_goals trivial

-- P and Q already inhabit U₀. Raising their classifiers cannot make q : Q
-- an inhabitant of the required fiber P.
example : ¬ Derivable limits (.hasType context (.var 0) (.var 2)) := by
  intro h
  obtain ⟨A, lookup, equation⟩ := varLookup h
  change some (Modality.id, Expr.var 0) = some (.id, A) at lookup
  cases lookup
  contradiction

#print axioms Derivable.sigmaSndBetaRhs
#print axioms Derivable.sigmaPairSndBeta
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms Derivable.no_univ_self
