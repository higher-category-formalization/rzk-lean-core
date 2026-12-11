import RzkCore.DependentPi

open RzkCore

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def emptyContext : Context := ⟨[], [], []⟩
private def U₀ : Expr := .univ .zero
private def afterA : Context := emptyContext.withTerm U₀
private def afterX : Context := afterA.withTerm U₀
private def afterx : Context := afterX.withTerm (.var 0)
private def polyIdentity : Expr := .pi U₀ (.pi (.var 0) (.var 1))
private def afterF : Context := afterA.withTerm polyIdentity
private def evaluationContext : Context := afterF.withTerm (.var 1)

private theorem one : limits.Allows (.succ .zero) := ⟨trivial, by decide⟩
private theorem zero : limits.Allows .zero := ⟨trivial, by decide⟩
private theorem smallProduct : limits.Allows (.max .zero .zero) := ⟨⟨trivial, trivial⟩, by decide⟩
private theorem largeProduct : limits.Allows (.max (.succ .zero) (.max .zero .zero)) :=
  ⟨⟨trivial, trivial, trivial⟩, by decide⟩

private theorem emptyChecked : CheckedContext limits emptyContext := .boundedContext rfl .nil
private theorem aChecked : CheckedContext limits afterA :=
  .extendContext emptyChecked (.univForm emptyChecked one) rfl
private theorem universeInA : Derivable limits (.isType afterA U₀ (.succ .zero)) :=
  .univForm aChecked one
private theorem xTypeChecked : CheckedContext limits afterX :=
  .extendContext aChecked universeInA rfl
private theorem Xform : Derivable limits (.isType afterX (.var 0) .zero) :=
  .typeOfMember (.var (A := U₀) xTypeChecked rfl) zero
private theorem xChecked : CheckedContext limits afterx := .extendContext xTypeChecked Xform rfl
private theorem XformUnder : Derivable limits (.isType afterx (.var 1) .zero) :=
  .typeOfMember (.var (A := U₀) xChecked rfl) zero
private theorem xTerm : Derivable limits (.hasType afterx (.var 0) (.var 1)) :=
  .var (A := .var 0) xChecked rfl
private theorem fiberForm : Derivable limits (.isType afterX (.pi (.var 0) (.var 1)) (.max .zero .zero)) :=
  .piForm Xform XformUnder smallProduct
private theorem identityForm :
    Derivable limits (.isType afterA polyIdentity (.max (.succ .zero) (.max .zero .zero))) :=
  .piForm universeInA fiberForm largeProduct
private theorem fChecked : CheckedContext limits afterF := .extendContext aChecked identityForm rfl
private theorem AformUnderF : Derivable limits (.isType afterF (.var 1) .zero) :=
  .typeOfMember (.var (A := U₀) fChecked rfl) zero
private theorem evalChecked : CheckedContext limits evaluationContext :=
  .extendContext fChecked AformUnderF rfl

-- The application f A produces a function whose domain is the older A,
-- which genuinely occurs in the result type under its remaining binder.
private theorem evaluation : Derivable limits
    (.hasType evaluationContext (.app (.app (.var 1) (.var 2)) (.var 0)) (.var 2)) := by
  have f : Derivable limits (.hasType evaluationContext (.var 1) polyIdentity) :=
    .var (A := polyIdentity) evalChecked rfl
  have A : Derivable limits (.hasType evaluationContext (.var 2) U₀) :=
    .var (A := U₀) evalChecked rfl
  have a : Derivable limits (.hasType evaluationContext (.var 0) (.var 2)) :=
    .var (A := .var 1) evalChecked rfl
  exact .piApp (.piApp f A) a

example : Derivable limits
    (.hasType (evaluationContext.withTerm U₀) (.app (.app (.var 2) (.var 3)) (.var 1)) (.var 3)) :=
  evaluation.weakenTerm (.univForm evalChecked one) rfl

private theorem olderType : Derivable limits (.hasType afterA (.var 0) U₀) :=
  .var (A := U₀) aChecked rfl
private theorem identityBody : Derivable limits
    (.hasType afterX (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1))) :=
  .piLam Xform XformUnder xTerm

example : Derivable limits
    (.convTerm afterA (.app (.lam U₀ (.lam (.var 0) (.var 0))) (.var 0))
      (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1))) :=
  .piBeta universeInA fiberForm identityBody olderType rfl

example : Derivable limits
    (.hasType afterA (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1))) :=
  Derivable.piBetaRhs identityBody olderType rfl

private def codeApplication : Expr := .app (.lam U₀ (.var 0)) (.var 0)

private theorem codeApplicationTyped : Derivable limits (.hasType afterA codeApplication U₀) :=
  .piApp (.piLam universeInA (.univForm xTypeChecked one)
    (.var (A := U₀) xTypeChecked rfl)) olderType

-- Substitution also accepts a computed type code in place of the bound X.
example : Derivable limits
    (.hasType afterA (.lam codeApplication (.var 0)) (.pi codeApplication (codeApplication.renameTerm Nat.succ))) :=
  Derivable.piBetaRhs identityBody codeApplicationTyped rfl

example : Derivable limits (.convType afterA polyIdentity polyIdentity) :=
  .piCongr universeInA identityForm identityForm
    (.typeRefl universeInA rfl) (.typeRefl fiberForm rfl)

example : ¬ Derivable limits (.convType afterA polyIdentity (.pi U₀ (.var 2))) := by
  intro h
  have hs := h.conversionScope.2
  change false = true at hs
  contradiction

example : ¬ Derivable limits
    (.isType ⟨[], [], [(.id, .var 0)]⟩ (.univ .zero) (.succ .zero)) := by
  intro h
  have hs := h.checkedContext.checkScope
  change false = true at hs
  contradiction

#print axioms Derivable.renameTerms
#print axioms Derivable.substTerm
#print axioms Derivable.piBetaRhs
#print axioms Derivable.conversionScope
#print axioms Derivable.no_univ_self
