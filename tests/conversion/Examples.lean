import RzkCore
import Semantics.Examples.HorizontalInterval

open RzkCore Semantics Semantics.ShapeContexts

private def limits : UniverseLimits := ⟨0, fun _ => 0, 4⟩
private theorem zero : limits.Allows .zero := ⟨trivial, by decide⟩
private theorem one : limits.Allows (.succ .zero) := ⟨trivial, by decide⟩
private def U₀ : Expr := .univ .zero
private def redex : Expr := .app (.lam .unitType .unitType) .unit

private theorem redexTyping {Γ : Context} (h : CheckedContext limits Γ) :
    Derivable limits (.hasType Γ redex U₀) := by
  have domain := Derivable.unitForm h zero
  have binder := Derivable.extendContext h domain rfl
  exact .piApp (.piLam domain (.univForm binder one) (.memberOfType (.unitForm binder zero)))
    (.unitIntro h zero)

private theorem betaCodes {Γ : Context} (h : CheckedContext limits Γ) :
    Derivable limits (.termEq Γ redex .unitType U₀) := by
  have domain := Derivable.unitForm h zero
  have binder := Derivable.extendContext h domain rfl
  exact .termEqStep (redexTyping h) (.memberOfType domain)
    (.piBeta domain (.univForm binder one) (.memberOfType (.unitForm binder zero)) (.unitIntro h zero) rfl)

private theorem betaTypes {Γ : Context} (h : CheckedContext limits Γ) :
    Derivable limits (.typeEq Γ redex .unitType .zero) :=
  .codeCongr (.typeOfMember (redexTyping h) zero) (.unitForm h zero) (betaCodes h) rfl rfl

private def empty : Context := ⟨[], [], []⟩
private theorem emptyChecked : CheckedContext limits empty := .boundedContext rfl .nil

-- Typing conversion is explicit in the raw core, so computation and
-- classification of a literal universe still have their earlier inversion rules.
example : Derivable limits (.hasType empty ((.unit : Expr).cast .unitType redex) redex) :=
  (.unitIntro emptyChecked zero : Derivable limits (.hasType empty .unit .unitType)).cast
    (betaTypes emptyChecked).typeSymm

-- In a changed telescope the variable is cast from the annotation at the
-- target to the annotation expected by the source derivation.
example : Derivable limits (.hasType (empty.withTerm redex)
    ((.var 0 : Expr).cast redex .unitType) .unitType) := by
  have source := Derivable.extendContext emptyChecked (.unitForm emptyChecked zero) rfl
  have localVar : Derivable limits (.hasType (empty.withTerm .unitType) (.var 0) .unitType) :=
    .var (A := .unitType) source rfl
  exact localVar.convertNewest rfl (betaTypes emptyChecked).typeSymm

-- The substitution lifts through a later declaration that depends on the
-- converted variable. Its new annotation has the two casts in the endpoints.
private def oldBinder := empty.withTerm .unitType
private def oldPath : Expr := .id .unitType (.var 0) (.var 0)
private def images :=
  TermSubst.replaceNewest ((.var 0 : Expr).cast redex .unitType)
private def newPath := oldPath.substTerm empty.cubes images

example : CheckedTermSubst limits (oldBinder.withTerm oldPath)
    ((empty.withTerm redex).withTerm newPath).types images.lift := by
  have source := Derivable.extendContext emptyChecked (.unitForm emptyChecked zero) rfl
  have u := Derivable.unitForm source zero
  have x : Derivable limits (.hasType oldBinder (.var 0) .unitType) :=
    .var (A := .unitType) source rfl
  have baseMap := CheckedTermSubst.convertNewest (betaTypes emptyChecked).typeSymm
  have path := Derivable.idForm u x x
  exact baseMap.liftTerm (path.substTerm baseMap) rfl

example : Derivable limits (.typeEq empty redex redex .zero) :=
  .typeTrans (betaTypes emptyChecked) (betaTypes emptyChecked).typeSymm

private def Γ : Context := ⟨[.interval, .interval], [], []⟩
private theorem checked : CheckedContext limits Γ := .boundedContext rfl .nil
private def left : Tope := .le (.var 0) (.var 1)
private def right : Tope := .le (.var 1) (.var 0)
private def forward := Expr.recOr left redex right .unitType
private def backward := Expr.recOr right .unitType left redex

private theorem swapped : Derivable limits (.termEq Γ forward backward U₀) := by
  have hφ := checked.assumeFace (φ := left) rfl
  have hψ := checked.assumeFace (φ := right) rfl
  exact .recOrSwap (.univForm checked one) (redexTyping hφ) (.memberOfType (.unitForm hψ zero))
    (betaCodes (hφ.assumeFace rfl)) (.leTotal (.var rfl) (.var rfl))

example : Derivable limits (.termEq Γ backward forward U₀) := swapped.termSymm

-- This cube substitution identifies the two distinct coordinates. Both
-- transformed guards now hold and the equality stays at exactly U₀.
private def duplicate : CubeSubst [.interval] Γ.cubes :=
  CubeSubst.single (Ξ := [.interval]) (.var (i := 0) rfl)

example : Derivable limits (.termEq (Γ.substCube duplicate)
    (forward.substCube duplicate) (backward.substCube duplicate) U₀) :=
  swapped.substCube duplicate

-- Instantiate a body containing a real ordinary variable at a non-variable
-- argument, then use the same invariant equality under a new face.
private def Γa := Γ.withTerm .unitType
private theorem checkedA : CheckedContext limits Γa :=
  .extendContext checked (.unitForm checked zero) rfl

private theorem localVar : Derivable limits (.hasType Γa (.var 0) .unitType) :=
  .var (A := .unitType) checkedA rfl

private theorem eta : Derivable limits (.termEq Γa (.var 0) .unit .unitType) :=
  .termEqStep localVar (.unitIntro checkedA zero) (.unitEta localVar)

example : Derivable limits (.termEq (Γ.withFace left) .unit .unit .unitType) :=
  (eta.substTerm (CheckedTermSubst.single (.unitIntro checked zero) rfl)).assumeFace (φ := left) rfl

example : Derivable limits (.termEq Γ
    (.app (.lam .unitType (.var 0)) .unit) (.app (.lam .unitType .unit) .unit) .unitType) := by
  have u := Derivable.unitForm checked zero
  have ub := Derivable.unitForm checkedA zero
  exact .appCongr (.lamCongr u ub eta) (.unitIntro checked zero)

example : Derivable limits (.typeEq Γa
    (.id .unitType (.var 0) .unit) (.id .unitType .unit .unit) .zero) := by
  have u := Derivable.unitForm checkedA zero
  have bind := Derivable.extendContext checkedA u rfl
  have v : Derivable limits (.hasType (Γa.withTerm .unitType) (.var 0) .unitType) :=
    .var (A := .unitType) bind rfl
  exact .familyTypeCongr u (.idForm (.unitForm bind zero) v (.unitIntro bind zero)) eta rfl rfl rfl

-- Invariant equality is required at identity endpoints and restriction boundaries.
example : Derivable limits (.typeEq empty
    (.id U₀ redex redex) (.id U₀ redex .unitType) (.succ .zero)) := by
  have x := redexTyping emptyChecked
  have u := Derivable.univForm emptyChecked one
  have y := Derivable.memberOfType (.unitForm emptyChecked zero)
  exact .idCongr (.idForm u x x) (.idForm u x y) (.typeEqRefl u rfl)
    (.termEqRefl x) (betaCodes emptyChecked) rfl rfl

private def branchCtx := empty.withFace .top

example : Derivable limits (.typeEq empty
    (.restrict U₀ .top redex) (.restrict U₀ .top .unitType) (.succ .zero)) := by
  have fb : CheckedContext limits branchCtx := emptyChecked.assumeFace (φ := .top) rfl
  have u := Derivable.univForm emptyChecked one
  exact .restrictCongr (.restrictForm u (redexTyping fb)) (.restrictForm u (.memberOfType (.unitForm fb zero)))
    (.typeEqRefl u rfl) ((betaCodes fb).assumeFace (φ := .top) rfl) .topIntro .topIntro rfl rfl

-- The same identity-shaped witness supports two directed judgments. The
-- target is part of the judgment carried to the certificate checker.
private def afterA := empty.withTerm U₀
private def context := afterA.withTerm (.var 0)
private def A : Expr := .var 1
private def a : Expr := .var 0
private def R := Expr.restrict A .top a
private def witness := Expr.lam R (.var 0)

private theorem afterAChecked : CheckedContext limits afterA :=
  .extendContext emptyChecked (.univForm emptyChecked one) rfl

private theorem contextChecked : CheckedContext limits context :=
  .extendContext afterAChecked (.typeOfMember (.var (A := U₀) afterAChecked rfl) zero) rfl

private theorem AForm : Derivable limits (.isType context A .zero) :=
  .typeOfMember (.var (A := U₀) contextChecked rfl) zero

private theorem aTyped : Derivable limits (.hasType context a A) :=
  .var (A := .var 0) contextChecked rfl

private theorem RForm : Derivable limits (.isType context R .zero) :=
  .restrictForm AForm (aTyped.assumeFace rfl)

example : Derivable limits (.subType context R R witness) := .subRefl RForm
example : Derivable limits (.subType context R A witness) := .restrictForget RForm

example : Derivable limits (.hasType context ((.var 0 : Expr).cast A A) A) :=
  aTyped.cast (.typeEqRefl AForm rfl)

-- Both endpoints of the attempted comparison in all-equal are well
-- typed at U₀. The first comparison is therefore a conversion question.
example : Derivable limits (.isType context (.id U₀ R R) (.succ .zero)) ∧
    Derivable limits (.isType context (.id U₀ R A) (.succ .zero)) := by
  have u := Derivable.univForm contextChecked one
  have r := Derivable.memberOfType RForm
  exact ⟨.idForm u r r, .idForm u r (.memberOfType AForm)⟩

-- The two shape functions in the upstream equal-ext-types control agree
-- inside their common shape guard. Their restriction faces differ in syntax.
private def shapeFace : Tope := .eq (.var 0) .zero
private def guarded := context.withCubeGuard .interval shapeFace
private def extLeft : Expr := .shapePi .interval shapeFace (.restrict A shapeFace a)
private def extRight : Expr := .shapePi .interval shapeFace (.restrict A .top a)

private theorem equalExtTypes : Derivable limits (.typeEq context extLeft extRight .zero) := by
  let w := CubeSubst.weaken .interval context.cubes
  have dom : Derivable limits (.isType guarded A .zero) :=
    (AForm.substCube w).assumeFace (φ := shapeFace) rfl
  have value : Derivable limits (.hasType guarded a A) :=
    (aTyped.substCube w).assumeFace (φ := shapeFace) rfl
  have leftType := Derivable.restrictForm dom (value.assumeFace (φ := shapeFace) rfl)
  have rightType := Derivable.restrictForm dom (value.assumeFace (φ := .top) rfl)
  have guardedEquality := Derivable.restrictCongr leftType rightType (.typeEqRefl dom rfl)
    (.termEqRefl ((value.assumeFace (φ := shapeFace) rfl).assumeFace (φ := .top) rfl)) .topIntro
    (.assume (by simp [Context.withFace, guarded, Context.withCubeGuard])) rfl rfl
  exact .shapeCongr (.shapeForm contextChecked leftType) (.shapeForm contextChecked rightType) guardedEquality

example : Derivable limits (.termEq context extLeft extRight U₀) := .typeEqCodes equalExtTypes

-- U₀ is an available classifier at height one. Comparing terms there
-- requires typed endpoints and consumes no additional universe level.
private def oneLevel : UniverseLimits := ⟨0, fun _ => 0, 1⟩

example : Derivable oneLevel (.typeEq (empty.withFace .bot) .unitType (.sigma .unitType .unitType) .zero) := by
  let bottom := empty.withFace .bot
  have bound : oneLevel.Allows .zero := ⟨trivial, by decide⟩
  have h : CheckedContext oneLevel bottom := .boundedContext rfl .nil
  have first := Derivable.unitForm h bound
  have under := Derivable.extendContext h first rfl
  have summed := Derivable.sigmaForm first (.unitForm under bound) ⟨⟨trivial, trivial⟩, by decide⟩
  have second := summed.typeLift bound (by decide)
  have a := Derivable.memberOfType first
  have b := Derivable.memberOfType second
  exact .codeCongr first second
    (.termEqStep a b (.termEqOfBot a b (.assume (List.mem_cons_self ..)))) rfl rfl

-- A contradictory face admits invariant equality between the two universe
-- codes at a common high universe. The transport uses an explicit cast.
private def impossible : Context := empty.withFace .bot
private theorem impossibleChecked : CheckedContext limits impossible := emptyChecked.assumeFace rfl
private def level₂ : Level := .succ (.succ .zero)

private theorem level₁vs₀ : Derivable limits (.typeEq impossible
    (.univ (.succ .zero)) U₀ level₂) := by
  have high : limits.Allows level₂ := ⟨trivial, by decide⟩
  have a := Derivable.univForm impossibleChecked high
  have b := (Derivable.univForm impossibleChecked one).typeLift high (by decide)
  have a' := Derivable.memberOfType a
  have b' := Derivable.memberOfType b
  exact .codeCongr a b
    (.termEqStep a' b'
      (.termEqOfBot a' b' (.assume (List.mem_cons_self ..)))) rfl rfl

example : Derivable limits (.hasType impossible (U₀.cast (.univ (.succ .zero)) U₀) U₀) :=
  (Derivable.memberOfType (.univForm impossibleChecked one)).cast level₁vs₀

example : ¬ Derivable limits (.hasType impossible U₀ U₀) := Derivable.no_univ_self

#print axioms Derivable.typeEqFormed
#print axioms Derivable.termEqTyped
#print axioms Derivable.cast
#print axioms CheckedTermSubst.convertNewest
#print axioms Derivable.convertNewest
#print axioms Derivable.recOrSwap
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms Derivable.no_univ_self
