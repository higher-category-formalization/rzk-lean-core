import RzkCore.PathConstructors
import RzkCore.ConversionCertificate

open RzkCore RzkCore.PathData

namespace PathTests

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def env : PointData.Environment limits := ⟨[], []⟩
private def origin (n : String) : DeclarationId :=
  ⟨"local", "test", "tests/paths/positive.rzk", [], n⟩

private def base : Term := .app (.point 0) .nil
private def circle : Signature :=
  ⟨⟨origin "circle", 0, false, [⟨"base", [], ⟨[], none⟩⟩]⟩, [], "loop", [],
    origin "circle", [], 1, base, base⟩
private def loop : Equation :=
  ⟨"compute-rec-circle-loop",
    ⟨.recursion, .zero, base, base, .method 0 .nil, none, .method 0 .nil⟩, .ap,
    ⟨"loop", .nil⟩, "loop", .nil⟩

example : verify env circle [.compute .recursion loop] = true := rfl
example : verify env circle [.compute .recursion loop, .compute .recursion loop] = false := rfl
example : verify env circle [.reducePath .recursion] = false := rfl
example : verify env circle [.compute .recursion {loop with action := .apd}] = false := rfl
example : check env {circle with dimension := 2} = false := rfl
example : check env {circle with fields := [.higher]} = false := rfl
example : check env {circle with carrier := origin "unrelated"} = false := rfl
example : check env {circle with right := .app (.point 1) .nil} = false := rfl
example : check env {circle with path := "rec-circle"} = false := rfl
example : check (L := {limits with height := 1}) ⟨[], []⟩ circle = false := rfl

private def indexed :=
  {circle with data := {circle.data with
    indexed := true
    points := [⟨"base", [], ⟨[], some .zero⟩⟩]}}
example : (PointData.check limits indexed.data []).isSome = true := rfl
example : check env indexed = false := rfl

private def call (h : Head) (t : Term) := Term.app h (.cons t .nil)
private def f := call (.map 0) (.var 0)
private def g := call (.map 1) (.var 0)
private def push : Signature :=
  ⟨⟨origin "pushout", 3, false,
    [⟨"inl", [.element 1], ⟨[0,1,2], none⟩⟩, ⟨"inr", [.element 2], ⟨[0,1,2], none⟩⟩]⟩,
    [⟨0,1⟩, ⟨0,2⟩], "glue", [.param 0], origin "pushout", [0,1,2,3,4], 1,
    call (.point 0) f, call (.point 1) g⟩
private def glue : Call := ⟨"glue", .cons (.var 0) .nil⟩
private def methodGlue : MethodType :=
  ⟨.induction, .zero, push.left, push.right, .method 0 (.plain f .nil), some glue,
    .method 1 (.plain g .nil)⟩
private def lawGlue : Equation :=
  ⟨"compute-ind-pushout-glue", methodGlue, .apd, glue, "glue", .plain (.var 0) .nil⟩

example : verify env push [.eliminate .induction methodGlue, .compute .induction lawGlue] =
    true := rfl
example : verify env push [.eliminate .induction {methodGlue with transport := none}] = false := rfl
example : verify env push [.eliminate .induction
    {methodGlue with transport := some ⟨"other", glue.args⟩}] = false := rfl
example : verify env push [.eliminate .induction
    {methodGlue with level := .succ .zero}] = false := rfl
example : verify env push [.eliminate .induction {methodGlue with
    start := push.right, finish := push.left, lhs := methodGlue.rhs, rhs := methodGlue.lhs}] =
    false := rfl
example : verify env push [.compute .induction {lawGlue with supplied := .nil}] = false := rfl
example : check env {push with params := [0,1,2,4,3]} = false := rfl
example : check env {push with right := call (.point 1) f} = false := rfl
example : check env {push with left := call (.point 0) (call (.map 2) (.var 0))} = false := rfl
example : check env {push with left := call (.point 0) (.var 1)} = false := rfl
example : check env {push with right := g} = false := rfl

private def trunc : Signature :=
  ⟨⟨origin "trunc", 1, false, [⟨"inc", [.element 0], ⟨[0], none⟩⟩]⟩,
    [], "squash", [.self, .self], origin "trunc", [0], 1, .var 0, .var 1⟩
private theorem truncOK : Checked env trunc := check_sound rfl
example : (equation (generic trunc) .recursion).supplied =
    .child (.var 0) (.ih 0) (.child (.var 1) (.ih 1) .nil) := rfl

private def σ : Nat → Term := fun i => call (.point 0) (.var (1-i))
private theorem sub : Substitution trunc [.param 0, .param 0] trunc.fields σ := by
  intro i b hi
  rcases i with _|_|i
  · cases hi
    exact infer_sound rfl
  · cases hi
    exact infer_sound rfl
  · simp [trunc] at hi

example : ((equation (generic trunc) .induction).subst trunc σ).relation.lhs =
    .method 0 (.plain (.var 1) .nil) := rfl
example : (equation (generic trunc) .induction).subst trunc σ =
    equation ((generic trunc).pull sub) .induction :=
  equation_subst truncOK _ sub _

private def nested : Signature :=
  { circle with
    data := {circle.data with points := circle.data.points ++
        [⟨"next", [.child ⟨[], none⟩], ⟨[], none⟩⟩]}
    fields := [.self]
    left := call (.point 1) (.var 0) }

example : check env nested = true := rfl
example : (method (generic nested) .induction).lhs = .method 1 (.child (.var 0) (.ih 0) .nil) := rfl
private def before : PointData.Environment limits :=
  (env.install circle.data []).getD env
example : check before push = true := rfl
example : check before {push with path := "base"} = false := rfl

-- Unfold both Js independently for a free motive C, checking lifting
-- under the outer endpoint/path and the inner endpoint/path/function.
example : Kernel.motive .apd (.var 3) (.var 2) (.var 1) (.var 0) =
    .id (.app (.var 4) (.var 1))
      (.app (.idElim (.var 5) (.var 2)
          (.pi (.app (.var 6) (.var 4)) (.app (.var 7) (.var 2)))
          (.lam (.app (.var 4) (.var 2)) (.var 0))
          (.var 1) (.var 0)) (.app (.var 3) (.var 2))) (.app (.var 3) (.var 1)) := rfl

private def idU : Expr := .lam .unitType (.var 0)
private def P : Expr := .id .unitType .unit .unit
private def Q : Expr := .id .unitType (.app idU .unit) (.app idU .unit)
private def empty : Context := ⟨[], [], []⟩
private def G := (empty.withTerm P).withTerm P
private def names : Kernel.Names :=
  ⟨.unitType, .unitType, idU, .var, fun _ => .unit, fun _ => .unit, .var 1, .var 0⟩

variable {L : UniverseLimits}
private theorem applyId (small : L.Allows .zero) {D : Context} {u} (h : Derivable L (.hasType D u .unitType)) :
    Derivable L (.hasType D (.app idU u) .unitType) := by
  have a := Derivable.unitForm h.checkedContext small
  have d := Derivable.extendContext h.checkedContext a rfl
  exact .piApp (B := .unitType)
    (.piLam a (.unitForm d small) (.var (A := .unitType) d rfl)) h

private theorem ctx (small : L.Allows .zero) : CheckedContext L G := by
  have h : CheckedContext L empty := .boundedContext rfl .nil
  have t := Derivable.unitIntro h small
  have d := Derivable.extendContext h (.idForm (.unitForm h small) t t) rfl
  have a := Derivable.unitIntro d small
  exact .extendContext d (.idForm (.unitForm d small) a a) rfl

-- Both the constructor and the method are free paths in the context.
-- Neither reduces to refl. There is no assumption identifying them.
private theorem instantiated (small : L.Allows .zero) : (Kernel.realize names loop).Premises L G := by
  have ctx := ctx small
  have a := Derivable.unitForm ctx small
  have t := Derivable.unitIntro ctx small
  have d := Derivable.extendContext (.extendContext ctx a rfl) (Derivable.idPathBinder a t rfl) rfl
  have y : Derivable L (.hasType (G.withPath .unitType .unit) (.var 1) .unitType) :=
    .var (A := .unitType) d rfl
  have ext := Derivable.extendContext ctx a rfl
  have beta : Derivable L (.termEq G (.app idU .unit) .unit .unitType) :=
    .termEqStep (applyId small t) t (.piBeta (body := .var 0) a (.unitForm ext small)
      (.var (A := .unitType) ext rfl) t rfl)
  have eq := Derivable.idCongr (.idForm a t t) (.idForm a (applyId small t) (applyId small t))
    (.typeEqRefl a rfl) (.termSymm beta) (.termSymm beta) rfl rfl
  exact ⟨a, t, t, .var (A := P) ctx rfl,
    .idForm (.unitForm d small) (applyId small (.unitIntro d small)) (applyId small y),
    .idRefl a (applyId small t), .var (A := P) ctx rfl, eq, rfl, rfl, rfl, rfl⟩

private theorem lo : limits.Allows .zero := ⟨trivial, by decide⟩

example : Derivable limits (.isType G
    (.id Q (.idElim .unitType .unit (.id .unitType (.app idU .unit) (.app idU (.var 1)))
      (.refl (.app idU .unit)) .unit (.var 1)) (.var 0)) .zero) :=
  (Kernel.generated (env := env) (s := circle) (rs := [.compute .recursion loop])
    (m := .recursion) (e := loop) rfl (.head _) names (instantiated lo)).2

private def actual := Kernel.realize names loop
private def onRefl := {actual with p := Expr.refl .unit}

private structure Leaf (l : UniverseLimits) where
  goal : Judgment
  valid : Derivable l goal

private def checker : ConversionPremiseChecker Nat where
  check l _ goal n := do
    if h : l.checkLevel .zero = true then
      let w := instantiated (UniverseLimits.checkLevel_sound h)
      let leaves : List (Leaf l) := [⟨_, w.carrier⟩, ⟨_, w.start⟩,
        ⟨_, Derivable.idPathBinder w.carrier w.start w.domainScope⟩, ⟨_, w.motive⟩, ⟨_, w.refl⟩]
      let leaf ← leaves[n]?
      if e : leaf.goal = goal then return .closed (e ▸ leaf.valid)
      else none
    else none

private def trace : ConversionTrace Nat :=
  .step G (.idBeta .unitType .unit actual.family actual.base .zero .zero)
    (.ofList [.premise 0, .premise 1, .premise 2, .premise 3, .premise 4])

private def replay := conversionCertifyingChecker checker limits

-- The very same J trace computes at refl. Neither changing just the
-- constructor nor requesting reduction to the path method is valid.
example : replay.verify (.termEq G onRefl.acted actual.base Q) trace = true := rfl
example : replay.verify (.termEq G actual.acted actual.base Q) trace = false := rfl
example : replay.verify (.termEq G actual.acted actual.witness Q) trace = false := rfl

#print axioms instantiated
end PathTests

#print axioms RzkCore.PathData.infer_sound
#print axioms RzkCore.PathData.checkArgs_sound
#print axioms RzkCore.PathData.Typed.subst
#print axioms RzkCore.PathData.Supplied.subst
#print axioms RzkCore.PathData.check_sound
#print axioms RzkCore.PathData.Checked.levels
#print axioms RzkCore.PathData.endpoints
#print axioms RzkCore.PathData.Term.comp
#print axioms RzkCore.PathData.Args.comp
#print axioms RzkCore.PathData.image_typed
#print axioms RzkCore.PathData.augment_typed
#print axioms RzkCore.PathData.image_subst
#print axioms RzkCore.PathData.augment_subst
#print axioms RzkCore.PathData.variables_typed
#print axioms RzkCore.PathData.Instance.supplied
#print axioms RzkCore.PathData.method_typed
#print axioms RzkCore.PathData.equation_typed
#print axioms RzkCore.PathData.method_subst
#print axioms RzkCore.PathData.equation_subst
#print axioms RzkCore.PathData.verify_sound
#print axioms RzkCore.PathData.Kernel.Inputs.law_formed
#print axioms RzkCore.PathData.Kernel.Inputs.law_subst
#print axioms RzkCore.PathData.Kernel.Inputs.law_cube
#print axioms RzkCore.PathData.Kernel.generated
#print axioms RzkCore.verifyTopeCert_sound
