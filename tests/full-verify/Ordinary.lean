import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace OrdinaryReplayTests

private def Γ : Context := ⟨[], [], []⟩
private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def base := Proof.node (.core .base)
private def U := Proof.node .unitType [base]
private def u := Proof.node .unit [base]
private def T := Expr.unitType
private def t := Expr.unit
private def term := Judgment.hasType Γ t T
private def idc := Expr.lam T (.var 0)
private def ty := Judgment.isType Γ T .zero
private def conversion (r : ConversionRule) (xs : List Proof) :=
  Proof.node (.core (.conversion r)) xs

-- Failed universe membership at the same level as the universe.
private def u0 := Expr.univ .zero
private def form := Proof.node (.core (.universe .zero)) [base]
private def inhabit (l : Level) := Proof.node (.core (.encode u0 l)) [form]
example : check (.hasType Γ u0 (.univ (.succ .zero))) (inhabit (.succ .zero)) = true := rfl
example : check (.hasType Γ u0 u0) (inhabit .zero) = false := rfl
example : (checker {L with height := 1}).verify (.isType Γ u0 (.succ .zero)) form = false := rfl
example : (checker {L with height := 0}).verify term u = false := rfl

-- The domain and witness are checked separately from the codomain.
private def cast (s : Proof) := Proof.node (.coerce T T idc t .zero) [s, U, u]
private def castGoal := Judgment.hasType Γ (.coerce idc T t) T
private def sub := Proof.node (.subRefl T .zero) [U]
private def eqT := conversion (.typeRefl T .zero) [U]
example : check castGoal (cast sub) = true := rfl
example : check castGoal (cast (.node (.subConv T T .zero) [eqT])) = true := rfl
example : check castGoal (cast eqT) = false := rfl
example : check term (cast sub) = false := rfl
example : check castGoal (.node (.coerce T T idc t .zero) [sub, u, U]) = false := rfl

-- Let substitution and the two raw comparison families.
private def ext := Proof.node (.core (.extend T .zero)) [base, U]
private def var0 := Proof.node (.core (.var 0 T)) [ext]
private def W := Proof.node .unitType [ext]
private def letId := Rule.letTerm T T (.var 0) t .zero .zero
example : check term (.node letId [U, W, var0, u]) = true := rfl
example : check term (.node letId [U, U, var0, u]) = false := rfl
private def eqRaw := Proof.node (.convTerm t T) [u]
private def eqFamily := Proof.node (.familyCongr T T t t .zero .zero) [U, W, u, u, eqRaw]
example : check (.convType Γ T T) eqFamily = true := rfl
example : check term (.node (.sndConvert T t t .zero) [u, U, eqFamily]) = true := rfl
private def piTy := Proof.node (.core (.pi T T .zero .zero .zero)) [U, W]
private def funEq := Proof.node (.piCongr T T T T .zero .zero .zero)
  [U, piTy, piTy, .node (.convType T .zero) [U], .node (.convType T .zero) [W]]
example : check (.convType Γ (.pi T T) (.pi T T)) funEq = true := rfl
example : check (.typeEq Γ (.pi T T) (.pi T T) .zero)
    (conversion (.typeStep (.pi T T) (.pi T T) .zero) [piTy, piTy, funEq]) = true := rfl

-- In a nonconstant fiber, refl t must be transported from Id T t t
-- before the second projection computes at Id T (fst p) (fst p).
private def B := Expr.id T (.var 0) (.var 0)
private def b := Expr.refl t
private def p := Expr.pair t b
private def x := Expr.fst p
private def fiber := Expr.id T x x
private def family := Proof.node (.core (.id T (.var 0) (.var 0) .zero)) [W, var0, var0]
private def second := Proof.node (.core (.refl T t .zero)) [U, u]
private def pair := Proof.node (.core (.pair T B t b .zero .zero)) [U, family, u, second]
private def first := Proof.node (.core (.fst T B p)) [pair]
private def formed := Proof.node (.core (.id T x x .zero)) [U, first, first]
private def beta := Proof.node (.fstBeta T B t b) [pair, u]
private def changeFiber (e : Proof) :=
  Proof.node (.familyCongr T B x t .zero .zero) [U, family, first, u, e]
private def moved (e : Proof) := Proof.node (.sndConvert B t b .zero) [second, formed, changeFiber e]
private def projection (z : Proof) := conversion (.sigmaSndBeta T B t b) [pair, z]
private def computes := Judgment.termEq Γ (.snd p) b fiber
#guard check (.convTerm Γ x t T) beta
#guard check computes (projection (moved beta))
#guard !check computes (projection second)
#guard !check computes (projection (moved (conversion (.sigmaFstBeta T B t b) [pair, u])))

private def absurd := Proof.node (.recBot T .zero (.assume 0)) [U]
example : check (.hasType (Γ.withFace .bot) .recBot T) absurd = true := rfl
example : check (.hasType (Γ.withFace .top) .recBot T) absurd = false := rfl

-- Valid one-way forgetting is not a type equality, even at an inhabited face.
private def R := Expr.restrict T .top t
private def rt := Proof.node (.core (.restrict T .top t .zero)) [U, u]
private def f := Proof.node (.forget T .top t .zero) [rt]
example : check (.subType Γ R T (.lam R (.var 0))) f = true := rfl
private def ur := Proof.node (.core (.restrictIntro T .top t t .zero))
  [rt, u, conversion (.termRefl t T) [u]]
private def ir := Proof.node (.core (.id R t t .zero)) [rt, ur, ur]
private def it := Proof.node (.core (.id T t t .zero)) [U, u, u]
private def eR := conversion (.termRefl t R) [ur]
private def endpoints (B : Expr) (formed eq : Proof) := conversion (.idCongr R B t t t t .zero)
  [ir, formed, eq, eR, eR]
private def cmp (B : Expr) := Judgment.typeEq Γ (.id R t t) (.id B t t) .zero
#guard check (cmp R) (endpoints R ir (conversion (.typeRefl R .zero) [rt]))
#guard check (.isType Γ (.id T t t) .zero) it
#guard check (.termEq Γ t t R) eR
#guard !check (cmp T) (endpoints T it f)

private def decl (name : String) (j : Judgment) (vals : List Nat := []) : DeclarationInstance :=
  ⟨⟨"test", "pinned", "module", [], name⟩, [], ⟨vals.length, [], [], []⟩, ⟨vals, 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def one := decl "one" term
private def two := decl "two" ty
private def three := decl "three" (.hasType Γ t R)
private def four := decl "four" (.hasType Γ t R)
private def boundary := decl "boundary" (.hasType (Γ.withFace .top) t T)
private def intro (b : Proof) := Proof.node (.core (.restrictIntro T .top t t .zero))
  [.node (.core (.restrict T .top t .zero)) [ref two, u], ref one,
    conversion (.termRefl t T) [b]]
private def history := [submit one u, submit two U, submit boundary u,
  submit three (intro (ref boundary)), submit four (ref three)]
#guard (run [] history).map (fun ds => ds.map (fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
    some [([useOf three], []), ([useOf two, useOf one], [useOf boundary]),
      ([], []), ([], []), ([], [])]
#guard (run [] history).map (fun ds => ds.map (·.dependencyClosure)) =
    some [[three.key, two.key, one.key, boundary.key], [two.key, one.key, boundary.key],
      [], [], []]
example : run [] [submit one u, submit two U, submit three (intro (ref one))] = none := rfl
example : run [] [submit four (ref three), submit three (ref four)] = none := rfl
example : run [] [submit one u, ⟨four, none⟩] = none := rfl

private def valued := decl "v" term [0]
example : (run [] [submit valued u, submit (decl "w" term [0]) (ref valued)]).isSome = true := rfl
example : run [] [submit valued u, submit (decl "w" term [1]) (ref valued)] = none := rfl
private def hyp : ExternalAssumption := ⟨.sectionParameter, useOf boundary⟩
private def assuming := [submit one u, submit two U,
  submit three (intro (.ref (.external hyp))), submit four (ref three)]
example : run [] assuming = none := rfl
example : (run [hyp] assuming).map (List.map (·.reportedAssumptions)) =
    some [[hyp], [hyp], [], []] := by decide +kernel
example : check hyp.use.expected (.ref (.external hyp)) = false := rfl

-- Non-identity refinements change the faces while keeping the original
-- comparison as the exact (possibly imported) premise.
private def liftedType := Proof.node (.refineType [] T T .zero []) [eqT]
#guard check (.typeEq (Γ.withFace .top) T T .zero) liftedType
#guard !check (.typeEq (Γ.withFace .top) T T .zero)
  (.node (.refineType [.bot] T T .zero [.assume 0]) [eqT])
private def underTop := decl "source" (.termEq (Γ.withFace .top) t t T)
private def underBoth := decl "target" (.termEq ((Γ.withFace .top).withFace .bot) t t T)
private def liftTerm (es : List TopeCert) :=
  run [] [submit underTop (conversion (.termRefl t T) [u]),
    submit underBoth (.node (.refineTerm [.top] t t T es) [ref underTop])]
#guard (liftTerm [.assume 1]).map (List.map (·.footprint.conversionDeps.declarations)) =
  some [[useOf underTop], []]
#guard (liftTerm [.assume 0]).isNone
#guard (liftTerm []).isNone

-- Named schema bindings are reported even when the resolved judgment has
-- an independent closed proof. Extra or missing references fail.
private def applied : DeclarationInstance :=
  {decl "app" term with
    schemaBindings := [⟨one.source, .term⟩]
    signature := ⟨0, [], [], [.term]⟩
    instanceData := ⟨[], 2, [.decl 0], term⟩}
private def app (refs : List CertificateReference) :=
  run [] [submit one u, ⟨applied, some ⟨u, refs⟩⟩]
#guard (app [.earlier (useOf one)]).map (List.map (·.dependencyClosure)) = some [[one.key], []]
#guard (app []).isNone
#guard (app [.earlier (useOf one), .earlier (useOf one)]).isNone
#guard (app [.earlier (useOf two)]).isNone

#print axioms Rule.plan
#print axioms replay
#print axioms checker
#print axioms verifier
#print axioms project
#print axioms run_sound
#print axioms closed_sound

end OrdinaryReplayTests
