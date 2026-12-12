import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace ShapeVarianceTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs

-- Older coordinates i,k with k = 1. The new coordinate j is
-- compared with i, so both old indices must shift underneath j.
private def given := Tope.eq (.var 1) .one
private def old := Tope.eq (.var 2) .one
private def le := Tope.le (.var 0) (.var 1)
private def ge := Tope.le (.var 1) (.var 0)
private def narrow := Tope.conj le ge
private def edge := Tope.eq (.var 0) (.var 1)
private def domain := Tope.conj le old
private def inclusion := TopeCert.conjIntro (.conjElimL ge (.assume 0)) (.assume 1)
private def U := Expr.univ .zero
private def Γ : Context := ⟨[.interval, .interval], [given], [(.id, .var 0), (.id, U)]⟩
private def form (c : Proof) (n : Nat) :=
  core (.decode (.var n) .zero) [core (.var n U) [c]]
private def ctx :=
  let b := core .base
  let d := core (.extend U (.succ .zero)) [b, core (.universe .zero) [b]]
  core (.extend (.var 0) .zero) [d, form d 0]
private def R := Expr.restrict (.var 1) edge (.var 0)
private def source (φ : Tope) := Expr.shapePi .interval φ R
private def hR := core (.restrict (.var 1) edge (.var 0) .zero)
  [form ctx 1, core (.var 0 (.var 0)) [ctx]]
private def ext (φ : Tope) := core (.extend (source φ) .zero)
  [ctx, core (.shapePi .interval φ R .zero) [ctx, hR]]
private def f := Expr.var 0
private def A := Expr.var 2
private def a := Expr.var 1
private def lifted := Expr.restrict A edge a
private def actual (φ : Tope) := Expr.shapePi .interval φ lifted
private def hf (φ : Tope) := core (.var 0 (source φ)) [ext φ]
-- The annotation of f in the context under j must itself shift.
private def under (φ : Tope) :=
  let σ := (CubeSubst.weaken .interval Γ.cubes).lift .interval
  let reindexed := φ.subst σ
  let family := Expr.restrict (.var 1) (edge.subst σ) (.var 0)
  let formation := core (.restrict (.var 1) (edge.subst σ) (.var 0) .zero)
    [form ctx 1, core (.var 0 (.var 0)) [ctx]]
  core (.extend (.shapePi .interval reindexed family) .zero)
    [ctx, core (.shapePi .interval reindexed family .zero) [ctx, formation]]
private def ha (φ : Tope) := core (.var 1 (.var 0)) [under φ]
private def hA (φ : Tope) := form (under φ) 2
private def ty (ψ : Tope) := Expr.shapePi .interval ψ A
private def app := Expr.shapeApp f (.var 0)
private def goal (φ ψ : Tope) :=
  Judgment.hasType (Γ.withTerm (source φ)) (.shapeLam .interval ψ (app.cast lifted A)) (ty ψ)
private def request (φ ψ : Tope) (cert : TopeCert) (cs : List Proof) :=
  Proof.node (.adapt f (actual φ) (ty ψ) (.shape .zero cert (.forget .zero))) cs
private def children (φ : Tope) := [hf φ, hA φ, hA φ, ha φ]

#guard check (.hasType (Γ.withTerm (source domain)) f (actual domain)) (hf domain)
#guard check (goal domain narrow) (request domain narrow inclusion (children domain))
#guard !check (goal domain narrow) (request domain narrow
  (.conjIntro (.conjElimL ge (.assume 0)) (.assume 0)) (children domain))
#guard !check (goal domain narrow) (request domain narrow inclusion [hf domain, hA domain, hA domain])
#guard check (goal narrow narrow) (request narrow narrow (.assume 0) (children narrow))
#guard !check (goal narrow domain) (request narrow domain (.assume 0) (children narrow))

-- Preserve the dependent family exactly, including the older i.
private def atFace (φ : Tope) := Expr.shapePi .interval narrow (.restrict A φ a)
private def same (φ : Tope) :=
  let h := core (.restrict A φ a .zero) [hA domain, ha domain]
  Proof.node (.adapt f (actual domain) (atFace φ) (.shape .zero inclusion .same)) [hf domain, h]
private def exactGoal (φ : Tope) := Judgment.hasType (Γ.withTerm (source domain))
  (.shapeLam .interval narrow app) (atFace φ)
#guard check (exactGoal edge) (same edge)
#guard !check (exactGoal (.eq (.var 0) (.var 2))) (same (.eq (.var 0) (.var 2)))
#guard !check (exactGoal (.eq (.var 0) (.var 3))) (same (.eq (.var 0) (.var 3)))

-- Only under the diagonal can a prescription at j=i supply one
-- on the entire domain. The body comparison receives the target guard.
private def bh := Expr.restrict A .top a
private def target (ψ : Tope) := Expr.shapePi .interval ψ bh
private def onAll := core (.restrict A .top a .zero) [hA domain, ha domain]
private def derived := TopeCert.leAntisym (.conjElimL ge (.assume 1)) (.conjElimR le (.assume 1))
private def change (ψ : Tope) (incl cover point : TopeCert) (eq : Proof) :=
  let keep := FaceCell.keep (.points
    [⟨[.zero, .zero, .one], [.topIntro, .eqRefl, point, .eqRefl]⟩])
  let body := Adapt.restrict (.last ⟨edge, a⟩) (.last ⟨.top, a⟩) A .zero cover [[keep]]
  Proof.node (.adapt f (actual domain) (target ψ) (.shape .zero incl body))
    [hf domain, onAll, hA domain, ha domain, ha domain, eq]
private def total (ψ : Tope) := Judgment.hasType (Γ.withTerm (source domain))
  (.shapeLam .interval ψ (app.cast lifted A)) (target ψ)
private def sameValue := core (.conversion (.termRefl a A)) [ha domain]
private def diagonal := TopeCert.conjIntro .leRefl .leRefl
#guard check (total narrow) (change narrow inclusion derived diagonal sameValue)
#guard !check (total narrow) (change narrow inclusion (.assume 0) diagonal sameValue)
#guard !check (total domain) (change domain (.assume 0) derived (.conjIntro .leRefl .eqRefl) sameValue)

private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"test", "pinned", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def Δ := (Γ.withTerm (source domain)).withCubeGuard .interval narrow
private def law (ctx : Context) := decl "diagonal" (.termEq ctx a a A)
private def log (d : DeclarationInstance) :=
  [submit d sameValue, submit (decl "total" (total narrow)) (change narrow inclusion derived diagonal (ref d))]
private def corner := law ((Δ.withFace edge).withFace .top)
#guard (run [] (log corner)).bind (fun ds => ds.head?.map fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
  some ([], [useOf corner])
#guard check (.termEq Δ a a A) sameValue
#guard (run [] (log (law Δ))).isNone

-- Even with trivial guard and constant family the two sorts must match.
private def unitFunction (J : Cube) := Expr.shapePi J .top .unitType
private def plain (J : Cube) :=
  let v := Expr.shapeLam .interval .top .unit
  let emptyΓ : Context := ⟨[], [], []⟩
  let base := core .base
  let hT := Proof.node .unitType [base]
  let h := core (.shapeLam .interval .top .unitType .unit .zero)
    [base, hT, .node .unit [base]]
  check (.hasType emptyΓ (.shapeLam J .top (.shapeApp v (.var 0))) (unitFunction J))
    (.node (.adapt v (unitFunction .interval) (unitFunction J) (.shape .zero .topIntro .same))
      [h, hT])
#guard plain .interval
#guard !plain .unit

#print axioms CubeSubst.fresh_lift_weaken
#print axioms Adapt.compile

end ShapeVarianceTests
