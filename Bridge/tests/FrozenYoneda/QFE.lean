import RzkSource.C1.YonedaEvaluation
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
import LeanFormalizations.CompleteSegalSpaces.Finality
/-!
# Frozen C1 Yoneda identity: bounded source-to-join readback (#706 / #2771)

Scope: one exact constant-variable identity constructor with two ordered live faces,
not judgment interpretation for arbitrary C1 terms, a hom-space equivalence, or
a comparison of composition. An environment supplies only the read code/variable;
it does not supply the edge or a comparison witness. The horizontal projection,
its endpoints, and equality to the stock representable's original joined edge are derived.
We distinguish this small readback from any proposed global C1 joint model.

Tested with Lean 4.35.0, warning-fatal: rzk-lean-core fa7d28b79f31a23447420e94fc87be6c8e03eab0,
lean-formalizations db44b88b44d9e2020a6b55a57e3ff26b874a93ab, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
-/
open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
namespace QFE
universe u
structure Slots (n : Nat) where
  level : Nat
  code : Fin n
  value : Fin n
  deriving DecidableEq, Repr

/-- Only one fresh shape coordinate and two ordered plain variable patches.
Check the body against *both* endpoint slots; retain the universe and the carrier code. -/
def parse {n : Nat} : Term 0 n → Option (Slots n)
  | .abs (.mk 1 .top (.el l (.var c)) (.cons (.le (.coord _) .zero) (.var x) (.cons (.le .one (.coord _)) (.var y) .nil)) .plain)
      (.var a) =>
    if x = a ∧ a = y then some ⟨l,c,a⟩ else none
  | _ => none

theorem source (u : Nat) : parse (RzkSource.C1.YonedaEvaluation.identity u) = some ⟨u,0,1⟩ := rfl

-- The original checker replays exactly the decoded identity argument, not an erased surrogate.
def cert (u v : Nat) (bad : Bool) := RzkSource.C1.PlainHom.prepend (RzkSource.C1.YonedaEvaluation.validMap u v) (RzkSource.C1.YonedaEvaluation.identityTyping u v bad)
theorem accepted (u v : Nat) : (verifyTyping (cert u v false)).isSome = true := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))
theorem rejected (u v : Nat) : (verifyTyping (cert u v true)).isSome = false := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``false))
theorem checked (u v : Nat) :
    CheckedTyping (RzkSource.C1.YonedaEvaluation.withMap u v) (RzkSource.C1.YonedaEvaluation.identity u) (RzkSource.C1.YonedaEvaluation.decoded u 1 (RzkSource.C1.YonedaEvaluation.base 0 2)) :=
  verifyTyping_sound (accepted u v)

-- In the decoded code/slot environment the ordinary variable is pulled back
-- along the unique shape map [1]→[0], i.e. the horizontal degeneracy.
abbrev Row (X : BisimplicialSet.{u}) (k : Nat) := X.obj (op ⦋k⦌)
abbrev Env (V : SSet.{u}) (X : BisimplicialSet.{u}) (n : Nat) :=
  Slots n → Option (V ⟶ Row X 0)
def edge {n : Nat} {V : SSet.{u}} {X : BisimplicialSet.{u}} (e : Env V X n) (t : Term 0 n) :
    Option (V ⟶ Row X 1) :=
  (parse t).bind fun s => (e s).map fun v => v ≫ X.map (SimplexCategory.isTerminalZero.from ⦋1⦌).op
theorem shapeProjection : SimplexCategory.isTerminalZero.from ⦋1⦌ = SimplexCategory.σ 0 :=
  SimplexCategory.isTerminalZero.hom_ext _ _
theorem identity_edge {V : SSet.{u}} {X : BisimplicialSet.{u}} (e : Env V X 4)
    (l : Nat) {a : V ⟶ Row X 0} (readVar : e ⟨l,0,1⟩ = some a) :
    edge e (RzkSource.C1.YonedaEvaluation.identity l) = some (a ≫ X.σ 0) := by
  simp only [edge, source, Option.bind_some, readVar, Option.map_some, shapeProjection]
  rfl
theorem endpoints {V : SSet.{u}} (X : BisimplicialSet.{u}) (a : V ⟶ Row X 0) (j : Fin 2) :
    (a ≫ X.σ 0) ≫ X.δ j = a := by
  change (a ≫ X.map (SimplexCategory.σ 0).op) ≫ X.map (SimplexCategory.δ j).op = a
  rw [Category.assoc, ← X.map_comp, ← op_comp]
  have e : SimplexCategory.δ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ := SimplexCategory.isTerminalZero.hom_ext _ _
  rw [e, op_id, X.map_id, Category.comp_id]
end QFE
namespace QFE
set_option backward.isDefEq.respectTransparency false
universe u
theorem joinedIdentity_read {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.yonedaEquiv ((prefixPointJoinStdIso 0).inv ≫
      ((joinExtensionsSimplexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⦋0⦌)
        (pointUndercategoryIdentity x)).val) = C.σ 0 x := by
  rw [pointUndercategoryIdentity, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((prefixPointJoinStdIso 0).inv ≫ SSet.const x) =
    C.map (SimplexCategory.σ 0).op x
  rw [SSet.comp_const, ← SSet.yonedaEquiv_const x, SSet.yonedaEquiv_naturality]
  simp only [SSet.comp_const, SSet.yonedaEquiv_const]

noncomputable def columnId (X : BisimplicialSet.{u}) (a : Vertex X) (d : SimplexCategoryᵒᵖ) :
    ((covariantRepresentable X a).obj (op ⦋0⦌)).obj d :=
  pointUndercategoryIdentity (vertexInColumn X a d)
theorem columnId_zero (X : BisimplicialSet.{u}) (a : Vertex X) :
    columnId X a (op ⦋0⦌) = covariantRepresentableIdentity X a := rfl
theorem columnId_read (X : BisimplicialSet.{u}) (a : Vertex X) (d : SimplexCategoryᵒᵖ) :
    ((covariantRepresentableObjEquiv X a 0 d) (columnId X a d)).val =
      (X.σ 0).app d (vertexInColumn X a d) :=
  joinedIdentity_read (C := horizontalColumn X d) _
theorem extracted_join {X : BisimplicialSet.{u}} (a : Vertex X) (l : Nat)
    (e : Env (Δ[0] : SSet.{u}) X 4)
    (reads : e ⟨l,0,1⟩ = some (SSet.const a)) (d : SimplexCategoryᵒᵖ)
    (z : (Δ[0] : SSet.{u}).obj d) :
    (edge e (RzkSource.C1.YonedaEvaluation.identity l)).map (fun g => g.app d z) =
      some (((covariantRepresentableObjEquiv X a 0 d) (columnId X a d)).val) := by
  rw [identity_edge _ _ reads, Option.map_some, columnId_read]
  rfl

def badGuard (l : Nat) : Term 0 4 :=
  .abs (.mk 1 .top (.el l (.var (0 : Fin 4))) (.cons (RzkSource.C1.PlainHom.oneFace 0) (.var (1 : Fin 4))
    (.cons (RzkSource.C1.PlainHom.zeroFace 0) (.var (1 : Fin 4)) .nil)) .plain) (.var (1 : Fin 4))
def badBranch (l : Nat) : Term 0 4 :=
  .abs (RzkSource.C1.PlainHom.label (.el l (.var (0 : Fin 4))) (.var (1 : Fin 4)) (.var (2 : Fin 4))) (.var (1 : Fin 4))
def badWhole (l : Nat) : Term 0 4 :=
  .abs (RzkSource.C1.PlainHom.label (.el l (.var (0 : Fin 4))) (.var (1 : Fin 4)) (.var (1 : Fin 4))) (.var (2 : Fin 4))
theorem wrong_rejected (l : Nat) :
    parse (badGuard l) = none ∧ parse (badBranch l) = none ∧ parse (badWhole l) = none :=
  ⟨rfl,rfl,rfl⟩
theorem natural {U V : SSet.{u}} {X : BisimplicialSet.{u}} (r : U ⟶ V) (e : Env V X n) (t : Term 0 n) :
    edge (fun s => (e s).map (r ≫ ·)) t = (edge e t).map (r ≫ ·) := by
  unfold edge
  cases h : parse t with
  | none => rfl
  | some s => simp [Option.bind_some, Option.map_map, Function.comp_def, Category.assoc]
end QFE
namespace QFE
universe u
set_option backward.isDefEq.respectTransparency false
theorem columnId_natural (X : BisimplicialSet.{u}) (a : Vertex X) {d e : SimplexCategoryᵒᵖ}
    (r : d ⟶ e) :
    ((covariantRepresentable X a).obj (op ⦋0⦌)).map r (columnId X a d) = columnId X a e := by
  apply Under.UnderMorphism.ext
  change SSet.const (vertexInColumn X a d) ≫ (transposeSimplicialSpace X).map r =
    SSet.const (vertexInColumn X a e)
  rw [SSet.const_comp]
  exact congrArg (fun t => SSet.const t) (vertexInColumn_natural X a r)
theorem columnId_is_original (X : BisimplicialSet.{u}) (a : Vertex X) (d : SimplexCategoryᵒᵖ) :
    vertexInColumn (covariantRepresentable X a) (covariantRepresentableIdentity X a) d =
      columnId X a d :=
  columnId_natural X a (SimplexCategory.isTerminalZero.from d.unop).op

theorem original_join {X : BisimplicialSet.{u}} (a : Vertex X) (l : Nat)
    (e : Env (Δ[0] : SSet.{u}) X 4) (reads : e ⟨l,0,1⟩ = some (SSet.const a))
    (d : SimplexCategoryᵒᵖ) (z : (Δ[0] : SSet.{u}).obj d) :
    (edge e (RzkSource.C1.YonedaEvaluation.identity l)).map (fun g => g.app d z) =
      some (((covariantRepresentableObjEquiv X a 0 d)
        (vertexInColumn (covariantRepresentable X a) (covariantRepresentableIdentity X a) d)).val) := by
  rw [columnId_is_original]
  exact extracted_join a l e reads d z
namespace Control
abbrev V := (Δ[1] : SSet.{0})
abbrev X := (Functor.const SimplexCategoryᵒᵖ).obj V
def coeff : Env V X 4 := fun s => if s == ⟨3,0,1⟩ then some (𝟙 V) else none
theorem retainsMovingTest :
    edge coeff (RzkSource.C1.YonedaEvaluation.identity 3) = some (𝟙 V) := by
  exact identity_edge (X := X) coeff 3 (a := 𝟙 V) rfl
theorem wrongUniverse :
    edge coeff (RzkSource.C1.YonedaEvaluation.identity 4) = none := rfl
theorem unequalCuts : SSet.stdSimplex.{0}.δ (1 : Fin 2) ≠ SSet.stdSimplex.δ (0 : Fin 2) := by
  intro h
  have w := congrArg (fun k => SSet.stdSimplex.asOrderHom (n := 1)
    (m := op ⦋0⦌) (SSet.yonedaEquiv (X := V) k) 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) w
theorem distinguishesBoth : (edge coeff (RzkSource.C1.YonedaEvaluation.identity 3)).map
    (fun k => SSet.stdSimplex.δ (1 : Fin 2) ≫ k) ≠
      (edge coeff (RzkSource.C1.YonedaEvaluation.identity 3)).map
    (fun k => SSet.stdSimplex.δ (0 : Fin 2) ≫ k) := by
  rw [retainsMovingTest]
  simpa only [Option.map_some, Category.comp_id, ne_eq, Option.some.injEq] using unequalCuts
end Control
end QFE
namespace QFE
def canonical (s : Slots n) : Term 0 n :=
  .abs (.mk 1 .top (.el s.level (.var s.code))
    (.cons (RzkSource.C1.PlainHom.zeroFace 0) (.var s.value)
      (.cons (RzkSource.C1.PlainHom.oneFace 0) (.var s.value) .nil)) .plain) (.var s.value)
theorem parse_canonical (s : Slots n) : parse (canonical s) = some s := by
  rcases s with ⟨l,c,v⟩
  change (if v = v ∧ v = v then some (Slots.mk l c v) else none) = some _
  simp
theorem reconstruct {t : Term 0 n} {s : Slots n} (h : parse t = some s) :
    t = canonical s := by
  unfold parse at h
  split at h
  next l c i x j y a =>
    split at h
    next g =>
      obtain ⟨rfl,rfl⟩ := g
      obtain rfl : i = Fin.last 0 := by change (_ : Fin 1) = _; exact Subsingleton.elim _ _
      obtain rfl : j = Fin.last 0 := by change (_ : Fin 1) = _; exact Subsingleton.elim _ _
      cases h
      rfl
    next => contradiction
  next => contradiction
end QFE
#print axioms QFE.source
#print axioms QFE.accepted
#print axioms QFE.rejected
#print axioms QFE.checked
#print axioms QFE.shapeProjection
#print axioms QFE.identity_edge
#print axioms QFE.endpoints
#print axioms QFE.joinedIdentity_read
#print axioms QFE.columnId_read
#print axioms QFE.extracted_join
#print axioms QFE.wrong_rejected
#print axioms QFE.natural
#print axioms QFE.columnId_natural
#print axioms QFE.columnId_is_original
#print axioms QFE.original_join
#print axioms QFE.Control.retainsMovingTest
#print axioms QFE.Control.wrongUniverse
#print axioms QFE.Control.distinguishesBoth
#print axioms QFE.parse_canonical
#print axioms QFE.reconstruct
