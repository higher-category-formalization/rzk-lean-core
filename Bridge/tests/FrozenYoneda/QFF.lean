import RzkSource.C1.YonedaEvaluation
import LeanFormalizations.CompleteSegalSpaces.Finality
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
/-!
# Frozen Yoneda telescope's non-diagonal hom: scoped extension readback (#2771)

This executable syntactic fragment matches an explicitly quoted and decoded, plain, full-interval
extension on a variable code with its two ordered variable patches. It reads both endpoint
variables from the actual four-slot telescope (slots 1 and 3, not the later identity diagonal).
Its geometric boundary equations act on the **same edge**, with faces 1 and 0 respectively.
For globally supplied vertices on every simplicial test V these are exactly maps from V into
the stock ordered Reedy matching fiber. The environment carries parameters, not a hom object.
For moving endpoints the bounded interpretation is the displayed type of maps with both
prescribed restrictions; no assertion about soundness of arbitrary dependent terms is made.

Native check: Lean 4.35.0, warnings fatal. Core fa7d28b79f31a23447420e94fc87be6c8e03eab0,
Shared db44b88b44d9e2020a6b55a57e3ff26b874a93ab, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
This is not #703 soundness, arbitrary synthetic composition, independent review or integration.
-/
open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open RzkCore.C1 RzkCore.C1.Verify RzkCore.C1.Judgment
namespace QFF
universe u
abbrev Ctx (l m : Nat) := (RzkSource.C1.YonedaEvaluation.context l m).snoc (RzkSource.C1.YonedaEvaluation.obj l 0 2)
abbrev sourceHom (l : Nat) := RzkSource.C1.YonedaEvaluation.decoded l 1 (.var (3 : Fin 4))
def valid (l m : Nat) : Forest [.valid (Ctx l m)] :=
  let h := RzkSource.C1.YonedaEvaluation.validContext l m
  .cons .snoc (RzkSource.C1.PlainHom.prepend h (.cons .elForm (.cons (.lookup 0) h .nil) .nil)) .nil
def cert (l m : Nat) : Forest [.valid (Ctx l m), .form (Ctx l m) (sourceHom l)] :=
  let h := RzkSource.C1.YonedaEvaluation.homForm l m
  let q : Forest [.form (Ctx l m) (sourceHom l)] :=
    .cons .elForm (.cons .quote (RzkSource.C1.PlainHom.prepend h (RzkSource.C1.PlainHom.leaf .universeForm)) .nil) .nil
  RzkSource.C1.PlainHom.prepend (valid l m) q
theorem accepted (l m : Nat) : (verifyDecoding (cert l m)).isSome = true := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))
theorem checked (l m : Nat) : CheckedForm (Ctx l m) (sourceHom l) := verifyDecoding_sound (accepted l m)
structure Slots (n : Nat) where
  level : Nat
  code : Fin n
  start : Fin n
  finish : Fin n
  deriving DecidableEq,Repr

def parse {n l : Nat} : TypeAt 0 n l → Option (Slots n)
  | .el w (.quote (.extension (.mk 1 .top (.el k (.var c))
      (.cons (.le (.coord _) .zero) (.var x) (.cons (.le .one (.coord _)) (.var y) .nil)) .plain))) =>
    if w = k then some ⟨w,c,x,y⟩ else none
  | _ => none
theorem original (l : Nat) : parse (sourceHom l) = some ⟨l,0,1,3⟩ := by
  change (if l = l then some (Slots.mk l (0 : Fin 4) 1 3) else none) = _
  simp
abbrev Row (X : BisimplicialSet.{u}) (n : Nat) := X.obj (op ⦋n⦌)
abbrev one {U : SSet.{u}} := SSet.stdSimplex.isTerminalObj₀.from U
abbrev Edge (V : SSet.{u}) (X : BisimplicialSet.{u}) (a b : V ⟶ Row X 0) :=
  {g : V ⟶ Row X 1 // g ≫ X.δ 1 = a ∧ g ≫ X.δ 0 = b}
theorem match_iff (V : SSet.{u}) (X : BisimplicialSet.{u}) (x y : Vertex X) (g : V ⟶ Row X 1) :
    g ≫ matchingMap X 1 = one ≫ orderedBoundaryPoint X x y ↔
      g ≫ X.δ 1 = SSet.const x ∧ g ≫ X.δ 0 = SSet.const y := by
  constructor
  · intro e
    constructor
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      exact ((matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mp (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a)).1
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      exact ((matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mp (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a)).2
  · rintro ⟨hs,ht⟩
    ext d a
    apply (matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mpr
    exact ⟨ConcreteCategory.congr_hom (NatTrans.congr_app hs d) a,
      ConcreteCategory.congr_hom (NatTrans.congr_app ht d) a⟩

noncomputable def edgeEquiv (V : SSet.{u}) (X : BisimplicialSet.{u}) (x y : Vertex X) :
    Edge V X (SSet.const x) (SSet.const y) ≃ (V ⟶ orderedMappingSpace X x y) where
  toFun g := pullback.lift g.val one ((match_iff V X x y g.val).2 g.property)
  invFun f := ⟨f ≫ pullback.fst _ _, (match_iff V X x y _).1 (by
    rw [Category.assoc,pullback.condition, ← Category.assoc]
    congr 1
    apply SSet.stdSimplex.isTerminalObj₀.hom_ext)⟩
  left_inv g := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv f := by
    apply pullback.hom_ext
    · simp
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
end QFF
namespace QFF
universe u
abbrev Val (V : SSet.{u}) (X : BisimplicialSet.{u}) (n : Nat) :=
  Nat → Fin n → Option (Fin n → (V ⟶ Row X 0))
/-- The two equations are induced by the exact guards recognized by `parse`.
No hom or comparison witness is a field of the supplied environment. -/
def Realize {X : BisimplicialSet.{u}} {V : SSet.{u}} (e : Val V X n) (A : TypeAt 0 n l) : Type u :=
  match parse A with
  | none => PEmpty
  | some s => match e s.level s.code with
    | none => PEmpty
    | some v => Edge V X (v s.start) (v s.finish)
abbrev global (X : BisimplicialSet.{u}) (l : Nat) (slots : Fin 4 → Vertex X) (V : SSet.{u}) :
    Val V X 4 := fun w c => if w = l ∧ c = 0 then some (fun i => SSet.const (slots i)) else none
def literalEquiv {V : SSet.{u}} {X : BisimplicialSet.{u}} (l : Nat)
    (e : Val V X 4) (v : Fin 4 → (V ⟶ Row X 0)) (h : e l 0 = some v) :
    Realize e (sourceHom l) ≃ Edge V X (v 1) (v 3) := by
  unfold Realize
  rw [original]
  dsimp only
  rw [h]
noncomputable def originalEquiv {X : BisimplicialSet.{u}} (l : Nat) (v : Fin 4 → Vertex X) (V : SSet.{u}) :
    Realize (global X l v V) (sourceHom l) ≃ (V ⟶ orderedMappingSpace X (v 1) (v 3)) :=
  (literalEquiv l _ (fun i => SSet.const (v i)) (by simp [global])).trans (edgeEquiv V X (v 1) (v 3))
def pre {U V : SSet.{u}} {X : BisimplicialSet.{u}} {a b : V ⟶ Row X 0} (r : U ⟶ V) (g : Edge V X a b) :
    Edge U X (r ≫ a) (r ≫ b) :=
  ⟨r ≫ g.val, by rw [Category.assoc, g.property.1], by rw [Category.assoc, g.property.2]⟩
def preGlobal {U V : SSet.{u}} {X : BisimplicialSet.{u}} {x y : Vertex X} (r : U ⟶ V)
    (g : Edge V X (SSet.const x) (SSet.const y)) : Edge U X (SSet.const x) (SSet.const y) :=
  ⟨r ≫ g.val, by rw [Category.assoc, g.property.1,SSet.comp_const],
    by rw [Category.assoc, g.property.2,SSet.comp_const]⟩
theorem natural {U V : SSet.{u}} {X : BisimplicialSet.{u}} (x y : Vertex X) (r : U ⟶ V)
    (g : Edge V X (SSet.const x) (SSet.const y)) :
    edgeEquiv U X x y (preGlobal r g) = r ≫ edgeEquiv V X x y g := by
  apply pullback.hom_ext
  · simp [edgeEquiv, preGlobal]
  · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
theorem original_projection {X : BisimplicialSet.{u}} (l : Nat) (v : Fin 4 → Vertex X) (V : SSet.{u})
    (g : Realize (global X l v V) (sourceHom l)) :
    originalEquiv l v V g ≫ pullback.fst _ _ =
      (literalEquiv l (global X l v V) (fun i => SSet.const (v i)) (by simp [global]) g).val :=
  pullback.lift_fst _ _ _
end QFF
namespace QFF
universe u
def restrictOriginal {U V : SSet.{u}} {X : BisimplicialSet.{u}} (l : Nat) (v : Fin 4 → Vertex X)
    (r : U ⟶ V) (g : Realize (global X l v V) (sourceHom l)) : Realize (global X l v U) (sourceHom l) :=
  (literalEquiv l (global X l v U) (fun i => SSet.const (v i)) (by simp [global])).symm
    (preGlobal r (literalEquiv l (global X l v V) (fun i => SSet.const (v i)) (by simp [global]) g))
theorem original_natural {U V : SSet.{u}} {X : BisimplicialSet.{u}} (l : Nat) (v : Fin 4 → Vertex X)
    (r : U ⟶ V) (g : Realize (global X l v V) (sourceHom l)) :
    originalEquiv l v U (restrictOriginal l v r g) = r ≫ originalEquiv l v V g := by
  unfold originalEquiv restrictOriginal
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  apply natural
namespace Control
abbrev X := verticallyDiscrete.obj (Δ[1] : SSet.{0})
abbrev V := (Δ[0] : SSet.{0})
abbrev j (n : Fin 2) : Vertex X := SSet.stdSimplex.obj₀Equiv.symm n
abbrev z : V _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
def slots (a b : Fin 2) : Fin 4 → Vertex X := fun c => if c = 1 then j a else j b
def fwd : Edge V X (SSet.const (j 0)) (SSet.const (j 1)) :=
  ⟨SSet.const (SSet.stdSimplex.objMk (OrderHom.id : Fin 2 →o Fin 2)), by
    rw [SSet.const_comp]
    apply congrArg (fun v => SSet.const v)
    apply SSet.stdSimplex.obj₀Equiv.injective
    rfl, by
    rw [SSet.const_comp]
    apply congrArg (fun v => SSet.const v)
    apply SSet.stdSimplex.obj₀Equiv.injective
    rfl⟩
theorem noRev (g : Edge V X (SSet.const (j 1)) (SSet.const (j 0))) : False := by
  let e := g.val.app (op ⦋0⦌) z
  have hs := congrArg SSet.stdSimplex.obj₀Equiv.{0}
    (ConcreteCategory.congr_hom (NatTrans.congr_app g.property.1 (op ⦋0⦌)) z)
  have ht := congrArg SSet.stdSimplex.obj₀Equiv.{0}
    (ConcreteCategory.congr_hom (NatTrans.congr_app g.property.2 (op ⦋0⦌)) z)
  change SSet.stdSimplex.asOrderHom e 0 = 1 at hs
  change SSet.stdSimplex.asOrderHom e 1 = 0 at ht
  have h := (SSet.stdSimplex.asOrderHom e).monotone (by decide : (0 : Fin 2) ≤ 1)
  exact (by decide : ¬(1 : Fin 2) ≤ 0) (hs ▸ ht ▸ h)
theorem oriented : Nonempty (Realize (global X 3 (slots 0 1) V) (sourceHom 3)) ∧
    IsEmpty (Realize (global X 3 (slots 1 0) V) (sourceHom 3)) := by
  constructor
  · exact ⟨(literalEquiv 3 _ (fun i => SSet.const (slots 0 1 i)) (by simp [global])).symm fwd⟩
  · exact ⟨fun g => noRev (literalEquiv 3 _ (fun i => SSet.const (slots 1 0 i)) (by simp [global]) g)⟩
end Control
end QFF
namespace QFF
universe u
private theorem idFace (X : BisimplicialSet.{u}) (j : Fin 2) (i : Fin 3)
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌) :
    X.σ j ≫ X.δ i = 𝟙 _ := by
  change X.map _ ≫ X.map _ = _
  rw [← X.map_comp,← op_comp,h,op_id,X.map_id]
private theorem endFace (X : BisimplicialSet.{u}) (j : Fin 2) (i : Fin 3) (c : Fin 2)
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = SimplexCategory.σ 0 ≫ SimplexCategory.δ c) :
    X.σ j ≫ X.δ i = X.δ c ≫ X.σ (0 : Fin 1) := by
  change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
  rw [← X.map_comp,← X.map_comp,← op_comp,← op_comp,h]
/-- Two explicit analytic unit 2-simplices on a supplied source edge, including their composite (middle) faces.
The lemma is not an interpretation of synthetic composition or of a coherent choice of its witnesses. -/
theorem unitFaces {V : SSet.{u}} {X : BisimplicialSet.{u}} {a b : V ⟶ Row X 0} (g : Edge V X a b) :
    let L := g.val ≫ X.σ (0 : Fin 2)
    let R := g.val ≫ X.σ (1 : Fin 2)
    (L ≫ X.δ 2 = a ≫ X.σ 0 ∧ L ≫ X.δ 0 = g.val ∧ L ≫ X.δ 1 = g.val) ∧
    (R ≫ X.δ 2 = g.val ∧ R ≫ X.δ 0 = b ≫ X.σ 0 ∧ R ≫ X.δ 1 = g.val) := by
  dsimp only
  have L := endFace X 0 2 1 (by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have R := endFace X 1 0 0 (by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h00 := idFace X 0 0 (by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h01 := idFace X 0 1 (by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h11 := idFace X 1 1 (by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h12 := idFace X 1 2 (by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  constructor
  · refine ⟨?_,?_,?_⟩
    · rw [Category.assoc,L,← Category.assoc,g.property.1]
    · rw [Category.assoc,h00,Category.comp_id]
    · rw [Category.assoc,h01,Category.comp_id]
  · refine ⟨?_,?_,?_⟩
    · rw [Category.assoc,h12,Category.comp_id]
    · rw [Category.assoc,R,← Category.assoc,g.property.2]
    · rw [Category.assoc,h11,Category.comp_id]
end QFF
namespace QFF
namespace Control
def badGuard (l : Nat) : TypeAt 0 4 l :=
  .el l (.quote (.extension (.mk 1 .top (.el l (.var (0 : Fin 4)))
    (.cons (RzkSource.C1.PlainHom.oneFace 0) (.var (1 : Fin 4))
      (.cons (RzkSource.C1.PlainHom.zeroFace 0) (.var (3 : Fin 4)) .nil)) .plain)))
def stale (l : Nat) : TypeAt 0 4 l :=
  RzkSource.C1.YonedaEvaluation.decoded l 1 (.var (2 : Fin 4))
theorem badGuard_rejected (l : Nat) : parse (badGuard l) = none := rfl
theorem stale_read (l : Nat) : parse (stale l) = some ⟨l,0,1,2⟩ := by
  change (if l = l then some (Slots.mk l (0 : Fin 4) 1 2) else none) = _
  simp
theorem detectsStale : parse (stale 3) ≠ parse (sourceHom 3) := by
  rw [stale_read,original]
  decide
end Control
end QFF
#print axioms QFF.accepted
#print axioms QFF.checked
#print axioms QFF.original
#print axioms QFF.match_iff
#print axioms QFF.edgeEquiv
#print axioms QFF.literalEquiv
#print axioms QFF.originalEquiv
#print axioms QFF.natural
#print axioms QFF.original_projection
#print axioms QFF.original_natural
#print axioms QFF.Control.noRev
#print axioms QFF.Control.oriented
#print axioms QFF.unitFaces
#print axioms QFF.Control.badGuard_rejected
#print axioms QFF.Control.stale_read
#print axioms QFF.Control.detectsStale
