import Semantics.ImplicitCoercions

namespace Semantics

/-! ## Finite witness -/

-- A family of finite types can vary over its context. Each level classifies a finite
-- initial segment of the displayed types, and its code for a lower universe is distinct
-- from its lifted base-family codes.
private inductive FiniteType where
  | empty
  | unit
  | universe : Nat → FiniteType

private def FiniteType.carrier : FiniteType → Type
  | .empty => Empty
  | .unit => Unit
  | .universe i => Fin (i + 2)

private def FiniteType.encode : FiniteType → Nat
  | .empty => 0
  | .unit => 1
  | .universe i => i + 2

private def FiniteType.decode : Nat → FiniteType
  | 0 => .empty
  | 1 => .unit
  | i + 2 => .universe i

private theorem FiniteType.encode_decode (i : Nat) : (FiniteType.decode i).encode = i := by
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

private theorem FiniteType.decode_encode (A : FiniteType) : FiniteType.decode A.encode = A := by
  cases A <;> rfl

private def finiteFamilies : SplitComprehensionCat where
  Ctx := Type
  Subst Γ Δ := Γ → Δ
  idSubst _ x := x
  compSubst τ σ x := τ (σ x)
  comp_id _ := rfl
  id_comp _ := rfl
  comp_assoc _ _ _ := rfl
  Ty Γ := Γ → FiniteType
  TyHom A B := ∀ x, (A x).carrier → (B x).carrier
  idTyHom _ _ a := a
  compTyHom g f x a := g x (f x a)
  reindexTy σ A x := A (σ x)
  reindexTy_id _ := rfl
  reindexTy_comp _ _ _ := rfl
  ext _ A := Sigma fun x => (A x).carrier
  proj _ := Sigma.fst

private def finiteModel : CCTTWithShapes where
  toSplitComprehensionCat := finiteFamilies
  Shape _ := Unit
  Restrict A _ := A
  restrictForget A _ := finiteFamilies.idTyHom A
  reindexShape _ φ := φ
  reindexRestrict _ _ _ := rfl

private theorem sigma_transport {Δ : Type} {A : Δ → Type} (x : Sigma A) {y : Δ} (h : x.1 = y) :
    (⟨y, Eq.mp (congrArg A h) x.2⟩ : Sigma A) = x := by
  cases h
  rfl

private theorem square_lift_eq {Γ Δ : Type} (A : Δ → Type) (σ : Γ → Δ)
    (g : Sigma (fun x => A (σ x))) (δ : Γ) (f : Sigma A)
    (h : f.1 = σ δ) (hproj : g.1 = δ) (hmap : (⟨σ g.1, g.2⟩ : Sigma A) = f) :
    g = ⟨δ, Eq.mp (congrArg A h) f.2⟩ := by
  subst δ
  subst f
  cases g
  rfl

private def finiteSquare {Γ Δ : Type} (σ : Γ → Δ) (A : Δ → FiniteType) :
    ComprehensionSquare finiteFamilies σ A where
  map x := ⟨σ x.1, x.2⟩
  commutes := rfl
  lift δ f h := ⟨fun x => ⟨δ x, Eq.mp (congrArg (fun y => (A y).carrier)
    (show (f x).1 = σ (δ x) from congrFun h x)) (f x).2⟩, rfl, by
    funext x
    exact sigma_transport (f x) (congrFun h x)⟩
  lift_unique δ f h g hproj hmap := by
    funext x
    exact square_lift_eq (fun y => (A y).carrier) σ (g x) (δ x) (f x) (congrFun h x)
      (congrFun hproj x) (congrFun hmap x)

private def finiteComprehension : Comprehension finiteFamilies where
  square := finiteSquare
  square_id _ := rfl
  square_comp _ _ _ := rfl
  typeMap f x := ⟨x.1, f x.1 x.2⟩
  typeMap_proj _ := rfl
  typeMap_id _ := rfl
  typeMap_comp _ _ := rfl

private def finiteUniverses (height : Nat) : StableUniverseStack finiteModel height where
  stack :=
    { univCode := fun i _ => .universe i.val
      liftCode := fun h _ a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.add_le_add_right h 2)⟩ }
  reindexType _ _ := rfl

private def finiteDecoded (height : Nat) : DecodedUniverses finiteModel finiteComprehension height where
  universes := finiteUniverses height
  Small := fun i A => ∀ x, (A x).encode < i.val + 2
  decode := fun _ a x => FiniteType.decode (a.val x).2.val
  decodeSmall := fun _ a x => by
    rw [FiniteType.encode_decode]
    exact (a.val x).2.isLt
  classify := fun _ A h => ⟨fun x => ⟨x, ⟨(A x).encode, h x⟩⟩, rfl⟩
  decode_classify _ A h := funext fun x => FiniteType.decode_encode (A x)
  lowerCode i j h := ⟨fun x => ⟨x, ⟨i.val + 2, Nat.add_lt_add_right h 2⟩⟩, rfl⟩
  decode_lowerCode _ _ _ := rfl
  reindex_lowerCode _ _ _ _ := rfl
  lift_id _ _ := rfl
  lift_comp _ _ _ := rfl
  decode_lift _ _ := rfl
  decode_reindex _ _ _ := rfl
  reindex_lift := by intros; rfl

private def twoUniverses := finiteDecoded 2

-- A first-stage family supports two distinct codes varying over a Boolean context.
private def varyingCode : twoUniverses.universes.Code Bool 0 :=
  ⟨fun b => ⟨b, if b then (1 : Fin 2) else (0 : Fin 2)⟩, rfl⟩

example : twoUniverses.decode 0 varyingCode true = .unit := rfl
example : twoUniverses.decode 0 varyingCode false = .empty := rfl

-- Taking either path after negating the base point gives the same chosen family.
example : twoUniverses.decode 1 (twoUniverses.universes.reindexCode finiteComprehension Bool.not
    (twoUniverses.universes.liftCode finiteComprehension (by decide : (0 : Fin 2).val ≤ 1)
      varyingCode)) false = .unit := rfl

example : twoUniverses.decode 1 (twoUniverses.lowerCode (Γ := Unit) 0 1 (by decide)) () =
    .universe 0 := rfl

example (j : Fin 2) : ¬ (1 : Fin 2).val < j.val :=
  DecodedUniverses.noLevelAboveTop rfl j

/-! ## Derived validity in the finite witness -/

private def testLimits : RzkCore.UniverseLimits := ⟨0, fun _ => 0, 2⟩

private def rawCtx : RzkCore.Context :=
  ⟨[], [], [(.id, .univ .zero), (.id, .univ .zero)]⟩

private def interpretedCtx : InterpretedContext finiteFamilies :=
  ⟨_, .extend (.extend (.base Unit) (fun _ => .universe 0)) (fun _ => .universe 0)⟩

private def modelExample : PartialInterpretation finiteModel testLimits where
  comprehension := finiteComprehension
  universes := twoUniverses
  interpCtx ctx := if ctx = rawCtx then some interpretedCtx else none
  interpType _ _ e :=
    if e = RzkCore.Expr.univ .zero then some (fun _ => .universe 0) else none
  interpOtherTerm _ _ _ _ := none
  interpCoercion _ _ _ _ _ := none

private theorem contextReady : modelExample.ContextReady rawCtx interpretedCtx := by
  let h := (RzkCore.PrincipalLevel.univ (Γ := []) RzkCore.Level.zero).universeType
    (limits := testLimits) ⟨trivial, by decide⟩
  let h' := (RzkCore.PrincipalLevel.univ (Γ := [(.id, .univ .zero)]) RzkCore.Level.zero).universeType
    (limits := testLimits) ⟨trivial, by decide⟩
  exact ⟨rfl, .boundedContext rfl (.cons (.cons .nil h) h'), rfl⟩

private def newestSection : Section finiteFamilies (Γ := interpretedCtx.1) (fun _ => .universe 0) :=
  ⟨fun x => ⟨x, x.2⟩, rfl⟩

private def olderSection : Section finiteFamilies (Γ := interpretedCtx.1) (fun _ => .universe 0) :=
  ⟨fun x => ⟨x, x.1.2⟩, rfl⟩

example : modelExample.Valid (.hasType rawCtx (.var 0) (.univ .zero)) :=
  modelExample.valid_variable contextReady rfl (a := newestSection) rfl

example : modelExample.Valid (.hasType rawCtx (.var 1) (.univ .zero)) :=
  modelExample.valid_variable contextReady rfl (a := olderSection) rfl

example : modelExample.Valid (.isType rawCtx (.univ .zero) (.succ .zero)) := by
  refine ⟨interpretedCtx, contextReady, (fun _ => .universe 0), rfl, trivial, (1 : Fin 2), rfl, ?_⟩
  intro _
  exact Nat.lt_succ_self 2

-- The two variables are different sections. They differ on the context point assigning
-- zero to the older variable and one to the newest variable.
example : ¬ modelExample.Valid (.convTerm rawCtx (.var 0) (.var 1) (.univ .zero)) := by
  intro h
  have heq := modelExample.term_eq_of_valid h (G := interpretedCtx) rfl rfl
    (a := newestSection) (b := olderSection) rfl rfl
  let x : interpretedCtx.1 := ⟨⟨(), (0 : Fin 2)⟩, (1 : Fin 2)⟩
  exact (by decide : (1 : Fin 2) ≠ 0)
    (congrArg (fun (a : Section finiteFamilies (Γ := interpretedCtx.1) (fun _ => .universe 0)) =>
      (a.val x).2) heq)

example : ¬ modelExample.Valid (.hasType rawCtx (.var 0) (.univ (.succ .zero))) := by
  intro h
  obtain ⟨G, A', hctx, ha, _⟩ := modelExample.section_of_valid h
  have heq := Option.some.inj (hctx.1.symm.trans (show modelExample.interpCtx rawCtx = some interpretedCtx from rfl))
  subst G
  change none = some A' at ha
  contradiction


/-! ## Two routes through a proper face, with an independently read source -/

namespace CoercionExample
open Implicit RzkCore

private abbrev Base := interpretedCtx.1
private def point (i : Fin 2) : Base := ⟨⟨(), (0 : Fin 2)⟩, i⟩
private def atPoint (i : Fin 2) : Unit → Base := fun _ => point i

private def constantCode (T : Type) (i : Fin 2) : twoUniverses.universes.Code T 0 :=
  ⟨fun t => ⟨t, i⟩, rfl⟩

-- The face is the locus where the newest variable is zero. At that locus
-- the section has to agree with the indicated constant value.
private def onFace (i : Fin 2) : Object twoUniverses Base where
  level := 0
  guard _ := True
  stable _ _ _ := trivial
  boundary {T} σ b := (∀ t, (σ t).2 = (0 : Fin 2)) ∧ b = constantCode T i

private abbrev low := onFace 0

private def varying : Family low where
  get σ _ := ⟨fun t => ⟨t, (σ t).2⟩, rfl⟩
  natural _ _ _ := rfl
  satisfies σ _ b hb := by
    rw [hb.2]
    apply Subtype.ext
    funext t
    exact Sigma.ext rfl (heq_of_eq (hb.1 t))

private def zeroFamily : Family low where
  get _ _ := constantCode _ 0
  natural _ _ _ := rfl
  satisfies _ _ _ hb := hb.2.symm

private abbrev high := (low.raise 1 (by decide)).free
private def liftFirst : Path low high :=
  .comp (forget _) (raise low 1 (by decide))
private def forgetFirst : Path low high :=
  .comp (freeRaise low 1 (by decide)) (forget low)

theorem twoRoutes : liftFirst.map = forgetFirst.map := square low 1 (by decide)

example : (((liftFirst.map varying).get (atPoint 0) trivial).val ()).2 = (0 : Fin 3) := rfl
example : (((forgetFirst.map varying).get (atPoint 1) trivial).val ()).2 = (1 : Fin 3) := rfl
example : (((liftFirst.map zeroFamily).get (atPoint 1) trivial).val ()).2 = (0 : Fin 3) := rfl
example : (liftFirst.map varying).pull (atPoint 0) =
    (forgetFirst.pull (atPoint 0)).map (varying.pull (atPoint 0)) := by
  rw [twoRoutes]
  exact forgetFirst.natural (atPoint 0) varying

-- Narrow to the actual zero face, retaining the constrained codomain only
-- where an argument can be supplied.
private def faceOnly : Object twoUniverses Base where
  level := 0
  guard σ := ∀ t, (σ t).2 = (0 : Fin 2)
  stable _ τ h t := h (τ t)
  boundary {T} _ b := b = constantCode T 0

private def shrink : Path low faceOnly :=
  narrow low faceOnly rfl (fun _ _ => trivial) (fun _ h _ e => ⟨h, e⟩)

example : (shrink.map varying).get (atPoint 0) (fun _ => rfl) = constantCode Unit 0 := rfl
example : ¬ faceOnly.guard (atPoint 1) := fun h => (by decide : (1 : Fin 2) ≠ 0) (h ())

-- A common forgetful target gives no invariant equality of boundary values.
example : (onFace 1).free = low.free := rfl
theorem forgettingIsDirectional : ¬ SameBoundary low low.free rfl := by
  intro inv
  exact (inv (atPoint 0) trivial trivial (constantCode Unit 0)).mp ⟨fun _ => rfl, rfl⟩

theorem distinctBoundary : ¬ Nonempty (Path low (onFace 1)) := by
  rintro ⟨s⟩
  have impossible := (s.map varying).satisfies (atPoint 0) trivial (constantCode Unit 1)
    ⟨fun _ => rfl, rfl⟩
  have forced := (s.normal varying (atPoint 0) trivial).symm.trans impossible
  exact (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun a : twoUniverses.universes.Code Unit 0 => (a.val ()).2) forced)

-- The independently typed earlier term supplies U₀ as the header in #557.
private def headerId : DeclarationId := ⟨"fixture", "1", "types", [], "small"⟩
private def rootId : DeclarationId := ⟨"fixture", "1", "client", [], "readNewest"⟩
private def header : Source.Entry := ⟨headerId, .univ .zero, .univ (.succ .zero)⟩
private def env : Source.Environment := ⟨rawCtx, ["x", "y"], [header], [], 2⟩
private def claim : Source.Claim := ⟨rootId, .imported headerId, .localName "x"⟩
private def submitted : Source.Submission := ⟨env, claim, env.key rootId, [env.reference header], [],
  .hasType rawCtx (.var 0) (.univ .zero)⟩

private theorem valid : env.Valid := by
  have ctx : Derivable env.limits (.isContext rawCtx) := .boundedContext rfl
    (.cons (.cons .nil ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩))
      ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩))
  refine ⟨ctx, rfl, by decide, ?_⟩
  intro row h
  have e : row = header := List.mem_singleton.mp h
  subst row
  exact .memberOfType (ctx.univForm (l := .zero) ⟨trivial, by decide⟩)

private theorem interpreted :
    Denotes (env := env) modelExample interpretedCtx varying submitted :=
  ⟨contextReady, trivial, .var 0, .univ .zero, rfl, rfl, rfl⟩

theorem fromParsedClaim :
    Source.Corresponds env claim submitted ∧ modelExample.Valid submitted.goal ∧
    liftFirst.map varying = forgetFirst.map varying := by
  have typed : Derivable env.limits submitted.goal :=
    .var (i := 0) (A := .univ .zero) valid.context rfl
  exact source_coherent (env := env) (ok := valid) (src := claim)
    (sub := submitted) (sub' := submitted) rfl rfl typed interpreted interpreted liftFirst forgetFirst

example : Source.binds valid {claim with body := .localName "y"} submitted = false := by rfl

end CoercionExample

end Semantics
