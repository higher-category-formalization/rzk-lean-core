import Semantics.Validity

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

end Semantics
