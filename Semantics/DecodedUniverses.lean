import Semantics.Comprehension

/-!
# Decoded finite universe stacks

Codes are sections of universe types. Reindexing a code transports along the
strict stability equality of its universe type. Lifting a code uses the type
morphism already supplied by `UniverseStack`. This module states model laws
on these actual operations and keeps concrete classifier construction separate.
-/

namespace Semantics

/-- Universe types and their strict stability under reindexing. -/
structure StableUniverseStack (M : CCTTWithShapes) (height : Nat) where
  stack : UniverseStack M height
  reindexType : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (i : Fin height),
    M.reindexTy σ (stack.univCode (Γ := Δ) i) = stack.univCode (Γ := Γ) i

namespace StableUniverseStack

variable {M : CCTTWithShapes} {height : Nat} (U : StableUniverseStack M height)

/-- A code at a level over a context is a term of the corresponding universe. -/
abbrev Code (Γ : M.Ctx) (i : Fin height) :=
  Section M.toSplitComprehensionCat (U.stack.univCode (Γ := Γ) i)

/-- Reindex a universe code, identifying the reindexed universe type with the chosen one. -/
def reindexCode (P : Comprehension M.toSplitComprehensionCat) {Γ Δ : M.Ctx}
    (σ : M.Subst Γ Δ) {i : Fin height} (a : U.Code Δ i) : U.Code Γ i :=
  (P.reindex σ a).transport (U.reindexType σ i)

/-- Lift a code by the specified morphism of universe types. -/
def liftCode (P : Comprehension M.toSplitComprehensionCat) {Γ : M.Ctx}
    {i j : Fin height} (h : i.val ≤ j.val) (a : U.Code Γ i) : U.Code Γ j :=
  P.mapSection (U.stack.liftCode h) a

end StableUniverseStack

/-- A typed classification of small families with explicit split and cumulative model laws.
All equalities of a decoded type or of a section are equalities of the chosen data. -/
structure DecodedUniverses (M : CCTTWithShapes) (P : Comprehension M.toSplitComprehensionCat)
    (height : Nat) where
  universes : StableUniverseStack M height
  Small : ∀ {Γ : M.Ctx}, Fin height → M.Ty Γ → Prop
  decode : ∀ {Γ : M.Ctx} (i : Fin height), universes.Code Γ i → M.Ty Γ
  decodeSmall : ∀ {Γ : M.Ctx} (i : Fin height) (a : universes.Code Γ i), Small i (decode i a)
  classify : ∀ {Γ : M.Ctx} (i : Fin height) (A : M.Ty Γ), Small i A → universes.Code Γ i
  decode_classify : ∀ {Γ : M.Ctx} (i : Fin height) (A : M.Ty Γ) (h : Small i A),
    decode i (classify i A h) = A
  lowerCode : ∀ {Γ : M.Ctx} (i j : Fin height), i.val < j.val → universes.Code Γ j
  decode_lowerCode : ∀ {Γ : M.Ctx} (i j : Fin height) (h : i.val < j.val),
    decode j (lowerCode (Γ := Γ) i j h) = universes.stack.univCode i
  reindex_lowerCode : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (i j : Fin height) (h : i.val < j.val),
    universes.reindexCode P σ (lowerCode i j h) = lowerCode i j h
  lift_id : ∀ {Γ : M.Ctx} (i : Fin height) (a : universes.Code Γ i),
    universes.liftCode P (Nat.le_refl i.val) a = a
  lift_comp : ∀ {Γ : M.Ctx} {i j k : Fin height} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val)
    (a : universes.Code Γ i),
    universes.liftCode P hjk (universes.liftCode P hij a) =
      universes.liftCode P (Nat.le_trans hij hjk) a
  decode_lift : ∀ {Γ : M.Ctx} {i j : Fin height} (h : i.val ≤ j.val) (a : universes.Code Γ i),
    decode j (universes.liftCode P h a) = decode i a
  decode_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (i : Fin height) (a : universes.Code Δ i),
    decode i (universes.reindexCode P σ a) = M.reindexTy σ (decode i a)
  reindex_lift : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) {i j : Fin height} (h : i.val ≤ j.val)
    (a : universes.Code Δ i),
    universes.reindexCode P σ (universes.liftCode P h a) =
      universes.liftCode P h (universes.reindexCode P σ a)

namespace DecodedUniverses

variable {M : CCTTWithShapes} {P : Comprehension M.toSplitComprehensionCat} {height : Nat}
  (U : DecodedUniverses M P height)

/-- The first path reindexes a lifted code and then decodes it. -/
theorem decode_reindex_lift {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) {i j : Fin height}
    (h : i.val ≤ j.val) (a : U.universes.Code Δ i) :
    U.decode j (U.universes.reindexCode P σ (U.universes.liftCode P h a)) =
      M.reindexTy σ (U.decode i a) := by
  rw [U.decode_reindex, U.decode_lift]

/-- The second path lifts a reindexed code and then decodes it. -/
theorem decode_lift_reindex {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) {i j : Fin height}
    (h : i.val ≤ j.val) (a : U.universes.Code Δ i) :
    U.decode j (U.universes.liftCode P h (U.universes.reindexCode P σ a)) =
      M.reindexTy σ (U.decode i a) := by
  rw [U.decode_lift, U.decode_reindex]

/-- The code of a lower universe decodes to its chosen type after substitution. -/
theorem decode_reindex_lowerCode {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (i j : Fin height)
    (h : i.val < j.val) :
    U.decode j (U.universes.reindexCode P σ (U.lowerCode i j h)) = U.universes.stack.univCode i := by
  rw [U.reindex_lowerCode, U.decode_lowerCode]

/-- The interpretation of `U_i` as a universe code requires a strictly higher index.
At the top no such index is available. -/
theorem noLevelAboveTop {i : Fin height} (hi : i.val + 1 = height) (j : Fin height) :
    ¬ i.val < j.val := by
  intro h
  have hheight : height ≤ j.val := Nat.le_trans (Nat.le_of_eq hi.symm) (Nat.succ_le_of_lt h)
  exact Nat.not_lt_of_ge hheight j.isLt

end DecodedUniverses

/-- Closure data to be supplied by a model of the dependent type formers. This interface
records smallness of the resulting types. Interpretation rules, equations and the
boundary-sensitive construction of restrictions are further model obligations. -/
structure UniverseClosure {M : CCTTWithShapes} {P : Comprehension M.toSplitComprehensionCat}
    {height : Nat} (U : DecodedUniverses M P height) where
  pi : ∀ {Γ : M.Ctx} (A : M.Ty Γ), M.Ty (M.ext Γ A) → M.Ty Γ
  sigma : ∀ {Γ : M.Ctx} (A : M.Ty Γ), M.Ty (M.ext Γ A) → M.Ty Γ
  identity : ∀ {Γ : M.Ctx} {A : M.Ty Γ}, Section M.toSplitComprehensionCat A →
    Section M.toSplitComprehensionCat A → M.Ty Γ
  shapeContext : ∀ {Γ : M.Ctx}, M.Shape Γ → M.Ctx
  shapeProjection : ∀ {Γ : M.Ctx} (φ : M.Shape Γ), M.Subst (shapeContext φ) Γ
  shapePi : ∀ {Γ : M.Ctx} (φ : M.Shape Γ), M.Ty (shapeContext φ) → M.Ty Γ
  pi_small : ∀ {Γ : M.Ctx} (i : Fin height) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)),
    U.Small i A → U.Small i B → U.Small i (pi A B)
  sigma_small : ∀ {Γ : M.Ctx} (i : Fin height) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)),
    U.Small i A → U.Small i B → U.Small i (sigma A B)
  identity_small : ∀ {Γ : M.Ctx} (i : Fin height) {A : M.Ty Γ}
    (a b : Section M.toSplitComprehensionCat A), U.Small i A → U.Small i (identity a b)
  shapePi_small : ∀ {Γ : M.Ctx} (i : Fin height) (φ : M.Shape Γ) (A : M.Ty (shapeContext φ)),
    U.Small i A → U.Small i (shapePi φ A)
  restrict_small : ∀ {Γ : M.Ctx} (i : Fin height) (A : M.Ty Γ) (φ : M.Shape Γ),
    U.Small i A → U.Small i (M.Restrict A φ)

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

end Semantics
