import RzkCore.Universe
import RzkCore.Cube
import RzkCore.Tope

/-!
# Core Syntax of Stratified Rzk (with Free-Standing Restrictions & Modality Hooks)

Third layer of the 3-layer architecture (`Ξ | Φ | Γ ⊢ t : A`).
-/

namespace RzkCore

/-- Modalities appearing in extended Rzk (`rzk-shott/src/triangulated`). -/
inductive Modality where
  | id : Modality
  | flat : Modality
  | op : Modality
  deriving Repr, DecidableEq

/-- Core syntax for types and terms (unified raw AST prior to elaboration / checking). -/
inductive Expr where
  | var : Nat → Expr
  | univ : Level → Expr
  /-- Ordinary Unit, its inhabitant, and elimination of an empty tope context. -/
  | unitType
  | unit
  | recBot
  /-- Two guarded branches of a term-level tope elimination. -/
  | recOr : Tope → Expr → Tope → Expr → Expr
  | pi : Expr → Expr → Expr
  | lam : Expr → Expr → Expr
  | app : Expr → Expr → Expr
  | sigma : Expr → Expr → Expr
  | pair : Expr → Expr → Expr
  | fst : Expr → Expr
  | snd : Expr → Expr
  | id : Expr → Expr → Expr → Expr
  | refl : Expr → Expr
  /-- Based path induction. The motive binds an endpoint followed by a path. -/
  | idElim : Expr → Expr → Expr → Expr → Expr → Expr → Expr
  | shapePi : Cube → Tope → Expr → Expr
  | shapeLam : Cube → Tope → Expr → Expr
  | shapeApp : Expr → CubeTerm → Expr
  /-- Rzk's free-standing restriction type `A [ φ ↦ a ]`. -/
  | restrict : Expr → Tope → Expr → Expr
  /-- Explicit coercion witness (elaborated target for CCTT coercive subtyping). -/
  | coerce : Expr → Expr → Expr → Expr
  /-- Modality wrapper (`♭ A`, `ᵒᵖ A`) for the triangulated / diruniv extension. -/
  | modal : Modality → Expr → Expr
  | modIntro : Modality → Expr → Expr
  deriving Repr, DecidableEq

/-- Dependent type context `Γ` with optional modality annotations per variable. -/
abbrev TyCtx := List (Modality × Expr)

/-- Full 3-layer context `Ξ | Φ | Γ`. -/
structure Context where
  cubes : CubeCtx
  topes : TopeCtx
  types : TyCtx
  deriving Repr, DecidableEq

end RzkCore
