/-!
# Cube Layer (`Ξ`) of Rzk Core

First layer of the 3-layer RSTT / Rzk architecture:
`Type/Term --π₁--> Tope --π₀--> Cube`.
Supports the directed interval `2` (`𝕀`), unit cube `1`, and cube products.
-/

namespace RzkCore

/-- Cube sorts (simplicial / cubical base objects). -/
inductive Cube where
  | unit : Cube
  | interval : Cube
  | prod : Cube → Cube → Cube
  deriving Repr, DecidableEq

/-- Cube context `Ξ` represented via de Bruijn levels / list of cube sorts. -/
abbrev CubeCtx := List Cube

/-- Cube terms `Ξ ⊢ t : I`. -/
inductive CubeTerm where
  | var : Nat → CubeTerm
  | star : CubeTerm
  | zero : CubeTerm
  | one : CubeTerm
  | pair : CubeTerm → CubeTerm → CubeTerm
  | fst : CubeTerm → CubeTerm
  | snd : CubeTerm → CubeTerm
  deriving Repr, DecidableEq

/-- Cube typing judgment `Ξ ⊢ t : I`. -/
inductive CubeTyping : CubeCtx → CubeTerm → Cube → Prop where
  | var {Ξ : CubeCtx} {i : Nat} {I : Cube} :
      Ξ[i]? = some I → CubeTyping Ξ (.var i) I
  | star {Ξ : CubeCtx} :
      CubeTyping Ξ .star .unit
  | zero {Ξ : CubeCtx} :
      CubeTyping Ξ .zero .interval
  | one {Ξ : CubeCtx} :
      CubeTyping Ξ .one .interval
  | pair {Ξ : CubeCtx} {t₁ t₂ : CubeTerm} {I J : Cube} :
      CubeTyping Ξ t₁ I → CubeTyping Ξ t₂ J →
      CubeTyping Ξ (.pair t₁ t₂) (.prod I J)
  | fst {Ξ : CubeCtx} {t : CubeTerm} {I J : Cube} :
      CubeTyping Ξ t (.prod I J) → CubeTyping Ξ (.fst t) I
  | snd {Ξ : CubeCtx} {t : CubeTerm} {I J : Cube} :
      CubeTyping Ξ t (.prod I J) → CubeTyping Ξ (.snd t) J

end RzkCore
