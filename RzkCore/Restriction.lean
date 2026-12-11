import RzkCore.DependentPi

/-!
# Single-face restrictions

A free-standing restriction has an ambient face. Its boundary is checked
in that face context. The canonical forgetful morphism is recorded in
the subtyping judgment, and its application is an explicit coerced term.
-/

namespace RzkCore

/-- An ambient section checks at the restriction whose boundary is that section. -/
theorem Derivable.restrictSelf {limits : UniverseLimits} {Γ : Context} {A a : Expr}
    {φ : Tope} {l : Level} (hA : Derivable limits (.isType Γ A l))
    (ha : Derivable limits (.hasType Γ a A)) (hs : φ.checkScope Γ.cubes = true) :
    Derivable limits (.hasType Γ a (.restrict A φ a)) :=
  let localTyping := ha.assumeFace hs
  .restrictIntro (.restrictForm hA localTyping) ha (.termRefl localTyping)

/-- Type the explicit application of the canonical forgetful witness. -/
theorem Derivable.restrictForgetApply {limits : UniverseLimits} {Γ : Context} {A a t : Expr}
    {φ : Tope} {l : Level} (hA : Derivable limits (.isType Γ A l))
    (ha : Derivable limits (.hasType (Γ.withFace φ) a A))
    (ht : Derivable limits (.hasType Γ t (.restrict A φ a))) :
    Derivable limits (.hasType Γ (.coerce (.lam (.restrict A φ a) (.var 0)) A t) A) :=
  .coerceApp (.restrictForget (.restrictForm hA ha)) hA ht

/-- A term checked on a face is typed in the ambient context when that
context entails the face. -/
theorem Derivable.dischargeFace {limits : UniverseLimits} {Γ : Context} {A a : Expr}
    {φ : Tope} (hctx : CheckedContext limits Γ)
    (ha : Derivable limits (.hasType (Γ.withFace φ) a A))
    (hφ : TopeEntails Γ.cubes Γ.topes φ) :
    Derivable limits (.hasType Γ a A) := by
  apply ha.refineTopes hctx.topeScope
  intro ψ hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hφ
  · exact .assume hm

/-- When the ambient topes entail the face, its boundary inhabits the ambient type. -/
theorem Derivable.restrictBoundaryRhs {limits : UniverseLimits} {Γ : Context} {A a : Expr}
    {φ : Tope} {l : Level} (hA : Derivable limits (.isType Γ A l))
    (ha : Derivable limits (.hasType (Γ.withFace φ) a A))
    (hφ : TopeEntails Γ.cubes Γ.topes φ) :
    Derivable limits (.hasType Γ a A) :=
  Derivable.dischargeFace hA.checkedContext ha hφ

end RzkCore
