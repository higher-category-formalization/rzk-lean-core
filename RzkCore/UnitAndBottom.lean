import RzkCore.DependentPi

/-!
# Ordinary Unit and empty-face elimination

Ordinary Unit has its own type and inhabitant in the term layer.
A recBOT expression checks against a formed type and a checked
contradiction among the ambient tope assumptions.
-/

namespace RzkCore

/-- Replay the local contradiction certificate before using empty-face elimination. -/
theorem Derivable.recBotOfCert {limits : UniverseLimits} {ctx : Context} {A : Expr}
    {l : Level} {c : TopeCert} (hA : Derivable limits (.isType ctx A l))
    (h : verifyTopeCert ctx.cubes ctx.topes c .bot = true) :
    Derivable limits (.hasType ctx .recBot A) :=
  .recBot hA (verifyTopeCert_sound h)

end RzkCore
