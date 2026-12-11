import RzkCore.UnitAndBottom

/-!
# Two-branch tope elimination

A coverage certificate establishes that the union contains the current
domain. Each branch has a judgment under its own guard, and the two
branches have a typed equality under both guards.
-/

namespace RzkCore

/-- Replay the coverage certificate in the context of the eliminator. -/
theorem Derivable.recOrOfCert {limits : UniverseLimits} {ctx : Context} {A a b : Expr}
    {φ ψ : Tope} {l : Level} {c : TopeCert}
    (hA : Derivable limits (.isType ctx A l))
    (ha : Derivable limits (.hasType (ctx.withFace φ) a A))
    (hb : Derivable limits (.hasType (ctx.withFace ψ) b A))
    (hEq : Derivable limits (.convTerm ((ctx.withFace φ).withFace ψ) a b A))
    (hc : verifyTopeCert ctx.cubes ctx.topes c (.disj φ ψ) = true) :
    Derivable limits (.hasType ctx (.recOr φ a ψ b) A) :=
  .recOr hA ha hb hEq (verifyTopeCert_sound hc)

end RzkCore
