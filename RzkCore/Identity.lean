import RzkCore.DependentPi

/-!
# Homogeneous identity and based induction

The motive lives over an endpoint and a proof of its identity with a
fixed anchor. A path instantiates those two variables together.
-/

namespace RzkCore

/-- The elimination result is a type at the motive's classifier. -/
theorem Derivable.idMotiveInstance {limits : UniverseLimits} {Γ : Context} {A a B y p : Expr}
    {l k : Level} (hId : Derivable limits (.isType (Γ.withTerm A) (A.pathBinder a) l))
    (hScope : (A.pathBinder a).checkScope Γ.cubes (Γ.types.length + 1) = true)
    (hB : Derivable limits (.isType (Γ.withPath A a) B k))
    (hy : Derivable limits (.hasType Γ y A)) (hp : Derivable limits (.hasType Γ p (.id A a y)))
    (hsy : y.checkScope Γ.cubes Γ.types.length = true) (hsp : p.checkScope Γ.cubes Γ.types.length = true) :
    Derivable limits (.isType Γ (B.substTerm Γ.cubes (TermSubst.forPath y p)) k) :=
  hB.substTerm (CheckedTermSubst.forPath hId hScope hy hp hsy hsp)

end RzkCore
