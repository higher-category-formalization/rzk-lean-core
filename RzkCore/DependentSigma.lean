import RzkCore.DependentPi

/-!
# Ordinary dependent sums

The second projection synthesizes the family at the first projection.
When the argument is a pair, the second component was originally checked
at the first component. The first projection's typed computation induces
a conversion between those two fibers.
-/

namespace RzkCore

/-- The contractum of the second projection inhabits its synthesized fiber. -/
theorem Derivable.sigmaSndBetaRhs {limits : UniverseLimits} {Γ : Context} {A B a b : Expr}
    {l k : Level} (hA : Derivable limits (.isType Γ A l))
    (hB : Derivable limits (.isType (Γ.withTerm A) B k))
    (ha : Derivable limits (.hasType Γ a A))
    (hb : Derivable limits (.hasType Γ b (B.substTerm Γ.cubes (TermSubst.single a))))
    (hsB : B.checkScope Γ.cubes (Γ.types.length + 1) = true)
    (hsa : a.checkScope Γ.cubes Γ.types.length = true)
    (hsb : b.checkScope Γ.cubes Γ.types.length = true) :
    Derivable limits (.hasType Γ b (B.substTerm Γ.cubes (TermSubst.single (.fst (.pair a b))))) := by
  have hp := Derivable.sigmaPair hA hB ha hb
  have hfst := Derivable.sigmaFst hp
  have hsfst : (Expr.fst (.pair a b)).checkScope Γ.cubes Γ.types.length = true := by
    simp [Expr.checkScope, hsa, hsb]
  have formed := hB.substTerm (CheckedTermSubst.single hfst hsfst)
  have fibers := Derivable.familyCongr hA hB hfst ha (Derivable.sigmaFstBeta hp ha) hsB hsfst hsa
  exact .sigmaSndConvert hb formed fibers

/-- Second projection computation at the fiber synthesized before reduction. -/
theorem Derivable.sigmaPairSndBeta {limits : UniverseLimits} {Γ : Context} {A B a b : Expr}
    {l k : Level} (hA : Derivable limits (.isType Γ A l))
    (hB : Derivable limits (.isType (Γ.withTerm A) B k))
    (ha : Derivable limits (.hasType Γ a A))
    (hb : Derivable limits (.hasType Γ b (B.substTerm Γ.cubes (TermSubst.single a))))
    (hsB : B.checkScope Γ.cubes (Γ.types.length + 1) = true)
    (hsa : a.checkScope Γ.cubes Γ.types.length = true)
    (hsb : b.checkScope Γ.cubes Γ.types.length = true) :
    Derivable limits (.convTerm Γ (.snd (.pair a b)) b
      (B.substTerm Γ.cubes (TermSubst.single (.fst (.pair a b))))) :=
  .sigmaSndBeta (.sigmaPair hA hB ha hb) (.sigmaSndBetaRhs hA hB ha hb hsB hsa hsb)

end RzkCore
