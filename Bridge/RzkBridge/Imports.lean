import LeanFormalizations.CompleteSegalSpaces.Basic
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import Semantics.Comprehension

/-!
# Imports for the Reedy model and transport

The concrete simplicial spaces use the analytic foundation's
`SimplicialObject SSet`, with the horizontal and vertical functor laws. The
core-side comprehension interface is independent of the choice of model.
-/

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

universe u

example (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    X.map (𝟙 n) = 𝟙 (X.obj n) :=
  X.map_id n

example (X : SimplicialObject SSet.{u}) {m n k : SimplexCategoryᵒᵖ}
    (f : m ⟶ n) (g : n ⟶ k) :
    X.map (f ≫ g) = X.map f ≫ X.map g :=
  X.map_comp f g

example {P X Z Y : BisimplicialSet.{u}}
    {a : P ⟶ X} {p : P ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (square : IsPullback a p f g) (hf : IsReedyFibration f) : IsReedyFibration p :=
  isReedyFibration_of_isPullback square hf

#check Semantics.Comprehension.reindex_generic_pair
