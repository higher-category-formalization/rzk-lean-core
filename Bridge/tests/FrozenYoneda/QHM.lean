import QHK
import QGD
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHM
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev K := QHI.code
/-- Restriction from the codiscrete ordinal to its ordered spine of vertices. -/
def restrictK : ordinalGroupoidSingular.obj K ⟶ K where
  app d := ↾ fun f => SSet.yonedaEquiv ((simplexToOrdinalGroupoid.app d.unop) ≫ f)
  naturality {d e} α := by
    apply ConcreteCategory.hom_ext; intro f
    let g : ordinalGroupoidNerve.obj d.unop ⟶ K := f
    change SSet.yonedaEquiv (simplexToOrdinalGroupoid.app e.unop ≫ ordinalGroupoidNerve.map α.unop ≫ g) =
      K.map α.unop.op (SSet.yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ g))
    rw [SSet.yonedaEquiv_naturality,← Category.assoc,← simplexToOrdinalGroupoid.naturality α.unop,Category.assoc]
/-- An *unordered* tuple of vertices of the codiscrete ordinal can be used to
pull back an alternating cocycle. No extension property for arbitrary Kan
complexes is assumed. -/
def extendCocycle {n : SimplexCategory} (c : K.obj (op n)) : ordinalGroupoidNerve.obj n ⟶ K where
  app d := ↾ fun t => QHI.reindex (fun i => (t.obj i).as.down) c
  naturality {_ _} _ := by apply ConcreteCategory.hom_ext; intro t; rfl
def unfoldK : K ⟶ ordinalGroupoidSingular.obj K where
  app d := ↾ fun c => extendCocycle c
  naturality {_ _} _ := by apply ConcreteCategory.hom_ext; intro c; rfl
theorem split : unfoldK ≫ restrictK = 𝟙 K := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro c; rfl
abbrev X := QFT.X 1
abbrev a := QFT.root 1
abbrev L := coherentNerve.obj K
abbrev p : X ⊗ L ⟶ X := fst X L
abbrev F := QFN.Fiber p a
theorem left : IsReedyLeftFibration p := by
  have : K.KanComplex := QHK.kan
  let q : L ⟶ QFT.X 0 := vertexObjectIsTerminal.from L
  have hq := QGA.coherent_left K vertexObjectIsTerminal q
  let h := IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct X L) vertexObjectIsTerminal
  exact QFJ.baseChange h.flip hq
def proj : F ⟶ L.obj (op ⦋0⦌) := pullback.fst _ _ ≫ (snd X L).app _
def row : F ≅ ordinalGroupoidSingular.obj K := by
  have : IsIso proj := by
    apply isIso_of_yoneda_map_bijective; intro T
    exact (QFK.fiberEquiv X a T (L.obj (op ⦋0⦌))).bijective
  exact asIso proj ≪≫ (horizontalWeightedLimitStdSimplex L 0).symm ≪≫
    coherentNerveWeightedLimitIso (Δ[0] : SSet.{0}) K ≪≫
    ordinalGroupoidSingular.mapIso (QGC.pointWeight K)
def i : K ⟶ F := unfoldK ≫ row.inv
def r : F ⟶ K := row.hom ≫ restrictK
theorem retr : i ≫ r = 𝟙 K := by simp [i,r,split]
theorem fiberKan : F.KanComplex := kanComplex_covariantYonedaFiber left.1 a
#print axioms retr
#print axioms left
#print axioms fiberKan
end
end QHM
