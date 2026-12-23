import NativeYonedaClassicalControl
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.Classical.Squares
open NerveRigidity
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev I := (Δ[1] : SSet.{u})
abbrev bottom : (I ⊗ I) _⦋1⦌ := (gen 1,ct 1 (0:Fin 2))
abbrev top : (I ⊗ I) _⦋1⦌ := (gen 1,ct 1 (1:Fin 2))
abbrev left : (I ⊗ I) _⦋1⦌ := (ct 1 (0:Fin 2),gen 1)
abbrev right : (I ⊗ I) _⦋1⦌ := (ct 1 (1:Fin 2),gen 1)
abbrev diag : (I ⊗ I) _⦋1⦌ := (gen 1,gen 1)
abbrev lo : (I ⊗ I) _⦋2⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1),
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
abbrev hi : (I ⊗ I) _⦋2⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0),
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1))
private theorem facesLo : (I.{u} ⊗ I).δ 2 lo = bottom ∧ (I.{u} ⊗ I).δ 0 lo = right ∧ (I.{u} ⊗ I).δ 1 lo = diag := by
  refine ⟨?_,?_,?_⟩ <;> apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide
private theorem facesHi : (I.{u} ⊗ I).δ 2 hi = left ∧ (I.{u} ⊗ I).δ 0 hi = top ∧ (I.{u} ⊗ I).δ 1 hi = diag := by
  refine ⟨?_,?_,?_⟩ <;> apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide
variable {C : Type u} [SmallCategory C]
theorem triangle {x y z : C} (F : (nerve C) _⦋2⦌) (f : x ⟶ y) (g : y ⟶ z)
    (h₂ : (nerve C).δ 2 F = ComposableArrows.mk₁ f) (h₀ : (nerve C).δ 0 F = ComposableArrows.mk₁ g) :
    (nerve C).δ 1 F = ComposableArrows.mk₁ (f ≫ g) := by
  have eq : F = ComposableArrows.mk₂ f g := by
    apply ComposableArrows.ext₂_of_arrow
    · rw [nerve.δ₂_two] at h₂
      exact ComposableArrows.arrowEquiv.symm.injective h₂
    · rw [nerve.δ₂_zero] at h₀
      exact ComposableArrows.arrowEquiv.symm.injective h₀
  rw [eq,nerve.δ₁_mk₂_eq]
theorem paste (P : I ⊗ I ⟶ nerve C) {a b c d : C}
    (f : a ⟶ b) (g : b ⟶ d) (h : a ⟶ c) (k : c ⟶ d)
    (hb : P.app _ bottom = ComposableArrows.mk₁ f) (hr : P.app _ right = ComposableArrows.mk₁ g)
    (hl : P.app _ left = ComposableArrows.mk₁ h) (ht : P.app _ top = ComposableArrows.mk₁ k) :
    f ≫ g = h ≫ k := by
  have face {T : (I ⊗ I) _⦋2⦌} {D : (I ⊗ I) _⦋1⦌} (i : Fin 3) (w : (I.{u} ⊗ I).δ i T = D) :
      (nerve C).δ i (P.app _ T) = P.app _ D :=
    (P.naturality_apply (SimplexCategory.δ i).op T).symm.trans (congrArg (P.app _) w)
  have one := triangle (P.app _ lo) f g ((face 2 facesLo.1).trans hb) ((face 0 facesLo.2.1).trans hr)
  have two := triangle (P.app _ hi) h k ((face 2 facesHi.1).trans hl) ((face 0 facesHi.2.1).trans ht)
  rw [face 1 facesLo.2.2] at one
  rw [face 1 facesHi.2.2] at two
  rw [← Arrow.mk_inj]
  exact ComposableArrows.arrowEquiv.symm.injective (one.symm.trans two)
end
end NativeYoneda.Staged.Classical.Squares
#print axioms NativeYoneda.Staged.Classical.Squares.paste
