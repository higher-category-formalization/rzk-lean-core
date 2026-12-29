import RzkBridge.OrdinalIdentity

/-!
# Maps of selected vertical path displays

A map of displays acts on the actual chosen path displays with specified
endpoints. Generalized paths are read as the original cylinders followed by
that map. This gives the geometric map underlying the `ap` comparison for
sHoTT `01-paths`.
-/

open CategoryTheory MonoidalCategory Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay (Over precompose)

namespace RzkBridge.OrdinalPathMap

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {μ : Cardinal.{u}} {Γ T : BisimplicialSet.{u}}
variable {A B C : RealizedTable μ μ Γ}
variable (hμ : μ.IsInaccessible)
variable (f : A.Hom B)
variable (a b : Section (ordinalSplit μ) A) (c d : Section (ordinalSplit μ) B)
variable (h₀ : a.val ≫ f.val = c.val) (h₁ : b.val ≫ f.val = d.val)

private def mapBody (τ : T ⟶ Γ) (p : VerticalPath.Body A a b τ) :
    VerticalPath.Body B c d τ := by
  refine ⟨p.val ≫ f.val, ?_, ?_, ?_⟩
  · rw [Category.assoc, f.property, p.property.1]
  · rw [← Category.assoc, p.property.2.1, Category.assoc, h₀]
  · rw [← Category.assoc, p.property.2.2, Category.assoc, h₁]

private def generic (a b : Section (ordinalSplit μ) A) :
    let F := VerticalPath.form A a b hμ
    Over F.display.proj F.display.proj :=
  ⟨𝟙 _, Category.id_comp _⟩

/-- The actual map of the two chosen path displays over the base. -/
def map : (VerticalPath.form A a b hμ).Hom (VerticalPath.form B c d hμ) := by
  let τ := (VerticalPath.form A a b hμ).display.proj
  let p := VerticalPath.pathsOver A a b hμ τ (generic hμ a b)
  let q := (VerticalPath.pathsOver B c d hμ τ).symm (mapBody f a b c d h₀ h₁ τ p)
  exact ⟨q.val, q.property⟩

/-- Generalized paths act by composition with the map of the displays. -/
def atTest (τ : T ⟶ Γ) (p : Over (VerticalPath.form A a b hμ).display.proj τ) :
    Over (VerticalPath.form B c d hμ).display.proj τ :=
  ⟨p.val ≫ (map hμ f a b c d h₀ h₁).val,
    by rw [Category.assoc, (map hμ f a b c d h₀ h₁).property, p.property]⟩

private theorem map_on_generic :
    let τ := (VerticalPath.form A a b hμ).display.proj
    let m := map hμ f a b c d h₀ h₁
    (VerticalPath.pathsOver B c d hμ τ ⟨m.val, m.property⟩).val =
      (VerticalPath.pathsOver A a b hμ τ (generic hμ a b)).val ≫ f.val := by
  intro τ m
  exact congrArg Subtype.val ((VerticalPath.pathsOver B c d hμ τ).apply_symm_apply _)

/-- The readback postcomposes the same cylinder at any generalized test. -/
theorem atTest_cylinder (τ : T ⟶ Γ)
    (p : Over (VerticalPath.form A a b hμ).display.proj τ) :
    (VerticalPath.pathsOver B c d hμ τ (atTest hμ f a b c d h₀ h₁ τ p)).val =
      (VerticalPath.pathsOver A a b hμ τ p).val ≫ f.val := by
  obtain ⟨g, rfl⟩ := p
  let τ₀ := (VerticalPath.form A a b hμ).display.proj
  let m := map hμ f a b c d h₀ h₁
  let q : Over (VerticalPath.form B c d hμ).display.proj τ₀ := ⟨m.val, m.property⟩
  have hgeneric : precompose (generic hμ a b) g = (⟨g, rfl⟩ : Over τ₀ (g ≫ τ₀)) :=
    Subtype.ext (Category.comp_id _)
  change (VerticalPath.pathsOver B c d hμ (g ≫ τ₀) (precompose q g)).val = _
  rw [VerticalPath.pathsOver_precompose, map_on_generic hμ f a b c d h₀ h₁, ← Category.assoc,
    ← VerticalPath.pathsOver_precompose, hgeneric]

/-- Reading the actual generic cylinder determines the map of displays. -/
theorem map_unique (m : (VerticalPath.form A a b hμ).Hom (VerticalPath.form B c d hμ))
    (read : let τ := (VerticalPath.form A a b hμ).display.proj
      (VerticalPath.pathsOver B c d hμ τ ⟨m.val, m.property⟩).val =
        (VerticalPath.pathsOver A a b hμ τ ⟨𝟙 _, Category.id_comp _⟩).val ≫ f.val) :
    m = map hμ f a b c d h₀ h₁ := by
  let τ := (VerticalPath.form A a b hμ).display.proj
  let n := map hμ f a b c d h₀ h₁
  let e := VerticalPath.pathsOver B c d hμ τ
  have eq : (⟨m.val, m.property⟩ : Over (VerticalPath.form B c d hμ).display.proj τ) =
      ⟨n.val, n.property⟩ :=
    e.injective (Subtype.ext (read.trans (map_on_generic hμ f a b c d h₀ h₁).symm))
  exact Subtype.ext (congrArg Subtype.val eq)

/-- The identity display map induces the identity on the chosen path display. -/
theorem map_id (a b : Section (ordinalSplit μ) A) :
    map hμ ((ordinalSplit μ).idTyHom A) a b a b (Category.comp_id _) (Category.comp_id _) =
      (ordinalSplit μ).idTyHom (VerticalPath.form A a b hμ) := by
  symm
  apply map_unique
  exact (Category.comp_id _).symm

/-- The chosen path maps compose with the same supplied endpoint equations. -/
theorem map_comp (g : B.Hom C) (e k : Section (ordinalSplit μ) C)
    (j₀ : c.val ≫ g.val = e.val) (j₁ : d.val ≫ g.val = k.val) :
    map hμ ((ordinalSplit μ).compTyHom g f) a b e k
      (by change a.val ≫ f.val ≫ g.val = e.val; rw [← Category.assoc, h₀, j₀])
      (by change b.val ≫ f.val ≫ g.val = k.val; rw [← Category.assoc, h₁, j₁]) =
    (ordinalSplit μ).compTyHom (map hμ g c d e k j₀ j₁) (map hμ f a b c d h₀ h₁) := by
  symm
  apply map_unique
  let τ := (VerticalPath.form A a b hμ).display.proj
  let p := generic hμ a b
  let q := atTest hμ f a b c d h₀ h₁ τ p
  let r := atTest hμ g c d e k j₀ j₁ τ q
  let u := map hμ f a b c d h₀ h₁
  let v := map hμ g c d e k j₀ j₁
  let m := (ordinalSplit μ).compTyHom v u
  let w : Over (VerticalPath.form C e k hμ).display.proj τ := ⟨m.val, m.property⟩
  have hw : w = r := Subtype.ext (by
    change u.val ≫ v.val = (𝟙 _ ≫ u.val) ≫ v.val
    rw [Category.id_comp])
  change (VerticalPath.pathsOver C e k hμ τ w).val =
    (VerticalPath.pathsOver A a b hμ τ p).val ≫ f.val ≫ g.val
  rw [hw, atTest_cylinder hμ g c d e k j₀ j₁ τ q,
    atTest_cylinder hμ f a b c d h₀ h₁ τ p, Category.assoc]

/-- The actual reflexive path maps to the actual reflexive path. -/
theorem atTest_refl (a : Section (ordinalSplit μ) A) (c : Section (ordinalSplit μ) B)
    (h : a.val ≫ f.val = c.val) :
    atTest hμ f a a c c h h (𝟙 Γ) (VerticalPath.refl A a hμ) = VerticalPath.refl B c hμ := by
  apply (VerticalPath.sections B c c hμ).injective
  apply Subtype.ext
  change (VerticalPath.pathsOver B c c hμ (𝟙 Γ) (atTest hμ f a a c c h h (𝟙 Γ)
    (VerticalPath.refl A a hμ))).val = _
  rw [atTest_cylinder]
  change (VerticalPath.sections A a a hμ (VerticalPath.refl A a hμ)).val ≫ f.val = _
  rw [VerticalPath.sections_refl, VerticalPath.sections_refl, Category.assoc, h]

end

end RzkBridge.OrdinalPathMap
