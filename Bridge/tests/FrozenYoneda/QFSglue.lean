import QFR
open CategoryTheory Limits
universe v u
namespace QFSglue
theorem joint {C : Type u} [Category.{v} C] {O D A B E X : C}
    (i : O ⟶ D) (v : O ⟶ A) [HasPushout i v] (m : D ⟶ B) (j : A ⟶ B) (comm : i ≫ m = v ≫ j)
    (p : E ⟶ X) (bot : B ⟶ X) (F : D ⟶ E) (g : A ⟶ E)
    (agree : i ≫ F = v ≫ g) (fbase : F ≫ p = m ≫ bot) (gbase : g ≫ p = j ≫ bot)
    (h : HasLiftingProperty ((IsPushout.of_hasPushout i v).desc m j comm) p) :
    ∃ l : B ⟶ E, l ≫ p = bot ∧ m ≫ l = F ∧ j ≫ l = g := by
  let b := IsPushout.of_hasPushout i v
  let w := b.desc F g agree
  let t := b.desc m j comm
  have sq : CommSq w t p bot := by
    constructor
    apply b.hom_ext
    · simpa only [w,t,b.inl_desc_assoc] using fbase
    · simpa only [w,t,b.inr_desc_assoc] using gbase
  refine ⟨sq.lift,sq.fac_right,?_,?_⟩
  · calc m ≫ sq.lift = (pushout.inl i v ≫ t) ≫ sq.lift := by rw [show pushout.inl i v ≫ t = m from b.inl_desc _ _ _]
         _ = F := by rw [Category.assoc,sq.fac_left]; exact b.inl_desc _ _ _
  · calc j ≫ sq.lift = (pushout.inr i v ≫ t) ≫ sq.lift := by rw [show pushout.inr i v ≫ t = j from b.inr_desc _ _ _]
         _ = g := by rw [Category.assoc,sq.fac_left]; exact b.inr_desc _ _ _
end QFSglue
