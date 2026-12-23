import QGV
open CategoryTheory Limits Opposite
open scoped Simplicial
open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open RzkSource.C1
open LeanFormalizations.CompleteSegalSpaces
namespace QGZ
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- This is a bounded reader for the actual *outer* dependent function binder,
rather than an evaluator taking any candidate map as an argument. The family
space is specified by the coherent represented-family environment. -/
inductive Lam (l m : Nat) : Term 0 3 → Type where
  | mk {t : Term 0 4} (app : QFG.Spine l m t) : Lam l m (.lam (YonedaEvaluation.result l m) t)
def original (l m : Nat) : Lam l m (YonedaEvaluation.term l m) := .mk (QFG.bodySpine l m)
theorem kernel_typed (l m : Nat) :
    CheckedTyping (YonedaEvaluation.context l m) (YonedaEvaluation.term l m) (YonedaEvaluation.type l m) :=
  YonedaEvaluation.checked l m
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
abbrev A := verticalSliceMappingSpace p (covariantRepresentableProjection X a)
def onTests {l m : Nat} {t : Term 0 3} (s : Lam l m t) :
    CategoryTheory.yoneda.obj (A p a) ⟶ CategoryTheory.yoneda.obj (QFN.Fiber p a) := by
  cases s with | mk body =>
    exact { app := fun K => ↾fun φ => QFG.realize p a K.unop φ body
            naturality := by
              intro K L r; apply ConcreteCategory.hom_ext; intro φ
              change QFG.realize p a L.unop (r.unop ≫ φ) body = r.unop ≫ QFG.realize p a K.unop φ body
              rw [QFG.comparison,QFG.comparison,Category.assoc] }
def denote {l m : Nat} {t : Term 0 3} (s : Lam l m t) : A p a ⟶ QFN.Fiber p a :=
  CategoryTheory.yoneda.preimage (onTests p a s)
theorem beta {l m : Nat} {t : Term 0 4} (body : QFG.Spine l m t)
    {K : SSet.{u}} (φ : K ⟶ A p a) :
    φ ≫ denote p a (.mk body) = QFG.realize p a K φ body := by
  have h := CategoryTheory.yoneda.map_preimage (onTests p a (.mk body))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op K)) φ
theorem original_map (l m : Nat) :
    denote p a (original l m) = covariantYonedaEvaluation p a := by
  have h := beta p a (QFG.bodySpine l m) (𝟙 (A p a))
  rw [Category.id_comp,QFG.map_eq] at h; exact h
theorem unique {l m : Nat} {t : Term 0 4} (body : QFG.Spine l m t) (g : A p a ⟶ QFN.Fiber p a)
    (h : ∀ (K : SSet.{u}) (φ : K ⟶ A p a), φ ≫ g = QFG.realize p a K φ body) :
    g = denote p a (.mk body) := by
  have e := (h _ (𝟙 _)).trans (beta p a body (𝟙 _)).symm
  simpa only [Category.id_comp] using e
theorem full_lambda {l m : Nat} (hp : IsReedyLeftFibration p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (denote p a (original l m)) := by
  rw [original_map]; exact QGV.evaluation p hp a
#print axioms kernel_typed
#print axioms beta
#print axioms original_map
#print axioms unique
#print axioms full_lambda
end
end QGZ
