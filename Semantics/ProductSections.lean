import Semantics.DependentTypes
import Semantics.ShapeProducts

/-!
# Detection of product equality by generalized arguments

Apply the weakened functions to the generic argument. In split comprehension
this is the diagonal over the projection. For guarded bisimplicial products
it is the second projection of the actual guarded pullback. Both arguments
are available even when no argument exists over the original context.

These results concern sections. A realization of an evaluation algebra
still has to relate its values and assignments to these sections.
-/

namespace Semantics.DependentProducts

variable {M : SplitComprehensionCat} {P : Comprehension M} (D : DependentProducts P)
  {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}

private theorem cancelTransport {Δ : M.Ctx} {T U : M.Ty Δ} {a b : Section M T}
    {e : T = U} (h : a.transport e = b.transport e) : a = b := by
  cases e
  exact h

/-- Two functions over a context agree if their weakened applications
agree on every generalized argument of the same domain. -/
theorem eq_iff_apply (f g : Section M (D.form A B)) :
    f = g ↔ ∀ {Δ : M.Ctx} (σ : M.Subst Δ Γ) (a : Section M (M.reindexTy σ A)),
      D.apply ((P.reindex σ f).transport (D.form_reindex σ A B)) a =
      D.apply ((P.reindex σ g).transport (D.form_reindex σ A B)) a := by
  constructor
  · rintro rfl
    intros
    rfl
  · intro h
    have e := h (M.proj A) (P.generic A)
    rw [apply, apply, D.body_reindex, D.body_reindex, ← P.reindex_comp, ← P.reindex_comp] at e
    have v := cancelTransport e
    change P.reindex (P.pair (M.proj A) A (P.generic A)).val (D.body f) =
      P.reindex (P.pair (M.proj A) A (P.generic A)).val (D.body g) at v
    rw [P.pair_generic] at v
    have hbody := congrArg (fun a => Section.transport (M.reindexTy_id B) a) v
    rw [P.reindex_id, P.reindex_id] at hbody
    exact (D.intro_body f).symm.trans ((congrArg D.intro hbody).trans (D.intro_body g))

end Semantics.DependentProducts

namespace Semantics.RestrictionModel.ShapeProduct

universe u

variable {Γ X : BisimplicialSet.{u}} {J : Display Γ} {A : Display J.total}
  (laws : Γ.IsDiagram) {σ : BisimplicialHom X Γ} (xlaws : X.IsDiagram)

local notation "Jₓ" => J.pullback σ xlaws

/-- The generic guarded application reads the whole body. -/
theorem applyAt_generic (b : DisplaySection (shapeProduct laws J A) σ) :
    applyAt laws (Display.laws Jₓ) (b.precompose (Display.proj Jₓ))
      (argumentBase (J := J) (σ := σ) xlaws) (fun _ _ z => z.2) = eval laws xlaws b := by
  apply DisplaySection.ext
  intros
  rfl

include xlaws in
/-- Application on all generalized guarded arguments detects equality.
Only the generic instance of the right-hand side is needed in the proof. -/
theorem eq_iff_applyAt (b c : DisplaySection (shapeProduct laws J A) σ) :
    b = c ↔ ∀ {Z : BisimplicialSet.{u}} (zlaws : Z.IsDiagram)
      (τ : BisimplicialHom Z X) (t : BisimplicialHom Z J.total)
      (h : ∀ p q z, J.proj.app p q (t.app p q z) = (σ.comp τ).app p q z),
      applyAt laws zlaws (b.precompose τ) t h = applyAt laws zlaws (c.precompose τ) t h := by
  constructor
  · rintro rfl
    intros
    rfl
  · intro h
    have e := h (Display.laws Jₓ) (Display.proj Jₓ)
      (argumentBase (J := J) (σ := σ) xlaws) (fun _ _ z => z.2)
    rw [applyAt_generic, applyAt_generic] at e
    exact (intro_eval laws xlaws b).symm.trans
      ((congrArg (intro laws xlaws) e).trans (intro_eval laws xlaws c))

end Semantics.RestrictionModel.ShapeProduct
