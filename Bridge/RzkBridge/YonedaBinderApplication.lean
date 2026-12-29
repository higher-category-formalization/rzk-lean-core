import RzkBridge.SectionAdjunction
import RzkSource.C1.YonedaProgram
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation

/-!
# Nested bisimplicial dependent products

Two dependent products over composable indices are classified by the product
over the composite. The comparison uses the actual section adjunctions and
preserves both applications at specified arguments.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay (Over)

noncomputable section

namespace RzkBridge.DependentProduct

universe u

variable {B X A E S T : BisimplicialSet.{u}}

private theorem nestedIndexPullback (m : X ⟶ B) (r : A ⟶ X) (σ : T ⟶ B) :
    IsPullback
      (pullback.fst (pullback.snd σ m) r ≫ pullback.fst σ m)
      (pullback.snd (pullback.snd σ m) r) σ (r ≫ m) :=
  (IsPullback.of_hasPullback (pullback.snd σ m) r).paste_horiz (IsPullback.of_hasPullback σ m)

private def rebracketSections (m : X ⟶ B) (r : A ⟶ X) (q : E ⟶ A) (σ : T ⟶ B) :
    Over q (pullback.snd (pullback.snd σ m) r) ≃ Over q (pullback.snd σ (r ≫ m)) :=
  let h := nestedIndexPullback m r σ
  { toFun := fun t => ⟨h.isoPullback.inv ≫ t.val, by
      rw [Category.assoc, t.property, h.isoPullback_inv_snd]⟩
    invFun := fun t => ⟨h.isoPullback.hom ≫ t.val, by
      rw [Category.assoc, t.property, h.isoPullback_hom_snd]⟩
    left_inv := fun t => Subtype.ext (by simp)
    right_inv := fun t => Subtype.ext (by simp) }

/-- Comparison of the actual nested product with the product along the composite. -/
def nestedProductEquiv (m : X ⟶ B) (r : A ⟶ X) (q : E ⟶ A) (σ : T ⟶ B) :
    Over (proj m (proj r q)) σ ≃ Over (proj (r ≫ m) q) σ :=
  (sectionEquiv m (proj r q) σ).trans
    ((sectionEquiv r q (pullback.snd σ m)).trans
      ((rebracketSections m r q σ).trans (sectionEquiv (r ≫ m) q σ).symm))

private theorem applyLift_nestedProductEquiv (m : X ⟶ B) (r : A ⟶ X) (q : E ⟶ A) (σ : T ⟶ B)
    (h : Over (proj m (proj r q)) σ) :
    (applyLift (r ≫ m) q σ (nestedProductEquiv m r q σ h)).val =
      (nestedIndexPullback m r σ).isoPullback.inv ≫
        (applyLift r q (pullback.snd σ m) (applyLift m (proj r q) σ h)).val :=
  congrArg Subtype.val ((sectionEquiv (r ≫ m) q σ).apply_symm_apply _)

private theorem applyLift_alongPullback (r : A ⟶ X) (q : E ⟶ A) {σ : T ⟶ X} {τ : S ⟶ X}
    (f : S ⟶ T) (ht : τ = f ≫ σ) (h : Over (proj r q) σ) (k : Over (proj r q) τ)
    (hk : k.val = f ≫ h.val) (g : pullback τ r ⟶ pullback σ r)
    (hfst : g ≫ pullback.fst σ r = pullback.fst τ r ≫ f)
    (hsnd : g ≫ pullback.snd σ r = pullback.snd τ r) :
    (applyLift r q τ k).val = g ≫ (applyLift r q σ h).val := by
  subst τ
  have hk' : k = precomp r q σ f h := Subtype.ext hk
  rw [hk', apply_natural]
  change pullback.map (f ≫ σ) r σ r f (𝟙 A) (𝟙 X) _ _ ≫ (applyLift r q σ h).val =
    g ≫ (applyLift r q σ h).val
  apply congrArg (· ≫ (applyLift r q σ h).val)
  apply pullback.hom_ext
  · rw [hfst, pullback.lift_fst]
  · rw [hsnd, pullback.lift_snd, Category.comp_id]

/-- Reassociating the products commutes with restriction of the entire section. -/
theorem nestedProductEquiv_precomp (m : X ⟶ B) (r : A ⟶ X) (q : E ⟶ A) (σ : T ⟶ B)
    (h : Over (proj m (proj r q)) σ) (f : S ⟶ T) :
    nestedProductEquiv m r q (f ≫ σ) (precomp m (proj r q) σ f h) =
      precomp (r ≫ m) q σ f (nestedProductEquiv m r q σ h) := by
  let testMap := pullback.map (f ≫ σ) m σ m f (𝟙 X) (𝟙 B) (by simp) (by simp)
  have testFirst : testMap ≫ pullback.fst σ m = pullback.fst (f ≫ σ) m ≫ f :=
    pullback.lift_fst _ _ _
  have testSecond : testMap ≫ pullback.snd σ m = pullback.snd (f ≫ σ) m :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  let nestedMap := pullback.lift (pullback.fst (pullback.snd (f ≫ σ) m) r ≫ testMap)
    (pullback.snd (pullback.snd (f ≫ σ) m) r) (by rw [Category.assoc, testSecond, pullback.condition])
  have nestedFirst : nestedMap ≫ pullback.fst (pullback.snd σ m) r =
      pullback.fst (pullback.snd (f ≫ σ) m) r ≫ testMap := pullback.lift_fst _ _ _
  have nestedSecond : nestedMap ≫ pullback.snd (pullback.snd σ m) r =
      pullback.snd (pullback.snd (f ≫ σ) m) r := pullback.lift_snd _ _ _
  let flatMap := pullback.map (f ≫ σ) (r ≫ m) σ (r ≫ m) f (𝟙 A) (𝟙 B) (by simp) (by simp)
  let oldSquare := nestedIndexPullback m r σ
  let newSquare := nestedIndexPullback m r (f ≫ σ)
  have outer : (applyLift m (proj r q) (f ≫ σ) (precomp m (proj r q) σ f h)).val =
      testMap ≫ (applyLift m (proj r q) σ h).val :=
    congrArg Subtype.val (apply_natural m (proj r q) σ f h)
  have inner := applyLift_alongPullback r q testMap testSecond.symm
    (applyLift m (proj r q) σ h) (applyLift m (proj r q) (f ≫ σ) (precomp m (proj r q) σ f h))
    outer nestedMap nestedFirst nestedSecond
  have nestedFirstComp : nestedMap ≫ (pullback.fst (pullback.snd σ m) r ≫ pullback.fst σ m) =
      (pullback.fst (pullback.snd (f ≫ σ) m) r ≫ pullback.fst (f ≫ σ) m) ≫ f := by
    rw [← Category.assoc, nestedFirst, Category.assoc, testFirst, Category.assoc]
  have comparison : newSquare.isoPullback.inv ≫ nestedMap = flatMap ≫ oldSquare.isoPullback.inv := by
    apply oldSquare.hom_ext
    · rw [Category.assoc newSquare.isoPullback.inv, nestedFirstComp, ← Category.assoc newSquare.isoPullback.inv,
        newSquare.isoPullback_inv_fst, Category.assoc flatMap, oldSquare.isoPullback_inv_fst,
        show flatMap ≫ pullback.fst σ (r ≫ m) = pullback.fst (f ≫ σ) (r ≫ m) ≫ f from
          pullback.lift_fst _ _ _]
    · rw [Category.assoc newSquare.isoPullback.inv, nestedSecond, newSquare.isoPullback_inv_snd,
        Category.assoc flatMap, oldSquare.isoPullback_inv_snd,
        show flatMap ≫ pullback.snd σ (r ≫ m) = pullback.snd (f ≫ σ) (r ≫ m) from
          (pullback.lift_snd _ _ _).trans (Category.comp_id _)]
  apply (sectionEquiv (r ≫ m) q (f ≫ σ)).injective
  apply Subtype.ext
  change (applyLift (r ≫ m) q (f ≫ σ) _).val = (applyLift (r ≫ m) q (f ≫ σ) _).val
  rw [applyLift_nestedProductEquiv, inner, apply_natural]
  change newSquare.isoPullback.inv ≫ nestedMap ≫
      (applyLift r q (pullback.snd σ m) (applyLift m (proj r q) σ h)).val =
    flatMap ≫ (applyLift (r ≫ m) q σ (nestedProductEquiv m r q σ h)).val
  rw [applyLift_nestedProductEquiv, ← Category.assoc newSquare.isoPullback.inv,
    ← Category.assoc flatMap, comparison]

/-- Naturality for an arbitrary presentation of the reindexed base map. -/
theorem nestedProductEquiv_naturality (m : X ⟶ B) (r : A ⟶ X) (q : E ⟶ A)
    {σ : T ⟶ B} {τ : S ⟶ B} (h : Over (proj m (proj r q)) σ) (k : Over (proj m (proj r q)) τ)
    (f : S ⟶ T) (ht : τ = f ≫ σ) (hk : k.val = f ≫ h.val) :
    (nestedProductEquiv m r q τ k).val = f ≫ (nestedProductEquiv m r q σ h).val := by
  subst τ
  have hk' : k = precomp m (proj r q) σ f h := Subtype.ext hk
  exact (congrArg (fun t => (nestedProductEquiv m r q (f ≫ σ) t).val) hk').trans
    (congrArg Subtype.val (nestedProductEquiv_precomp m r q σ h f))

/-- Apply the actual product at a specified argument over the test. -/
def applyAtArgument (r : A ⟶ X) (q : E ⟶ A) (σ : T ⟶ X) (h : Over (proj r q) σ)
    (i : T ⟶ A) (hi : i ≫ r = σ) : Over q i :=
  ⟨pullback.lift h.val i (h.property.trans hi.symm) ≫ evaluation r q, by
    rw [Category.assoc, evaluation_over, pullback.lift_snd]⟩

private theorem applyAtArgument_along (r : A ⟶ X) (q : E ⟶ A) {σ : T ⟶ X} {τ : S ⟶ X}
    (h : Over (proj r q) σ) (k : Over (proj r q) τ)
    (g : S ⟶ T) (i : S ⟶ A) (hi : i ≫ r = τ) (hg : g ≫ σ = i ≫ r)
    (hk : k.val = g ≫ h.val) :
    (applyAtArgument r q τ k i hi).val = pullback.lift g i hg ≫ (applyLift r q σ h).val := by
  unfold applyAtArgument applyLift
  change pullback.lift k.val i _ ≫ evaluation r q = pullback.lift g i hg ≫
    (pullback.map σ r (proj r q) r h.val (𝟙 A) (𝟙 X) _ _ ≫ evaluation r q)
  rw [← Category.assoc]
  apply congrArg (· ≫ evaluation r q)
  apply pullback.hom_ext <;> simp [pullback.map, Category.assoc, hk]

/-- Apply by restricting the actual section adjunction along the graph of the argument. -/
theorem applyAtArgument_eq (r : A ⟶ X) (q : E ⟶ A) (σ : T ⟶ X) (h : Over (proj r q) σ)
    (i : T ⟶ A) (hi : i ≫ r = σ) :
    (applyAtArgument r q σ h i hi).val =
      pullback.lift (𝟙 T) i (by simpa using hi.symm) ≫ (applyLift r q σ h).val :=
  applyAtArgument_along r q h h (𝟙 T) i hi (by simpa using hi.symm) (Category.id_comp _).symm

/-- Reindexing both the function and its argument restricts the value. -/
theorem applyAtArgument_naturality (r : A ⟶ X) (q : E ⟶ A)
    {σ : T ⟶ X} {τ : S ⟶ X} (h : Over (proj r q) σ) (k : Over (proj r q) τ)
    (i : T ⟶ A) (j : S ⟶ A) (hi : i ≫ r = σ) (hj : j ≫ r = τ) (g : S ⟶ T)
    (hk : k.val = g ≫ h.val) (harg : j = g ≫ i) :
    (applyAtArgument r q τ k j hj).val = g ≫ (applyAtArgument r q σ h i hi).val := by
  change pullback.lift k.val j _ ≫ evaluation r q = g ≫ pullback.lift h.val i _ ≫ evaluation r q
  refine (congrArg (· ≫ evaluation r q) ?_).trans (Category.assoc _ _ _)
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, hk]
  · simp only [Category.assoc, pullback.lift_snd, harg]

/-- The two successive applications coincide with the application of the composite product. -/
theorem nestedProductEquiv_applyAtArgument (m : X ⟶ B) (r : A ⟶ X) (q : E ⟶ A)
    (σ : T ⟶ B) (h : Over (proj m (proj r q)) σ)
    (z : T ⟶ X) (hz : z ≫ m = σ) (i : T ⟶ A) (hi : i ≫ r = z) :
    applyAtArgument r q z (applyAtArgument m (proj r q) σ h z hz) i hi =
      applyAtArgument (r ≫ m) q σ (nestedProductEquiv m r q σ h) i
        (by rw [← Category.assoc, hi, hz]) := by
  let z' := pullback.lift (𝟙 T) z (by simpa using hz.symm)
  have hz' : z' ≫ pullback.snd σ m = z := pullback.lift_snd _ _ _
  let h' := applyLift m (proj r q) σ h
  have hh : (applyAtArgument m (proj r q) σ h z hz).val = z' ≫ h'.val :=
    applyAtArgument_along m (proj r q) h h (𝟙 T) z hz (by simpa using hz.symm) (Category.id_comp _).symm
  let hf : i ≫ (r ≫ m) = σ := by rw [← Category.assoc, hi, hz]
  let j := pullback.lift (𝟙 T) i (by simpa using hf.symm)
  let k := pullback.lift z' i (hz'.trans hi.symm)
  let u := (nestedIndexPullback m r σ).isoPullback
  have hku : k = j ≫ u.inv := by
    apply (nestedIndexPullback m r σ).hom_ext
    · rw [Category.assoc j, (nestedIndexPullback m r σ).isoPullback_inv_fst]
      simp [k, z', j]
    · rw [Category.assoc j, (nestedIndexPullback m r σ).isoPullback_inv_snd]
      simp [k, j]
  apply Subtype.ext
  calc
    _ = k ≫ (applyLift r q (pullback.snd σ m) h').val :=
      applyAtArgument_along r q h' _ z' i hi (hz'.trans hi.symm) hh
    _ = j ≫ (applyLift (r ≫ m) q σ (nestedProductEquiv m r q σ h)).val := by
      rw [applyLift_nestedProductEquiv, ← Category.assoc, hku]
    _ = _ := (applyAtArgument_along (r ≫ m) q _ _ (𝟙 T) i hf
      (by simpa using hf.symm) (Category.id_comp _).symm).symm

end RzkBridge.DependentProduct

namespace RzkBridge.YonedaBinderApplication

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open RzkSource.C1
open LeanFormalizations.Quasicategories
open scoped Simplicial
open Opposite
open DependentProduct

universe u

variable {X E T S : BisimplicialSet.{u}}

/-- The actual result annotation of an ordinary application in the open program. -/
def appliedType {d c : Nat} (binder : Binder IntervalExpr Tope (root 0 4) d c)
    (t : Term 0 4) : TypeAt 0 4 c :=
  match binder with | .mk _ B => B.subst (Substitution.single t)

theorem first_annotation (l m : Nat) :
    appliedType (YonedaEvaluation.transform l m 1) (YonedaEvaluation.base 0 2) =
      .pi (YonedaEvaluation.atBase l m) := rfl

theorem second_annotation (l m : Nat) :
    appliedType (YonedaEvaluation.atBase l m) (Yoneda.idCall l 2) =
      YonedaEvaluation.value l m 1 (YonedaEvaluation.base 0 2) := rfl

/-- The checked specialization and the two versions of its identity application. -/
inductive Step (l m : Nat) : {k : Nat} → Term 0 4 → TypeAt 0 4 k → Type
  | specialize : Step l m (YonedaEvaluation.specialized l m) (.pi (YonedaEvaluation.atBase l m))
  | named : Step l m (Yoneda.argument l m) (YonedaEvaluation.value l m 1 (YonedaEvaluation.base 0 2))
  | expanded :
      Step l m (YonedaEvaluation.body l m) (YonedaEvaluation.value l m 1 (YonedaEvaluation.base 0 2))

theorem Step.checked {l m k : Nat} {t : Term 0 4} {B : TypeAt 0 4 k} (s : Step l m t B) :
    CheckedTyping (YonedaEvaluation.withMap l m) t B := by
  cases s with
  | specialize => exact (Yoneda.correct l m).first
  | named => exact (Yoneda.correct l m).result
  | expanded =>
    let h := verifyTermEq_sound (Yoneda.bodyReplay l m)
    exact ⟨h.valid, h.derives.typings.2⟩

private abbrev toPoint (B : BisimplicialSet.{u}) := vertexObjectIsTerminal.from B

abbrev index (a : Vertex X) := covariantRepresentableProjection X a

abbrev coefficient (p : E ⟶ X) (a : Vertex X) := pullback.snd p (index a)

/-- The transformation is modeled by the two concrete products of the coefficient display. -/
abbrev Assignment (p : E ⟶ X) (a : Vertex X) (T : BisimplicialSet.{u}) :=
  Over (proj (toPoint X) (proj (index a) (coefficient p a))) (toPoint T)

abbrev basePoint (a : Vertex X) (T : BisimplicialSet.{u}) : T ⟶ X :=
  toPoint T ≫ (vertexMapEquiv X).symm a

abbrev identityPoint (a : Vertex X) (T : BisimplicialSet.{u}) : T ⟶ covariantRepresentable X a :=
  toPoint T ≫ covariantRepresentableIdentityMap X a

/-- The named identity reduces to the constant join section in the column of the marked point. -/
theorem identityConstantJoin (X : BisimplicialSet.{u}) (a : Vertex X) :
    ((joinExtensionsSimplexEquiv
      (SSet.const (vertexInColumn X a (op ⦋0⦌)) : (Δ[0] : SSet.{u}) ⟶ horizontalColumn X (op ⦋0⦌))
      ⦋0⦌) (covariantRepresentableIdentity X a)).val = SSet.const (vertexInColumn X a (op ⦋0⦌)) := by
  change ((joinExtensionsSimplexEquiv _ ⦋0⦌)
    (pointUndercategoryIdentity (vertexInColumn X a (op ⦋0⦌)))).val = _
  rw [pointUndercategoryIdentity, Equiv.apply_symm_apply]

private theorem identityProjection (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentableIdentityMap X a ≫ index a = (vertexMapEquiv X).symm a := by
  let z := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  apply (vertexMapEquiv X).injective
  rw [Equiv.apply_symm_apply, vertexMapEquiv_eq_app X _ z]
  change ((index a).app (op ⦋0⦌)).app (op ⦋0⦌)
    (((covariantRepresentableIdentityMap X a).app (op ⦋0⦌)).app (op ⦋0⦌) z) = a
  rw [← vertexMapEquiv_eq_app, covariantRepresentableIdentityMap, Equiv.apply_symm_apply]
  exact covariantRepresentableProjection_identity X a

theorem identityPoint_over (a : Vertex X) :
    identityPoint a T ≫ index a = basePoint a T := by
  rw [identityPoint, Category.assoc, identityProjection]

private theorem basePoint_over (a : Vertex X) :
    basePoint a T ≫ toPoint X = toPoint T := vertexObjectIsTerminal.hom_ext _ _

/-- Substitute the marked base point into the outer product, retaining the inner product. -/
def specialize (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) :
    Over (proj (index a) (coefficient p a)) (basePoint a T) :=
  applyAtArgument (toPoint X) (proj (index a) (coefficient p a)) (toPoint T) h
    (basePoint a T) (basePoint_over a)

/-- Apply the specialized product to the actual marked identity in the pulled-back coefficient. -/
def applyIdentity (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) :
    Over (coefficient p a) (identityPoint a T) :=
  applyAtArgument (index a) (coefficient p a) (basePoint a T) (specialize p a h)
    (identityPoint a T) (identityPoint_over a)

/-- Read the value in the original coefficient at the base point. -/
def markedValue (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) : Over p (basePoint a T) :=
  ⟨(applyIdentity p a h).val ≫ pullback.fst p (index a), by
    rw [Category.assoc, pullback.condition, ← Category.assoc, (applyIdentity p a h).property, identityPoint_over]⟩

/-- The two result annotations have their actual display interpretations. -/
def Interpreted {l m k : Nat} {t : Term 0 4} {B : TypeAt 0 4 k}
    (p : E ⟶ X) (a : Vertex X) (T : BisimplicialSet.{u}) (s : Step l m t B) : Type u :=
  match s with
  | .specialize => Over (proj (index a) (coefficient p a)) (basePoint a T)
  | .named => Over p (basePoint a T)
  | .expanded => Over p (basePoint a T)

/-- Interpret the bounded checked applications by the actual operations of the two products. -/
def interpret {l m k : Nat} {t : Term 0 4} {B : TypeAt 0 4 k}
    (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) (s : Step l m t B) : Interpreted p a T s :=
  match s with
  | .specialize => specialize p a h
  | .named => markedValue p a h
  | .expanded => markedValue p a h

theorem named_expanded_value (l m : Nat) (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) :
    interpret p a h (.named (l := l) (m := m)) =
      interpret p a h (.expanded (l := l) (m := m)) := rfl

/-- The composite interpretation is application of the actual single product along the total index. -/
def flatAssignment (p : E ⟶ X) (a : Vertex X) :
    Assignment p a T ≃ Over (proj (index a ≫ toPoint X) (coefficient p a)) (toPoint T) :=
  nestedProductEquiv (toPoint X) (index a) (coefficient p a) (toPoint T)

theorem applyIdentity_flat (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) :
    applyIdentity p a h =
      applyAtArgument (index a ≫ toPoint X) (coefficient p a) (toPoint T) (flatAssignment p a h)
        (identityPoint a T) (vertexObjectIsTerminal.hom_ext _ _) :=
  nestedProductEquiv_applyAtArgument _ _ _ _ h (basePoint a T) (basePoint_over a)
    (identityPoint a T) (identityPoint_over a)

/-- Restrict an assignment of the checked transformation along a change of generalized parameter. -/
def restrict (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) (g : S ⟶ T) : Assignment p a S :=
  ⟨g ≫ h.val, vertexObjectIsTerminal.hom_ext _ _⟩

/-- Flattening the interpreted transformation commutes with parameter substitution. -/
theorem flatAssignment_restrict (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) (g : S ⟶ T) :
    (flatAssignment p a (restrict p a h g)).val = g ≫ (flatAssignment p a h).val :=
  nestedProductEquiv_naturality _ _ _ h (restrict p a h g) g (vertexObjectIsTerminal.hom_ext _ _) rfl

/-- The interpretation of the checked two applications commutes with parameter substitution. -/
theorem markedValue_restrict (p : E ⟶ X) (a : Vertex X) (h : Assignment p a T) (g : S ⟶ T) :
    (markedValue p a (restrict p a h g)).val = g ≫ (markedValue p a h).val := by
  have hT : toPoint S = g ≫ toPoint T := vertexObjectIsTerminal.hom_ext _ _
  have hz : basePoint a S = g ≫ basePoint a T := by rw [basePoint, basePoint, hT, Category.assoc]
  have hi : identityPoint a S = g ≫ identityPoint a T := by
    rw [identityPoint, identityPoint, hT, Category.assoc]
  have hs : (specialize p a (restrict p a h g)).val = g ≫ (specialize p a h).val :=
    applyAtArgument_naturality _ _ h (restrict p a h g) _ _ (basePoint_over a) (basePoint_over a) g rfl hz
  have he : (applyIdentity p a (restrict p a h g)).val = g ≫ (applyIdentity p a h).val :=
    applyAtArgument_naturality _ _ (specialize p a h) (specialize p a (restrict p a h g))
      _ _ (identityPoint_over a) (identityPoint_over a) g hs hi
  change (applyIdentity p a (restrict p a h g)).val ≫ pullback.fst p (index a) =
    g ≫ (applyIdentity p a h).val ≫ pullback.fst p (index a)
  rw [he, Category.assoc]

end RzkBridge.YonedaBinderApplication
