import NativeYonedaB

/-! Native simplicial proof of the covariant Yoneda evaluation lifting property. -/
namespace NativeYoneda

section
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGN
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
abbrev Good {A B : SSet.{u}} (i : A ⟶ B) := (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p i)
theorem push {A B C D : SSet.{u}} {s : A ⟶ B} {i : A ⟶ C} {k : B ⟶ D} {t : C ⟶ D}
    (sq : IsPushout s i k t) (hi : Good p i) : Good p k := by
  intro U V r hr
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p k r).2
  let : HasLiftingProperty i (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) r) :=
    (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p i r).1 (hi r hr)
  exact sq.hasLiftingProperty _
theorem comp {A B C : SSet.{u}} (i : A ⟶ B) (j : B ⟶ C)
    (hi : Good p i) (hj : Good p j) : Good p (i ≫ j) := by
  intro U V r hr
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p (i ≫ j) r).2
  let : HasLiftingProperty i (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) r) :=
    (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p i r).1 (hi r hr)
  let : HasLiftingProperty j (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) r) :=
    (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p j r).1 (hj r hr)
  infer_instance
theorem rooted_union {B C D : SSet.{u}} {n : Nat}
    (α : (Δ[0] : SSet.{u}) ⟶ B) {A : SSet.{u}} {s : A ⟶ B} {i : A ⟶ C}
    {k : B ⟶ D} {t : C ⟶ D} (sq : IsPushout s i k t) (m : D ⟶ Δ[n]) [Mono m]
    (hp : IsReedyLeftFibration p) (hα : Good p α) (hi : Good p i)
    (heq : (α ≫ k) ≫ m = horizontalInitialVertex n) : Good p m := by
  apply QGL.cancel p (α ≫ k) m hp.1 (comp p α k hα (push p sq hi))
  rw [heq]; exact hp.2 n
end
end QGN
end

section
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGO
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
theorem initial_edge : horizontalInitialVertex.{u} 1 = stdSimplex.δ (1 : Fin 2) := by
  apply congrArg stdSimplex.map; apply SimplexCategory.Hom.ext_zero_left; rfl
include hp
end
end QGO
end

section
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGP
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
theorem good_iso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] : QGN.Good p f := by
  intro U V r _
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p f r).2
  infer_instance
abbrev base (n : Nat) := stdSimplex.face.{u} {(0 : Fin (n+1))}
abbrev mark {n : Nat} {A : (Δ[n] : SSet.{u}).Subcomplex} (h : base n ≤ A) :
    (Δ[0] : SSet.{u}) ⟶ A := (stdSimplex.faceSingletonIso 0).hom ≫ Subcomplex.homOfLE h
theorem le_face {n : Nat} (s : Finset (Fin (n+1))) (h : 0 ∈ s) : base.{u} n ≤ stdSimplex.face s :=
  (stdSimplex.face_le_face_iff _ _).2 (Finset.singleton_subset_iff.2 h)
theorem face (hp : IsReedyLeftFibration p) {n : Nat} (s : Finset (Fin (n+1))) (h : 0 ∈ s) :
    QGN.Good p (mark (le_face s h)) := by
  let m := s.card-1
  have hc : s.card = m+1 := by have := Finset.card_pos.mpr ⟨0,h⟩; dsimp [m]; omega
  let e := s.orderIsoOfFin hc
  let d := stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy.{u} s m e)
  have e0 : (e 0).val = 0 := by
    have le := e.monotone (Fin.zero_le (e.symm ⟨0,h⟩))
    rw [e.apply_symm_apply] at le
    exact le_antisymm le (Fin.zero_le _)
  have fac : mark (le_face s h) = horizontalInitialVertex m ≫ d.hom := by
    apply NatTrans.ext; funext k
    induction k using Opposite.rec with | op k => _
    induction k using SimplexCategory.rec with | _ k => _
    apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext
    ext t : 1
    exact e0.symm
  rw [fac]
  exact QGN.comp p _ _ (hp.2 m) (good_iso p d.hom)
end
end QGP
end

section
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGQ
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : Nat}
abbrev Face (s : Finset (Fin (n+1))) := stdSimplex.face.{u} (insert 0 s)
def union : List (Finset (Fin (n+1))) → (Δ[n] : SSet.{u}).Subcomplex
  | [] => QGP.base n
  | s :: l => union l ⊔ Face s
theorem le_base (l : List (Finset (Fin (n+1)))) : QGP.base.{u} n ≤ union l := by
  induction l with
  | nil => exact le_rfl
  | cons s l h => exact h.trans le_sup_left
theorem intersection (s : Finset (Fin (n+1))) (l : List (Finset (Fin (n+1)))) :
    union.{u} l ⊓ Face s = union (l.map (· ∩ s)) := by
  induction l with
  | nil =>
    exact inf_eq_left.mpr (QGP.le_face _ (Finset.mem_insert_self ..))
  | cons t l ih =>
    have hd (A B C : (Δ[n] : SSet.{u}).Subcomplex) : (A ⊔ B) ⊓ C = (A ⊓ C) ⊔ (B ⊓ C) := by
      ext d x
      change ((_ ∨ _) ∧ _) ↔ ((_ ∧ _) ∨ (_ ∧ _))
      tauto
    simp only [List.map_cons, union, hd, ih]
    congr 1
    unfold Face; rw [stdSimplex.face_inter_face]
    congr 1; ext z; simp; tauto
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
theorem all_unions (hp : IsReedyLeftFibration p) (l : List (Finset (Fin (n+1)))) :
    QGN.Good p (QGP.mark (le_base l)) := by
  suffices H : ∀ m (xs : List (Finset (Fin (n+1)))), xs.length ≤ m →
      QGN.Good p (QGP.mark (le_base xs)) from H l.length l le_rfl
  intro m; induction m with
  | zero =>
    intro xs h
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst xs
    exact QGP.good_iso p (stdSimplex.faceSingletonIso (0 : Fin (n+1))).hom
  | succ m ih =>
    intro xs len
    cases xs with
    | nil => exact QGP.good_iso p (stdSimplex.faceSingletonIso (0 : Fin (n+1))).hom
    | cons s l =>
      have hl : l.length ≤ m := Nat.le_of_succ_le_succ len
      let t := l.map (· ∩ s)
      let I := union.{u} t
      let L := union.{u} l
      let F := Face.{u} s
      let D := union.{u} (s :: l)
      have sq : Subcomplex.BicartSq I L F D := ⟨rfl,intersection s l⟩
      have goodI := ih t (by simpa [t] using hl)
      have goodF := QGP.face p hp (insert 0 s) (Finset.mem_insert_self ..)
      have goodIF : QGN.Good p (Subcomplex.homOfLE sq.le₁₃) :=
        QGL.cancel p (QGP.mark (le_base t)) _ hp.1 goodI goodF
      have goodLD := QGN.push p sq.isPushout goodIF
      exact QGN.comp p (QGP.mark (le_base l)) (Subcomplex.homOfLE sq.le₂₄) (ih l hl) goodLD
end
end QGQ
end

section
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGR
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : Nat}
theorem union_le (l : List (Finset (Fin (n+1)))) (D : (Δ[n] : SSet.{u}).Subcomplex) :
    QGQ.union l ≤ D ↔ QGP.base n ≤ D ∧ ∀ s ∈ l, QGQ.Face s ≤ D := by
  induction l with
  | nil => simp [QGQ.union]
  | cons s l ih => simp only [QGQ.union,sup_le_iff,ih,List.forall_mem_cons]; tauto
theorem mark_ι {D : (Δ[n] : SSet.{u}).Subcomplex} (h : QGP.base n ≤ D) :
    QGP.mark h ≫ D.ι = horizontalInitialVertex n := by
  apply NatTrans.ext; funext k
  induction k using Opposite.rec with | op k => _
  induction k using SimplexCategory.rec with | _ k => _
  apply ConcreteCategory.hom_ext; intro a
  ext t : 1; rfl
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
theorem indexed {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → Finset (Fin (n+1)))
    (hs : ∀ i, 0 ∈ s i) (hp : IsReedyLeftFibration p)
    {D : (Δ[n] : SSet.{u}).Subcomplex} (hD : D = ⨆ i, stdSimplex.face (s i)) :
    ∃ h : QGP.base n ≤ D, QGN.Good p (QGP.mark h) := by
  classical
  let l := Finset.univ.toList.map s
  have mem (i : ι) : s i ∈ l := List.mem_map.mpr ⟨i,by simp,rfl⟩
  have eqF (i : ι) : QGQ.Face.{u} (s i) = stdSimplex.face (s i) := by
    unfold QGQ.Face; rw [Finset.insert_eq_of_mem (hs i)]
  have eq : QGQ.union.{u} l = D := by
    rw [hD]; apply le_antisymm
    · apply (union_le ..).2
      let j : ι := Classical.choice inferInstance
      refine ⟨(QGP.le_face (s j) (hs j)).trans (le_iSup (fun k : ι => stdSimplex.face.{u} (s k)) j),?_⟩
      intro t h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      rw [eqF]; exact le_iSup (fun k : ι => stdSimplex.face.{u} (s k)) a
    · apply iSup_le; intro i; rw [← eqF]
      exact ((union_le l (QGQ.union l)).1 le_rfl).2 _ (mem i)
  rw [← eq]
  exact ⟨QGQ.le_base l,QGQ.all_unions p hp l⟩
theorem zero_horn (hp : IsReedyLeftFibration p) (m : Nat) :
    QGN.Good p (horn (m+1) (0 : Fin (m+2))).ι := by
  let I := ({(0 : Fin (m+2))}ᶜ : Set (Fin (m+2)))
  let : Nonempty I := ⟨⟨(0 : Fin (m+1)).succ, Fin.succ_ne_zero _⟩⟩
  let s : I → Finset (Fin (m+2)) := fun i => {i.val}ᶜ
  have hs (i : I) : 0 ∈ s i := by
    change 0 ∈ ({i.val}ᶜ : Finset (Fin (m+2)))
    simpa using (show i.val ≠ 0 from i.property).symm
  let H := horn (m+1) (0 : Fin (m+2))
  obtain ⟨h,hh⟩ := indexed p s hs hp (D:=H) (horn_eq_iSup ..)
  apply QGL.cancel p (QGP.mark h) H.ι hp.1 hh
  rw [mark_ι]; exact hp.2 _
end
end QGR
end

section
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGS
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
theorem step {n : Nat} (i : Fin (n+2)) (hp : IsReedyLeftFibration p)
    (h : QGN.Good p (horn (n+1) i).ι) : QGN.Good p (horn (n+2) i.succ).ι := by
  let I := ({i}ᶜ : Set (Fin (n+2)))
  have hne : ∃ j : Fin (n+2), j ≠ i := by
    by_cases h0 : i = 0
    · exact ⟨Fin.last (n+1),by subst i; simp⟩
    · exact ⟨0,Ne.symm h0⟩
  let : Nonempty I := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let s : I → Finset (Fin (n+3)) := fun j => {j.val.succ}ᶜ
  have hs (j : I) : 0 ∈ s j := by exact Finset.mem_compl.mpr (fun h => Fin.succ_ne_zero j.val ((Finset.mem_singleton.mp h).symm))
  let JR := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn (n+1) i).ι)
  let f := JR ≫ (prefixPointJoinStdIso (n+1)).hom
  let : Mono JR := simplicialJoin_map_mono (𝟙 (Δ[0] : SSet.{u})) (horn (n+1) i).ι
  let : Mono f := inferInstanceAs (Mono (JR ≫ (prefixPointJoinStdIso (n+1)).hom))
  obtain ⟨hR,goodR⟩ := QGR.indexed p s hs hp (D:=Subcomplex.range f) (prefixPointJoinHorn_image i)
  let e := asIso (Subcomplex.toRange f)
  let a := QGP.mark hR ≫ e.inv
  have goodA := QGN.comp p (QGP.mark hR) e.inv goodR (QGP.good_iso p e.inv)
  apply QGN.rooted_union p a (prefixPointJoinHorn_isPushout i) _ hp goodA h
  rw [Category.assoc,prefixPointJoinHornToHorn_ι]
  change (QGP.mark hR ≫ e.inv) ≫ f = _
  have hfac : e.inv ≫ f = (Subcomplex.range f).ι := by
    exact (Iso.inv_comp_eq e).2 (Subcomplex.toRange_ι f).symm
  rw [Category.assoc,hfac,QGR.mark_ι]
theorem nonfinal (hp : IsReedyLeftFibration p) (n : Nat) (i : Fin (n+2)) (hi : i.val < n+1) :
    QGN.Good p (horn (n+1) i).ι := by
  induction n with
  | zero =>
    have eq : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    subst i; exact QGR.zero_horn p hp 0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact QGR.zero_horn p hp _
    | succ i =>
      apply step p i hp
      exact ih i (by simpa using hi)
end
end QGS
end

section
open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGT
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem transpose_left {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    {A B : SSet.{u}} (r : A ⟶ B) [Mono r] :
    leftFibrations (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) r) := by
  rintro _ _ _ ⟨i,hi⟩
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p _ r).1
  exact QGS.nonfinal p hp _ i hi r (show Mono r from inferInstance)
end
end QGT
end

section
open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGU
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false in
private noncomputable def verticallyDiscretePushoutProductIso {K L A B : SSet.{u}}
    (i : K ⟶ L) (j : A ⟶ B) :
    Arrow.mk (verticallyDiscrete.map ((Arrow.mk i □ Arrow.mk j).hom)) ≅
      Arrow.mk (verticallyDiscrete.map i) □ Arrow.mk (verticallyDiscrete.map j) := by
  let V := verticallyDiscrete.{u}
  let : PreservesColimits V := verticallyDiscreteAdjRowZero.leftAdjoint_preservesColimits
  let s := V.map_isPushout (IsPushout.of_hasPushout (i ▷ A) (K ◁ j))
  refine Arrow.isoMk s.isoPushout (Iso.refl _) ?_
  apply s.hom_ext
  · simp only [Iso.refl_hom, Category.comp_id, IsPushout.inl_isoPushout_hom_assoc]
    change pushout.inl (V.map (i ▷ A)) (V.map (K ◁ j)) ≫
        pushout.desc (V.obj L ◁ V.map j) (V.map i ▷ V.obj B) _ =
      V.map (pushout.inl (i ▷ A) (K ◁ j)) ≫ V.map (pushout.desc (L ◁ j) (i ▷ B) _)
    rw [← V.map_comp, pushout.inl_desc, pushout.inl_desc]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, IsPushout.inr_isoPushout_hom_assoc]
    change pushout.inr (V.map (i ▷ A)) (V.map (K ◁ j)) ≫
        pushout.desc (V.obj L ◁ V.map j) (V.map i ▷ V.obj B) _ =
      V.map (pushout.inr (i ▷ A) (K ◁ j)) ≫ V.map (pushout.desc (L ◁ j) (i ▷ B) _)
    rw [← V.map_comp, pushout.inr_desc, pushout.inr_desc]
    rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def exteriorPushoutProductAssocIso {K L A B P Q : SSet.{u}}
    (i : K ⟶ L) (h : A ⟶ B) (j : P ⟶ Q) :
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
      (verticallyDiscrete.map i)
      (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j).ι).ι ≅
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
      ((Arrow.mk i □ Arrow.mk h).hom) j).ι := by
  let I := Arrow.mk (verticallyDiscrete.map i)
  let H := Arrow.mk (verticallyDiscrete.map h)
  let J := Arrow.mk (horizontalColumnFunctors.flip.map (verticallyDiscrete.map j))
  change (I □ (H □ J)) ≅ Arrow.mk (verticallyDiscrete.map ((Arrow.mk i □ Arrow.mk h).hom)) □ J
  exact (MonoidalCategory.Arrow.PushoutProduct.associator I H J).symm ≪≫
    ((MonoidalCategory.Arrow.pushoutProduct.mapIso (verticallyDiscretePushoutProductIso i h).symm).app J)

theorem cylinder_weight {K L : SSet.{u}} {E X : BisimplicialSet.{u}} (i : K ⟶ L)
    (hi : leftAnodyneExtensions i) (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj (verticallyDiscrete.map i) p) :
    IsReedyTrivialFibration sq.π := by
  apply (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono _).2
  intro A B h hh U V j hj
  let : Mono h := hh
  let : Mono j := hj
  let T := relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) j
  let k := (Arrow.mk i □ Arrow.mk h).hom
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct h j sq.π).2
  apply (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (verticallyDiscrete.map i)
      (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j).ι) sq).1
  apply (HasLiftingProperty.iff_of_arrow_iso_left (exteriorPushoutProductAssocIso i h j) p).2
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct k j p).1
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p k j).2
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (MonoidalCategory.Arrow.PushoutProduct.braiding (Arrow.mk i) (Arrow.mk h)) T).2
  exact leftAnodyneExtensions_cartesianPushoutProduct hi
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) h i) T (QGT.transpose_left p hp j)
end
end QGU
end

section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHC
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : BisimplicialSet.{u}}
private theorem fstCast {E B : SSet.{u}} (p : E ⟶ B) {v w : (Δ[0] : SSet.{u}) ⟶ B} (h : v = w) :
    eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ B => pullback p z) h) ≫ pullback.fst p w =
      pullback.fst p v := by cases h; simp
@[reassoc] theorem evaluation_fst {E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    covariantYonedaEvaluation p a ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (evaluationAtPoint (covariantRepresentableIdentityMap X a) E).app (op ⦋0⦌) := by
  rw [covariantYonedaEvaluation,Category.assoc,fstCast _ (covariantRepresentableIdentityMap_projection X a),verticalSlicePointEvaluation,pullback.lift_fst]
end
end QHC
end

end NativeYoneda
