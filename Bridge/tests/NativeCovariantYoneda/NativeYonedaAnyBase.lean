import NativeYonedaPrefixLifting
/-! The represented staged evaluation is already a trivial Kan fibration for a
Reedy-left coefficient over *any* bisimplicial base. This does not say that the
projection Hₐ→X is itself Reedy-left over an arbitrary non-Segal base. -/
open CategoryTheory Limits Opposite Functor MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged.Prefix
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X) {K L : SSet.{u}}
theorem pad_mark (K : SSet.{u}) : (QGK.pad K).hom ≫ fatMarkMap X a ▷ verticalParameter K = fatIn X a K := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [QGK.pad,fatIn]

theorem start_over (y : L ⟶ V a p) : rowPoint a p y ≫ p =
    vertexObjectIsTerminal.from _ ≫ fatMarkMap X a ≫ fatProjection X a := by
  have h := (QFQ.overPoint p a y).w
  change rowPoint a p y ≫ p = QFK.inc X a L ≫ fst _ _ ≫ QFH.π X a at h
  rw [← Category.assoc,show QFK.inc X a L ≫ fst _ _ = vertexObjectIsTerminal.from _ ≫ covariantRepresentableIdentityMap X a
    from lift_fst _ _] at h
  simpa only [← compare_marked,Category.assoc,compare_over] using h

theorem start_pre (r : K ⟶ L) (y : L ⟶ V a p) : rowPoint a p (r ≫ y) = QFM.vreindex r ≫ rowPoint a p y := by
  apply QFS.vext
  change (QFQ.liftPoint p a (r ≫ y)).app _ = r ≫ (QFQ.liftPoint p a y).app _
  rw [QFQ.liftPoint_zero,QFQ.liftPoint_zero,Category.assoc]

theorem relative_any (hp : IsReedyLeftFibration p) (r : K ⟶ L) [Mono r]
    (F : direct a p K) (y : L ⟶ V a p) (hy : result a p F = r ≫ y) :
    ∃ G : direct a p L, reparamK a p r G = F ∧ result a p G = y := by
  let A := obj X a
  let V₀ := verticalParameter K
  let V₁ := verticalParameter L
  let m := fatMarkMap X a
  let j := QFM.vreindex r
  let B := shape a r
  let f := (directSections a p K F).val
  let z := rowPoint a p y
  let v := snd vertexObject V₁ ≫ z
  let b := fst A V₁ ≫ fatProjection X a
  have agree : m ▷ V₀ ≫ f = vertexObject ◁ j ≫ v := by
    apply (cancel_epi (QGK.pad K).hom).1
    rw [← Category.assoc,pad_mark]
    change fatIn X a K ≫ (directSections a p K F).val = _ ≫ _ ≫ snd _ _ ≫ z
    rw [source_at_mark,source_general,hy,start_pre,whiskerLeft_snd_assoc]
    simp only [QGK.pad,lift_snd_assoc]; rfl
  let top := B.isPushout.desc f v agree
  have lt : B.inl ≫ top = f := B.isPushout.inl_desc _ _ _
  have rt : B.inr ≫ top = v := B.isPushout.inr_desc _ _ _
  have square : CommSq top B.ι p b := by
    constructor
    apply B.hom_ext
    · rw [← Category.assoc,lt,← Category.assoc,B.inl_ι]
      change (directSections a p K F).val ≫ p = A ◁ j ≫ fst _ _ ≫ fatProjection X a
      rw [whiskerLeft_fst_assoc]; exact (directSections a p K F).property
    · rw [← Category.assoc,rt,← Category.assoc,B.inr_ι]
      change (snd vertexObject V₁ ≫ rowPoint a p y) ≫ p = m ▷ V₁ ≫ fst A V₁ ≫ fatProjection X a
      rw [Category.assoc,start_over,whiskerRight_fst_assoc]
      rw [← Category.assoc,vertexObjectIsTerminal.hom_ext (snd vertexObject V₁ ≫ vertexObjectIsTerminal.from _) (fst vertexObject V₁)]
  let := lift_shape a r p hp
  let G := (directSections a p L).symm ⟨square.lift,square.fac_right⟩
  have gval : (directSections a p L G).val = square.lift := congrArg Subtype.val ((directSections a p L).apply_symm_apply _)
  have l : A ◁ j ≫ square.lift = f := by
    have el : B.inl ≫ B.ι = A ◁ j := B.inl_ι
    rw [← el,Category.assoc,square.fac_left,lt]
  have k : (m ▷ V₁) ≫ square.lift = v := by
    have er : B.inr ≫ B.ι = m ▷ V₁ := B.inr_ι
    rw [← er,Category.assoc,square.fac_left,rt]
  refine ⟨G,(directSections a p K).injective (Subtype.ext ?_),?_⟩
  · rw [sections_reparam,gval]; exact l
  · apply pullback.hom_ext
    · have w : fatIn X a L ≫ (directSections a p L G).val = rowPoint a p y := by
        rw [gval,← pad_mark,Category.assoc,k]
        change (QGK.pad L).hom ≫ snd _ _ ≫ z = z
        rw [QGK.pad,lift_snd_assoc,Category.id_comp]
      rw [source_at_mark] at w
      rw [result,pullback.lift_fst]
      rw [w]; exact QFQ.liftPoint_zero p a y
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext

theorem evaluation_any (hp : IsReedyLeftFibration p) :
    (monomorphisms SSet.{u}).rlp (universal a p) := by
  intro K L r hr
  let : Mono r := hr
  constructor; intro φ y sq
  let F := (toMapping a p K).symm φ
  have hφ : toMapping a p K F = φ := Equiv.apply_symm_apply _ _
  have hr' : result a p F = r ≫ y := by rw [evaluated,hφ,← exact_map]; exact sq.w
  obtain ⟨G,l,k⟩ := relative_any a p hp r F y hr'
  refine ⟨⟨toMapping a p L G,?_,?_⟩⟩
  · rw [← toMapping_reparam,l,hφ]
  · rw [exact_map,← evaluated,k]

theorem fat_any (hp : IsReedyLeftFibration p) :
    (monomorphisms SSet.{u}).rlp (fatEvaluation p a) := (exact_map a p) ▸ evaluation_any a p hp

theorem transport_inverse_any (hp : IsReedyLeftFibration p) :
    ∃ (P : direct a p (V a p)) (s : V a p ⟶ D a p) (H : D a p ⊗ SSet.coherentIso.{u} ⟶ D a p),
      toMapping a p _ P = s ∧ result a p P = 𝟙 _ ∧ s ≫ universal a p = 𝟙 _ ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = universal a p ≫ s ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ universal a p = fst _ _ ≫ universal a p ∧
      ∀ (j : Test) (t : Obj (verticalParameter (V a p)) j) (v : (StageArr a).obj j),
        (∀ i : I.obj j, (map p).val (Paths.transported P t v i) = v.run (ident j) i) ∧
        Paths.transported P t v (endpt false j) = (map (rowPoint a p (𝟙 _))).val t ∧
        Paths.transported P t v (endpt true j) = (unpack P).val t v := by
  obtain ⟨s,H,h₁,h₂,h₃,h₄⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms (fat_any a p hp)
  let P := (toMapping a p _).symm s
  have hs : toMapping a p _ P = s := Equiv.apply_symm_apply _ _
  have hP : result a p P = 𝟙 _ := by rw [evaluated,hs]; exact h₁
  refine ⟨P,s,H,hs,hP,?_,?_,h₃,?_,fun j t v => ⟨fun i => Paths.transported_over P t v i,
    transported_input a p P (𝟙 _) hP j t v,Paths.transported_one P t v⟩⟩
  · rw [exact_map]; exact h₁
  · rw [exact_map]; exact h₂
  · rw [exact_map]; exact h₄
end
end NativeYoneda.Staged.Prefix
#print axioms NativeYoneda.Staged.Prefix.relative_any
#print axioms NativeYoneda.Staged.Prefix.evaluation_any
#print axioms NativeYoneda.Staged.Prefix.fat_any

#print axioms NativeYoneda.Staged.Prefix.transport_inverse_any
