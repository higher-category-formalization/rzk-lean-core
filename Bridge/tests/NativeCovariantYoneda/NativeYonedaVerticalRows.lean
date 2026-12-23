import NativeYonedaRowSection
open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

abbrev rowG (G : Under pt.{u} ⥤ SSet.{u}) (X : BisimplicialSet.{u}) (a : Vertex X) (n : ℕ) :=
  (transposeSimplicialSpace (pointedColumns X a ⋙ G)).obj (op ⦋n⦌)

def decode {L : SSet.{u} ⥤ Under pt} {G : Under pt ⥤ SSet.{u}} (adj : L ⊣ G)
    {P : Under pt} {n : ℕ} (v : (G.obj P).obj (op ⦋n⦌)) : L.obj Δ[n] ⟶ P :=
  (adj.homEquiv _ P).symm (SSet.yonedaEquiv.symm v)

def encode {L : SSet.{u} ⥤ Under pt} {G : Under pt ⥤ SSet.{u}} (adj : L ⊣ G)
    {P : Under pt} {n : ℕ} (h : L.obj Δ[n] ⟶ P) : (G.obj P).obj (op ⦋n⦌) :=
  SSet.yonedaEquiv ((adj.homEquiv _ P) h)

theorem decode_encode {L : SSet.{u} ⥤ Under pt} {G : Under pt ⥤ SSet.{u}} (adj : L ⊣ G)
    {P : Under pt} {n : ℕ} (h : L.obj Δ[n] ⟶ P) : decode adj (encode adj h) = h := by
  simp [decode, encode]

theorem decode_inj {L : SSet.{u} ⥤ Under pt} {G : Under pt ⥤ SSet.{u}} (adj : L ⊣ G)
    {P : Under pt} {n : ℕ} : Function.Injective (decode adj (P:=P) (n:=n)) :=
  (adj.homEquiv _ P).symm.injective.comp SSet.yonedaEquiv.symm.injective

def forgetWeight {L : SSet.{u} ⥤ Under pt} {G : Under pt ⥤ SSet.{u}} (adj : L ⊣ G)
    (X : BisimplicialSet.{u}) (a : Vertex X) (n : ℕ) :
    rowG G X a n ⟶ horizontalWeightedLimit X (L.obj Δ[n]).right where
  app d := ↾ fun v => (decode adj (P := (pointedColumns X a).obj d) v).right
  naturality d e θ := by
    apply ConcreteCategory.hom_ext; intro y
    let g := (pointedColumns X a).map θ
    change ((adj.homEquiv _ _).symm (SSet.yonedaEquiv.symm ((G.map g).app _ y))).right =
      ((adj.homEquiv _ _).symm (SSet.yonedaEquiv.symm y)).right ≫ g.right
    rw [← SSet.yonedaEquiv_symm_comp, adj.homEquiv_naturality_right_symm, Under.comp_right]

theorem decoded_rewind (P : Under pt.{u}) (n : ℕ) (v : (H.obj P).obj (op ⦋n⦌)) :
    decode ord (SSet.yonedaEquiv (rewindHom P n (SSet.yonedaEquiv.symm v))) =
      secUnder n ≫ decode fat v := by
  simp [decode, rewindHom]

theorem pointed_section_pullback (X : BisimplicialSet.{u}) (a : Vertex X) (n : ℕ) :
    IsPullback (forgetWeight fat X a n) (rowRetraction X a n)
      (horizontalRestriction X (pointFatJoinStdSection n)) (forgetWeight ord X a n) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  let P := (pointedColumns X a).obj d
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext; intro y
    change pointFatJoinStdSection n ≫ (decode fat (P:=P) y).right =
      (decode ord (SSet.yonedaEquiv (rewindHom P n (SSet.yonedaEquiv.symm y)))).right
    rw [decoded_rewind]; rfl
  · rintro x y ⟨h, _⟩
    apply (decode_inj fat (P:=P) (n:=n)) (a₁:=x) (a₂:=y)
    apply Under.UnderMorphism.ext
    exact h
  · intro f v w
    change pointFatJoinStdSection n ≫ f = (decode ord (P:=P) v).right at w
    have hp : pointFatJoinPoint Δ[n] ≫ f = P.hom := by
      rw [← stdSection_apex, Category.assoc, w]
      exact Under.w (decode ord (P:=P) v)
    let k : pointFatJoinUnderLeft.obj Δ[n] ⟶ P := Under.homMk f hp
    let z : (H.obj P).obj (op ⦋n⦌) := encode fat (P:=P) (n:=n) k
    refine ⟨z, ?_, ?_⟩
    · change (decode fat (P:=P) (n:=n) (encode fat (P:=P) (n:=n) k)).right = f
      rw [decode_encode]; rfl
    · apply decode_inj ord (P:=P) (n:=n)
      change decode ord (P:=P) (n:=n) (SSet.yonedaEquiv (rewindHom P n (SSet.yonedaEquiv.symm (encode fat (P:=P) (n:=n) k)))) = decode ord (P:=P) (n:=n) v
      rw [decoded_rewind, decode_encode]
      apply Under.UnderMorphism.ext
      exact w

theorem rowRetraction_rlp {X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (a : Vertex X) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet).rlp (rowRetraction X a n) :=
  (MorphismProperty.monomorphisms SSet).rlp.of_isPullback
    (pointed_section_pullback X a n) (unpointed_section_rlp hX n)
/-- The actual ordinary-underobject to fixed-source-arrow comparison is a
vertical equivalence in every horizontal degree of a *complete* Segal base.
The chosen strict retractions need not assemble horizontally. -/
theorem vertical_rows_categorical {X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (a : Vertex X) (n : ℕ) :
    SSet.categoricalEquivalences ((compare X a).app (op ⦋n⦌)) := by
  apply SSet.categoricalEquivalences.of_postcomp _ (rowRetraction X a n)
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (rowRetraction_rlp hX a n))
  rw [rowRetraction_comp]; exact SSet.categoricalEquivalences.id_mem _

theorem vertical_rows_spaces {X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (a : Vertex X) (n : ℕ) :
    IsIso (toKanHomotopyCategory.map ((compare X a).app (op ⦋n⦌))) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (vertical_rows_categorical hX a n)

open MonoidalCategory CartesianMonoidalCategory in
theorem row_coherent_triangle {X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (a : Vertex X) (n : ℕ) :
    let r := rowRetraction X a n
    let c := (compare X a).app (op ⦋n⦌)
    ∃ H : _ ⊗ SSet.coherentIso.{u} ⟶ _,
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = r ≫ c ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ r = fst _ _ ≫ r := by
  dsimp only
  apply SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms (rowRetraction_rlp hX a n)
  · rw [Category.assoc, rowRetraction_comp, Category.comp_id]
  · exact Category.id_comp _

end
end NativeYoneda.Pointed
#print axioms NativeYoneda.Pointed.pointed_section_pullback
#print axioms NativeYoneda.Pointed.rowRetraction_rlp
#print axioms NativeYoneda.Pointed.vertical_rows_categorical
#print axioms NativeYoneda.Pointed.vertical_rows_spaces
#print axioms NativeYoneda.Pointed.row_coherent_triangle
