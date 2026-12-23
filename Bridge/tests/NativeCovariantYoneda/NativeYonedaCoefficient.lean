import NativeYonedaLiftedTransport
/-! Strict naturality of literal Yoneda evaluation in a *coefficient map*
over the same base, and the coherent square for independently chosen inverses.
We do not claim arbitrary inverse choices commute by definitional equality. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged.Coefficient
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E E' E'' : BisimplicialSet.{u}} (a : Vertex X) {p : E ⟶ X} {q : E' ⟶ X} {s : E'' ⟶ X}
variable (f : E ⟶ E') (hf : f ≫ q = p)

def act {K : SSet.{u}} (F : direct a p K) : direct a q K where
  app t r z u w h := (map f).val (F.app t r z u w h)
  over t r z u w h := (congrArg (fun m => (map m).val (F.app t r z u w h)) hf).trans (F.over _ _ _ _ _ _)
  inside v t r z u w h h' := ((map f).natural v _).trans (congrArg (map f).val (F.inside v t r z u w h h'))
  middle t r z u v w h h' := congrArg (map f).val (F.middle t r z u v w h h')
  outside k t r z u w h := congrArg (map f).val (F.outside k t r z u w h)

theorem act_id {K : SSet.{u}} (F : direct a p K) : act a (𝟙 E) (Category.id_comp p) F = F := by
  apply Nested.ext; rfl

theorem act_comp (g : E' ⟶ E'') (hg : g ≫ s = q) {K : SSet.{u}} (F : direct a p K) :
    act a g hg (act a f hf F) = act a (f ≫ g) (by rw [Category.assoc,hg,hf]) F := by
  apply Nested.ext; rfl

theorem act_reparam {K L : SSet.{u}} (r : K ⟶ L) (F : direct a p L) :
    act a f hf (reparamK a p r F) = reparamK a q r (act a f hf F) := by
  apply Nested.ext; rfl

def mapV : V a p ⟶ V a q := pullback.lift (pullback.fst _ _ ≫ f.app (op ⦋0⦌)) (pullback.snd _ _) (by
  rw [Category.assoc,← NatTrans.comp_app,hf,pullback.condition])

theorem mapV_id : mapV a (𝟙 E) (Category.id_comp p) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [mapV,pullback.lift_fst,Category.id_comp]; exact Category.comp_id _
  · apply SSet.stdSimplex.isTerminalObj₀.hom_ext

theorem mapV_comp (g : E' ⟶ E'') (hg : g ≫ s = q) :
    mapV a (f ≫ g) (by rw [Category.assoc,hg,hf]) = mapV a f hf ≫ mapV a g hg := by
  apply pullback.hom_ext
  · simp only [mapV,pullback.lift_fst,Category.assoc,pullback.lift_fst_assoc,NatTrans.comp_app]
  · apply SSet.stdSimplex.isTerminalObj₀.hom_ext

theorem postEvid {K : SSet.{u}} (F : direct a p K) :
    nativeMap (sourceEvid a q (act a f hf F)) = nativeMap (sourceEvid a p F) ≫ f := rfl

theorem strict_result {K : SSet.{u}} (F : direct a p K) :
    result a q (act a f hf F) = result a p F ≫ mapV a f hf := by
  apply pullback.hom_ext
  · rw [result,pullback.lift_fst,Category.assoc,mapV,pullback.lift_fst,← Category.assoc]
    rw [result,pullback.lift_fst,postEvid]; rfl
  · apply SSet.stdSimplex.isTerminalObj₀.hom_ext

def mapD : D a p ⟶ D a q := toMapping a q _ (act a f hf ((toMapping a p _).symm (𝟙 _)))

theorem acts {K : SSet.{u}} (F : direct a p K) :
    toMapping a q K (act a f hf F) = toMapping a p K F ≫ mapD a f hf := by
  let I := (toMapping a p _).symm (𝟙 (D a p))
  have hi : reparamK a p (toMapping a p K F) I = F := by
    apply (toMapping a p K).injective
    rw [toMapping_reparam,show toMapping a p _ I = 𝟙 _ from Equiv.apply_symm_apply _ _,Category.comp_id]
  rw [mapD,← toMapping_reparam,← act_reparam]
  exact congrArg (fun x => toMapping a q K (act a f hf x)) hi.symm

theorem mapD_id : mapD a (𝟙 E) (Category.id_comp p) = 𝟙 _ := by
  rw [mapD,act_id,Equiv.apply_symm_apply]

theorem mapD_comp (g : E' ⟶ E'') (hg : g ≫ s = q) :
    mapD a (f ≫ g) (by rw [Category.assoc,hg,hf]) = mapD a f hf ≫ mapD a g hg := by
  rw [mapD,← act_comp a f hf g hg,acts a g hg]; rfl

theorem square : mapD a f hf ≫ universal a q = universal a p ≫ mapV a f hf := by
  rw [mapD,exact_map,← evaluated,strict_result]; rfl

/-- For any globally chosen inverse sections, both ways around the inverse
naturality square are homotopic *over exactly* the map of fibers. -/
theorem inverse_naturality (hq : IsReedyLeftFibration q) (hX : IsCompleteSegalSpaceSpec X)
    (ip : V a p ⟶ D a p) (iq : V a q ⟶ D a q)
    (hp : ip ≫ universal a p = 𝟙 _) (hq' : iq ≫ universal a q = 𝟙 _) :
    ∃ H : V a p ⊗ SSet.coherentIso.{u} ⟶ D a q,
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = ip ≫ mapD a f hf ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = mapV a f hf ≫ iq ∧
      H ≫ universal a q = fst _ _ ≫ mapV a f hf := by
  apply SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms (universal_rlp a q hX hq)
  · rw [Category.assoc,square,← Category.assoc,hp,Category.id_comp]
  · rw [Category.assoc,hq',Category.comp_id]
end
end NativeYoneda.Staged.Coefficient
#print axioms NativeYoneda.Staged.Coefficient.acts
#print axioms NativeYoneda.Staged.Coefficient.mapD_comp
#print axioms NativeYoneda.Staged.Coefficient.square
#print axioms NativeYoneda.Staged.Coefficient.inverse_naturality
