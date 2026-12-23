import NativeYonedaStageCylinder
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X T : BisimplicialSet.{u}} (a : Vertex X)
def nativeRaw (f : T ⟶ obj X a) : RawCyl a T :=
  ⟨J ◁ f ≫ totalCyl X a,by rw [← Category.assoc,entry_natural,Category.assoc,cap_source,comp_constant]⟩
def unRaw (g : RawCyl a T) : T ⟶ obj X a := globalWrap X a g.val g.property
def geomRaw : (T ⟶ obj X a) ≃ RawCyl a T where
  toFun := nativeRaw a
  invFun := unRaw a
  right_inv g := Subtype.ext (globalWrap_uncurry X a g.val g.property)
  left_inv f := by
    let : Mono (intoPower X a) := intoPower_mono X a
    apply (cancel_mono (intoPower X a)).1
    apply uncurry_injective
    change uncurry (unRaw a (nativeRaw a f) ≫ curry (totalCyl X a)) = uncurry (f ≫ curry (totalCyl X a))
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
    exact globalWrap_uncurry X a _ _

def nativeToStaged : Hom (pre (obj X a)) (StageArr a) := rawRead a ⟨totalCyl X a,cap_source X a⟩
def homArrows : (T ⟶ obj X a) ≃ Hom (pre T) (StageArr a) := (geomRaw a).trans (cylinderEquiv a).symm

theorem natural_read (f : T ⟶ obj X a) :
    homArrows a f = homComp (map f) (nativeToStaged a) := by
  apply hom_ext; intro j t; apply HCF.YonPi.Arrow.ext; funext k r i
  change (map (totalCyl X a)).val (J:=k) (encode i,(map f).val (pull T r t)) =
    (map (totalCyl X a)).val (J:=k) (encode i,pull (obj X a) r ((map f).val t))
  exact congrArg (fun w => (map (totalCyl X a)).val (J:=k) (encode i,w)) ((map f).natural r t).symm

def rebuildNative : realize (StageArr a) ⟶ obj X a := (homArrows a).symm (recover (StageArr a))

def stagedToNative : Hom (StageArr a) (pre (obj X a)) := homComp (embed (StageArr a)) (map (rebuildNative a))

theorem staged_round : homComp (stagedToNative a) (nativeToStaged a) = homId (StageArr a) := by
  have h := (homArrows a).apply_symm_apply (recover (StageArr a))
  change homArrows a (rebuildNative a) = recover (StageArr a) at h
  rw [natural_read] at h
  exact congrArg (homComp (embed (StageArr a))) h

theorem native_round : homComp (nativeToStaged a) (stagedToNative a) = homId (pre (obj X a)) := by
  let g := homComp (nativeToStaged a) (stagedToNative a)
  have h : nativeMap g = 𝟙 (obj X a) := by
    apply (homArrows a).injective
    rw [natural_read,natural_read]
    change homComp (nativeToStaged a) (homComp (stagedToNative a) (nativeToStaged a)) = nativeToStaged a
    rw [staged_round]; rfl
  exact congrArg map h

theorem targets : homComp (nativeToStaged a) (HCF.YonPi.target (vert X a)) = map (fatProjection X a) := by
  apply hom_ext; intro j t
  change (map (totalCyl X a)).val (J:=j) (encode (endpt true j),pull (obj X a) (ident j) t) = _
  rw [pull_id]
  exact congrArg (fun f => (map f).val (J:=j) t) (cap_target X a)

theorem identity_cylinder : J ◁ fatMarkMap X a ≫ totalCyl X a = constantMap X a (J ⊗ vertexObject) := by
  have h := congrArg (fun g : vertexObject ⟶ pow X => uncurry g) (Families.identity_arrow a)
  simpa only [intoPower,Families.constantArrow,uncurry_natural_left,uncurry_curry] using h

theorem identity_match (j : Test) :
    (nativeToStaged a).val ((point (fatMarkMap X a)).val j) = (HCF.YonPi.mark (vert X a)).val j := by
  apply HCF.YonPi.Arrow.ext; funext k r i
  change (map (totalCyl X a)).val (J:=k) (encode i,pull (obj X a) r ((point (fatMarkMap X a)).val j)) = (vert X a).val k
  rw [← show (pre (obj X a)).pull r ((point (fatMarkMap X a)).val j) = pull (obj X a) r _ from rfl,
    (point (fatMarkMap X a)).natural r]
  let w : Obj (J ⊗ vertexObject) k := (encode i,unit k)
  have h := congrArg (fun f => (map f).val (J:=k) w) (identity_cylinder a)
  exact h.trans (const_read a k w)
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.staged_round
#print axioms NativeYoneda.Staged.native_round
#print axioms NativeYoneda.Staged.targets
#print axioms NativeYoneda.Staged.identity_match
