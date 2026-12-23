import NativeYonedaLiftedTransport
/-! A *directed*, pointed horizontal contraction of the fixed-source
interval-family Hₐ. No fibrancy, Segal or completeness condition on X. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged.Prefix
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : BisimplicialSet.{u}} (a : Vertex X)
def shorten : Hom (pre (J ⊗ obj X a)) (StageArr a) where
  val w := Paths.initialPart ((nativeToStaged a).val w.2) (decode w.1)
  natural r w := by
    rw [Paths.initial_pull,(nativeToStaged a).natural]
    exact congrArg (Paths.initialPart _) (dec_pull r w.1).symm

def deform : J ⊗ obj X a ⟶ obj X a := nativeMap (homComp (shorten a) (stagedToNative a))

theorem mark_back (j : Test) :
    (stagedToNative a).val ((mark (vert X a)).val j) = (point (fatMarkMap X a)).val j := by
  rw [← identity_match]
  exact congrArg (fun m => m.val (J:=j) ((point (fatMarkMap X a)).val j)) (native_round a)

theorem one : QGH.atEnd (obj X a) 1 ≫ deform a = 𝟙 (obj X a) := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
  let j := test n d
  change (stagedToNative a).val (Paths.initialPart ((nativeToStaged a).val (J:=j) v) (decode (encode (endpt true j)))) = v
  rw [dec_enc,Paths.initial_one]
  exact congrArg (fun m => m.val (J:=j) v) (native_round a)

theorem zero : (QGH.endpoint 0 ▷ obj X a) ≫ deform a = vertexObjectIsTerminal.from _ ≫ fatMarkMap X a := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨i,v⟩
  let j := test n d
  have e : i = unit j := unit_unique (j:=j) i
  subst i
  change (stagedToNative a).val (Paths.initialPart ((nativeToStaged a).val (J:=j) v) (decode (encode (endpt false j)))) =
    (map (fatMarkMap X a)).val (J:=j) ((map (vertexObjectIsTerminal.from (vertexObject ⊗ obj X a))).val (unit j,v))
  rw [dec_enc,Paths.initial_zero,mark_back]
  exact congrArg ((map (fatMarkMap X a)).val (J:=j)) (unit_unique (j:=j) _).symm

theorem stationary : (J ◁ fatMarkMap X a) ≫ deform a = vertexObjectIsTerminal.from _ ≫ fatMarkMap X a := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨i,v⟩
  let j := test n d
  have e : v = unit j := unit_unique (j:=j) v
  subst v
  change (stagedToNative a).val (Paths.initialPart ((nativeToStaged a).val (J:=j) ((point (fatMarkMap X a)).val j)) (decode i)) =
    (map (fatMarkMap X a)).val (J:=j) ((map (vertexObjectIsTerminal.from (J ⊗ vertexObject))).val (i,unit j))
  rw [identity_match]
  change (stagedToNative a).val ((mark (vert X a)).val j) = _
  rw [mark_back]
  exact congrArg ((map (fatMarkMap X a)).val (J:=j)) (unit_unique (j:=j) _).symm

abbrev cell := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (QGH.endpoint 0) (fatMarkMap X a)
def retract : RetractArrow (fatMarkMap X a) (cell a).ι where
  i := Arrow.homMk (QGH.atEnd vertexObject 1 ≫ (cell a).inl) (QGH.atEnd _ 1) (by
    change (QGH.atEnd vertexObject 1 ≫ (cell a).inl) ≫ (cell a).ι = fatMarkMap X a ≫ QGH.atEnd _ 1
    rw [Category.assoc,(cell a).inl_ι]; exact QGJ.at_nat _ _)
  r := Arrow.homMk (vertexObjectIsTerminal.from _) (deform a) (by
    change vertexObjectIsTerminal.from _ ≫ fatMarkMap X a = (cell a).ι ≫ deform a
    apply (cell a).hom_ext
    · rw [← Category.assoc (cell a).inl (cell a).ι,(cell a).inl_ι]
      change _ = J ◁ fatMarkMap X a ≫ deform a
      rw [stationary,← Category.assoc]; exact congrArg (fun f => f ≫ fatMarkMap X a) (vertexObjectIsTerminal.hom_ext _ _)
    · rw [← Category.assoc (cell a).inr (cell a).ι,(cell a).inr_ι]
      change _ = (QGH.endpoint 0 ▷ obj X a) ≫ deform a
      rw [zero,← Category.assoc]; exact congrArg (fun f => f ≫ fatMarkMap X a) (vertexObjectIsTerminal.hom_ext _ _))
  retract := by
    apply Arrow.hom_ext
    · apply vertexObjectIsTerminal.hom_ext
    · exact one a

end
end NativeYoneda.Staged.Prefix
#print axioms NativeYoneda.Staged.Prefix.zero
#print axioms NativeYoneda.Staged.Prefix.stationary
#print axioms NativeYoneda.Staged.Prefix.retract
