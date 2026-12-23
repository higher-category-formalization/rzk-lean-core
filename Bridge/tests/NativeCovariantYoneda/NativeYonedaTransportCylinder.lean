import NativeYonedaLiftedTransport
/-! Turn the interval-prefix operation into an actual bisimplicial lift of
the specified cylinder. No source formula is replaced by an unspecified map. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E T : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X) {K : SSet.{u}}
variable (F : direct a p K) (t : T ⟶ verticalParameter K) (g : RawCyl a T)

def horizontalLift : J ⊗ T ⟶ E := nativeMap (show Hom (pre (J ⊗ T)) (pre E) from {
  val := fun {j} w => Paths.transported F ((map t).val (J:=j) w.2) ((rawRead a g).val w.2) (decode w.1)
  natural := by
    intro k j r w
    rw [Paths.transported_restrict]
    change Paths.transported F ((pre _).pull r ((map t).val w.2)) ((StageArr a).pull r ((rawRead a g).val w.2)) _ =
      Paths.transported F _ _ _
    rw [(map t).natural,(rawRead a g).natural]
    exact congrArg (Paths.transported F _ _) (dec_pull r w.1).symm })

theorem lift_over : horizontalLift a p F t g ≫ p = g.val := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨i,v⟩
  let j := test n d
  change (map p).val (Paths.transported F ((map t).val (J:=j) v) ((rawRead a g).val v) (decode i)) = _
  rw [Paths.transported_over]
  change (map g.val).val (J:=j) (encode (decode i),pull T (ident j) v) = (map g.val).val (i,v)
  rw [enc_dec,pull_id]

theorem lift_start (y : K ⟶ V a p) (hy : result a p F = y) :
    entry T 0 ≫ horizontalLift a p F t g = t ≫ rowPoint a p y := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
  let j := test n d
  change Paths.transported F ((map t).val (J:=j) v) ((rawRead a g).val v) (decode (encode (endpt false j))) = _
  rw [dec_enc]
  exact transported_input a p F y hy j _ _

def arrive : T ⟶ E := nativeMap (show Hom (pre T) (pre E) from {
  val := fun {j} v => (unpack F).val ((map t).val (J:=j) v) ((rawRead a g).val v)
  natural := by
    intro k j r v; rw [(unpack F).natural,(map t).natural,(rawRead a g).natural] })

theorem lift_finish : entry T 1 ≫ horizontalLift a p F t g = arrive a p F t g := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
  let j := test n d
  change Paths.transported F ((map t).val (J:=j) v) ((rawRead a g).val v) (decode (encode (endpt true j))) = _
  rw [dec_enc,Paths.transported_one]; rfl

end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.lift_over
#print axioms NativeYoneda.Staged.lift_start
#print axioms NativeYoneda.Staged.lift_finish
