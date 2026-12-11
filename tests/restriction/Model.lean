import Semantics.Examples.HorizontalInterval
import Semantics.Restriction

open RzkCore Semantics Semantics.ShapeContexts Semantics.RestrictionModel

private def Γ := cubeDiagram horizontalInterval [.interval]
private def terminal := cubeDiagram horizontalInterval []

private def colors : Display Γ where
  total.obj p q := Γ.obj p q × Bool
  total.map f g x := (Γ.map f g x.1, x.2)
  laws.map_id x := Prod.ext ((cubeDiagram_laws horizontalInterval _).map_id x.1) rfl
  laws.map_comp f g f' g' x := Prod.ext
    ((cubeDiagram_laws horizontalInterval _).map_comp f g f' g' x.1) rfl
  proj.app _ _ x := x.1
  proj.naturality _ _ _ := rfl

private def faceValue (S : Subobject Γ) (a : Bool) : DisplaySection colors S.inclusion where
  lift.app _ _ x := (x.1, a)
  lift.naturality _ _ _ := rfl
  over _ _ _ := rfl

private def totalFace : Subobject Γ := topeSubobject horizontalInterval .top
private def emptyFace : Subobject Γ := topeSubobject horizontalInterval .bot
private def zeroFace : Subobject Γ := topeSubobject horizontalInterval (.eq (.var 0) .zero)

-- On the total face the prescribed values give two different allowed fibers.
example {p q} (x : Γ.obj p q) : Allowed (faceValue totalFace true) (x, true) := by
  intro _ _ _ _ _
  rfl

example {p q} (x : Γ.obj p q) : Allowed (faceValue totalFace false) (x, false) := by
  intro _ _ _ _ _
  rfl

example {p q} (x : Γ.obj p q) : ¬ Allowed (faceValue totalFace true) (x, false) := by
  intro h
  have he := allowed_current (faceValue totalFace true) h trivial
  have hc : (false : Bool) = true := congrArg Prod.snd he
  contradiction

example {p q} (x : Γ.obj p q) : ¬ Allowed (faceValue totalFace false) (x, true) := by
  intro h
  have he := allowed_current (faceValue totalFace false) h trivial
  have hc : (true : Bool) = false := congrArg Prod.snd he
  contradiction

example {p q} (x : Γ.obj p q) (v : Bool) : Allowed (faceValue emptyFace true) (x, v) := by
  intro _ _ _ _ hm
  exact hm.elim

private def edge : Γ.obj 1 0 :=
  ⟨fun | 0 => .point (SimplexHom.id 1) | _ + 1 => .star, fun n => by
    cases n
    · exact .point _
    · exact .star⟩

private def zeroVertex : SimplexHom 0 1 where
  toFun _ := 0
  monotone _ := Nat.le_refl _

-- The edge is outside the zero face. Its zero vertex lies in that face,
-- so even the color on the original edge is constrained.
example : ¬ zeroFace.holds edge := by
  intro h
  have he := congrArg (fun a : SimplexHom 1 1 => a.toFun 1) (Value.point.inj h)
  change (1 : Fin 2) = 0 at he
  contradiction

example : ¬ Allowed (faceValue zeroFace true) (edge, false) := by
  intro h
  have hz : zeroFace.holds (Γ.map zeroVertex (SimplexHom.id 0) edge) := rfl
  have he := h zeroVertex (SimplexHom.id 0) hz
  have hc : (false : Bool) = true := congrArg Prod.snd he
  contradiction

private def zeroMap : BisimplicialHom terminal Γ :=
  cubeSubstitution horizontalInterval (CubeSubst.single (Ξ := []) .zero)

private theorem terminalLaws : terminal.IsDiagram := cubeDiagram_laws horizontalInterval []

example {p q} (x : terminal.obj p q) : (zeroFace.pullback zeroMap).holds x := rfl

-- Reindexing the actual boundary connects both restriction constructions
-- over the endpoint, with the same inclusion into the ambient display.
example :
    (forget ((faceValue zeroFace true).pullback zeroMap terminalLaws)).comp
      (restrictPullbackTo (faceValue zeroFace true) zeroMap terminalLaws) =
    pullbackForget (faceValue zeroFace true) zeroMap terminalLaws :=
  forget_pullback _ _ _

example : DisplaySection
    (restrict ((faceValue zeroFace true).pullback zeroMap terminalLaws))
    (zeroFace.pullback zeroMap).inclusion := by
  let a := (faceValue zeroFace true).pullback zeroMap terminalLaws
  apply extendSection a a
  intro p q x h
  exact congrArg (a.lift.app p q) (Subtype.ext rfl)

#print axioms restrict
#print axioms forget_agrees
#print axioms forget_extend
#print axioms extend_forget
#print axioms allowed_pullback
#print axioms restrictPullback_to_from
#print axioms forget_pullback
