import Semantics.Examples.HorizontalInterval
import Semantics.CoercionCoherence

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

-- The outer restriction selects true at zero. Its true section on the
-- total face supplies a second boundary in the already restricted family.
private def outerBoundary := faceValue zeroFace true

private def innerBoundary : DisplaySection (restrict outerBoundary) totalFace.inclusion :=
  extendSection outerBoundary (faceValue totalFace true) (by intro p q x h; rfl)

private def removeOuter : ForgettingPath (restrict outerBoundary) colors := .forget outerBoundary
private def removeInner : ForgettingPath (restrict innerBoundary) (restrict outerBoundary) :=
  .forget innerBoundary

private def chain : ForgettingPath (restrict innerBoundary) colors := .comp removeOuter removeInner

private def withIdentity : ForgettingPath (restrict innerBoundary) colors :=
  .comp (.comp removeOuter (.id _)) removeInner

example : withIdentity.denote = chain.denote := ForgettingPath.coherent rfl

example : (.comp removeOuter (.comp (.id _) removeInner) :
    ForgettingPath (restrict innerBoundary) colors).denote = withIdentity.denote :=
  ForgettingPath.coherent rfl

-- Independently form the two forgetful arrows from the freshly reindexed
-- sections. The intermediate display is the pullback of the outer restriction.
example :
    chain.denote.pullback zeroMap terminalLaws =
      (DisplayHom.reindexedForget outerBoundary zeroMap terminalLaws).comp
        (DisplayHom.reindexedForget innerBoundary zeroMap terminalLaws) := by
  rw [ForgettingPath.denote_pullback]
  change ((DisplayHom.id _).comp
    (DisplayHom.reindexedForget outerBoundary zeroMap terminalLaws)).comp
      (DisplayHom.reindexedForget innerBoundary zeroMap terminalLaws) = _
  rw [DisplayHom.id_comp]

private def edgeInBoth : (restrict innerBoundary).total.obj 1 0 :=
  ⟨innerBoundary.lift.app 1 0 ⟨edge, trivial⟩, by
    intro p q f g h
    rfl⟩

example : (chain.denote.hom.app 1 0 edgeInBoth).2 = true := rfl

-- A variable A : U and its element a are realized here by the colors
-- family and the constant true section.
private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def cubeCtx : Context := ⟨[.interval], [], []⟩
private def afterA := cubeCtx.withTerm (.univ .zero)
private def ctx := afterA.withTerm (.var 0)
private def A : Expr := .var 1
private def a : Expr := .var 0
private def zeroGuard : Tope := .eq (.var 0) .zero
private def outer := Expr.restrict A zeroGuard a
private def inner := Expr.restrict outer .top a

private theorem afterAChecked : CheckedContext limits afterA :=
  .extendContext (.boundedContext rfl .nil)
    (.univForm (.boundedContext rfl .nil) ⟨trivial, by decide⟩) rfl

private theorem ctxChecked : CheckedContext limits ctx :=
  .extendContext afterAChecked
    (.typeOfMember (.var (A := .univ .zero) afterAChecked rfl) ⟨trivial, by decide⟩) rfl

private theorem typeForm : Derivable limits (.isType ctx A .zero) :=
  .typeOfMember (.var (A := .univ .zero) ctxChecked rfl) ⟨trivial, by decide⟩

private theorem valueTyped : Derivable limits (.hasType ctx a A) :=
  .var (A := .var 0) ctxChecked rfl

private theorem outerForm : Derivable limits (.isType ctx outer .zero) :=
  .restrictForm typeForm (valueTyped.assumeFace rfl)

private theorem innerForm : Derivable limits (.isType ctx inner .zero) :=
  .restrictForm outerForm
    ((Derivable.restrictSelf typeForm valueTyped (φ := zeroGuard) rfl).assumeFace rfl)

private def realized : RealizedForgetting limits ctx inner (restrict innerBoundary) A colors :=
  .comp (.forget outerForm outerBoundary) (.forget innerForm innerBoundary)

example : realized.path.denote = chain.denote := rfl

-- A total-face restriction in the variance example has exactly the
-- chosen color in each fiber. The ambient display has both colors.
private def chosen := faceValue totalFace true

example {p q} (base : Γ.obj p q) :
    Subsingleton {x : (restrict chosen).total.obj p q // (restrict chosen).proj.app p q x = base} where
  allEq x y := by
    apply Subtype.ext
    apply Subtype.ext
    have xc := congrArg Prod.snd (allowed_current chosen x.1.2 trivial)
    have yc := congrArg Prod.snd (allowed_current chosen y.1.2 trivial)
    exact Prod.ext (x.2.trans y.2.symm) (xc.trans yc.symm)

example {p q} (base : Γ.obj p q) :
    ¬ Subsingleton {x : colors.total.obj p q // colors.proj.app p q x = base} := by
  intro oneColor
  have he := oneColor.allEq ⟨(base, true), rfl⟩ ⟨(base, false), rfl⟩
  have incompatible := congrArg (fun x => x.1.2) he
  contradiction

#print axioms ForgettingChain.append_assoc
#print axioms ForgettingPath.coherent
#print axioms ForgettingPath.denote_pullback

#print axioms restrict
#print axioms forget_agrees
#print axioms forget_extend
#print axioms extend_forget
#print axioms allowed_pullback
#print axioms restrictPullback_to_from
#print axioms forget_pullback
