import NativeYonedaArguments
/-! The missing composite is visible in the literal H_0, not only in a sketch
of a walking noncategory. All vertices/edges below live in the horn itself. -/
open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.NoComposite
open Pointed
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev S : SSet.{0} := Λ[2,1]
abbrev X := verticallyDiscrete.obj S
def v (i : Fin 3) : Vertex X :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm i, by rw [SSet.horn_obj_zero 0 1]; trivial⟩
def raw01 : (Δ[2] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 2)
def raw12 : (Δ[2] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)
def e01 : S _⦋1⦌ := ⟨raw01, (SSet.mem_horn_iff_notMem_range _ _).2
  ⟨2,by decide,by rintro ⟨i,hi⟩; fin_cases i <;> exact (by decide : _ ≠ (2 : Fin 3)) hi⟩⟩
def e12 : S _⦋1⦌ := ⟨raw12, (SSet.mem_horn_iff_notMem_range _ _).2
  ⟨0,by decide,by rintro ⟨i,hi⟩; fin_cases i <;> exact (by decide : _ ≠ (0 : Fin 3)) hi⟩⟩
abbrev b (i : Fin 3) : pt.{0} ⟶ X.obj (op ⦋0⦌) := SSet.const (v i)
abbrev line (u : S _⦋1⦌) : pt.{0} ⟶ X.obj (op ⦋1⦌) := SSet.const u
theorem lsrc : line e01 ≫ X.δ 1 = b 0 := by
  rw [SSet.const_comp]; apply congrArg (fun z : Vertex X => (SSet.const z : pt ⟶ _))
  apply Subtype.ext; apply SSet.stdSimplex.obj₀Equiv.injective; decide
theorem ldst : line e01 ≫ X.δ 0 = b 1 := by
  rw [SSet.const_comp]; apply congrArg (fun z : Vertex X => (SSet.const z : pt ⟶ _))
  apply Subtype.ext; apply SSet.stdSimplex.obj₀Equiv.injective; decide
theorem rsrc : line e12 ≫ X.δ 1 = b 1 := by
  rw [SSet.const_comp]; apply congrArg (fun z : Vertex X => (SSet.const z : pt ⟶ _))
  apply Subtype.ext; apply SSet.stdSimplex.obj₀Equiv.injective; decide
theorem rdst : line e12 ≫ X.δ 0 = b 2 := by
  rw [SSet.const_comp]; apply congrArg (fun z : Vertex X => (SSet.const z : pt ⟶ _))
  apply Subtype.ext; apply SSet.stdSimplex.obj₀Equiv.injective; decide
def first : Arguments.Args X (v 0) (b 1) :=
  (Arguments.edgeEquiv X (v 0) (b 1)).symm ⟨line e01,lsrc,ldst⟩
set_option maxHeartbeats 800000 in
theorem missing (g : Arguments.Args X (v 0) (b 2)) : False := by
  let e := (Arguments.edgeEquiv X (v 0) (b 2)) g
  let t := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let k : S _⦋1⦌ := e.val.app (op ⦋0⦌) t
  have hl := ConcreteCategory.congr_hom (NatTrans.congr_app e.property.1 (op ⦋0⦌)) t
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app e.property.2 (op ⦋0⦌)) t
  change S.δ 1 k = v 0 at hl
  change S.δ 0 k = v 2 at hr
  have l : SSet.stdSimplex.asOrderHom k.val 0 = 0 := congrArg
    (fun u : S _⦋0⦌ => SSet.stdSimplex.obj₀Equiv u.val)
    hl
  have r : SSet.stdSimplex.asOrderHom k.val 1 = 2 := congrArg
    (fun u : S _⦋0⦌ => SSet.stdSimplex.obj₀Equiv u.val)
    hr
  obtain ⟨j,hj,omits⟩ := (SSet.mem_horn_iff_notMem_range _ _).1 k.property
  fin_cases j
  · exact omits ⟨0,l⟩
  · exact hj rfl
  · exact omits ⟨1,r⟩
end
end NativeYoneda.Staged.NoComposite
#print axioms NativeYoneda.Staged.NoComposite.missing
