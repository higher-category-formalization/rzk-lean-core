module

public import RzkBridge.OrdinalGeneric
public import Mathlib.SetTheory.Cardinal.Arithmetic

public section

/-!
# A uniform cardinal bound on the bisimplices of the classifier

Every entry of a realizable graph lies below a chart cut, hence has
ordinal rank below `κ.ord` even when the common ambient ordinal is larger.
The identity graphs recover the cuts, so it suffices to record the graphs.
Over each representable there are only countably many choices of a source
bisimplex and a pair of simplicial operators.
-/

open CategoryTheory Cardinal
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ μ : Cardinal.{u}} {B : BisimplicialSet.{u}}

open scoped Simplicial

/-- A cell of the base together with a pair of simplicial operators. -/
private abbrev Probe (B : BisimplicialSet.{u}) :=
  Σ i j i' j' : Degree, (i ⟶ i') × (j ⟶ j') × (B.obj i).obj j

private theorem countable_probe (m n : ℕ) : Countable (Probe (bisimplex.{u} m n)) := by
  have : Function.Surjective (fun i : ℕ => Opposite.op ⦋i⦌) :=
    fun i => ⟨i.unop.len, rfl⟩
  let : Countable Degree := this.countable
  let (i j : Degree) : Countable (i ⟶ j) :=
    (Quiver.Hom.unop_inj (X := i) (Y := j)).countable
  let (i j : Degree) : Countable (((bisimplex.{u} m n).obj i).obj j) := by
    change Countable (((SSet.stdSimplex.{u}.obj ⦋m⦌).obj i) ×
      ((SSet.stdSimplex.{u}.obj ⦋n⦌).obj j))
    exact (Equiv.prodCongr SSet.stdSimplex.objEquiv SSet.stdSimplex.objEquiv).injective.countable
  unfold Probe
  infer_instance

/-- The part of the ambient ordinal that can occur in the graphs. -/
private abbrev Label (κ μ : Cardinal.{u}) :=
  {s : μ.ord.ToType // Ordinal.typein (α := μ.ord.ToType) (· < ·) s < κ.ord}

private theorem mk_label : #(Label κ μ) ≤ κ := by
  let e : Label κ μ → κ.ord.ToType := fun s =>
    Ordinal.enum (α := κ.ord.ToType) (· < ·)
      ⟨Ordinal.typein (α := μ.ord.ToType) (· < ·) s.val, by
        rw [Set.mem_Iio, Ordinal.type_toType]
        exact s.property⟩
  refine (mk_le_of_injective (f := e) ?_).trans_eq (mk_ord_toType κ)
  intro s t h
  exact Subtype.ext (Ordinal.typein_injective (α := μ.ord.ToType) (· < ·)
    (congrArg Subtype.val (Ordinal.enum_inj.mp h)))

private theorem lt_ord_of_lt_cut (T : RealizedTable κ μ B) {i j : Degree}
    {x : (B.obj i).obj j} {s : μ.ord.ToType} (h : s < T.val.cut x) :
    Ordinal.typein (α := μ.ord.ToType) (· < ·) s < κ.ord := by
  obtain ⟨t, A, C, rfl⟩ := T
  exact ((Ordinal.typein_lt_typein (α := μ.ord.ToType) (· < ·)).mpr h).trans (C.chart x).small

private def graphSet (T : RealizedTable κ μ B) :
    Set (Probe B × Label κ μ × Label κ μ) :=
  {p | match p with
    | ⟨⟨_, _, _, _, α, β, x⟩, s, t⟩ => (s.val, t.val) ∈ T.val.graph α β x}

private theorem graph_subset {S T : RealizedTable κ μ B} (h : graphSet S ⊆ graphSet T)
    {i j i' j' : Degree} (α : i ⟶ i') (β : j ⟶ j') (x : (B.obj i).obj j) :
    S.val.graph α β x ⊆ T.val.graph α β x := by
  rintro ⟨s, t⟩ hst
  obtain ⟨hs, ht⟩ := S.property.regular.bounds α β x hst
  exact h (a := (⟨i, j, i', j', α, β, x⟩,
    ⟨s, lt_ord_of_lt_cut S hs⟩, ⟨t, lt_ord_of_lt_cut S ht⟩)) hst

private theorem graphSet_injective :
    Function.Injective (graphSet (κ := κ) (μ := μ) (B := B)) := by
  intro S T h
  have graph_eq {i j i' j' : Degree} (α : i ⟶ i') (β : j ⟶ j') (x : (B.obj i).obj j) :
      S.val.graph α β x = T.val.graph α β x :=
    Set.Subset.antisymm (graph_subset h.subset α β x) (graph_subset h.symm.subset α β x)
  apply Subtype.ext
  apply OrdinalTable.ext
  · funext i j x
    apply Set.Iio_injective
    ext s
    simpa only [Set.mem_Iio, S.property.regular.id, T.property.regular.id, and_true] using
      (Set.ext_iff.mp (graph_eq (𝟙 i) (𝟙 j) x) (s, s))
  · funext i i' j j' α β x
    exact graph_eq α β x

/-- In every bidegree the number of codes is at most `2 ^ κ`,
independently of the ambient cardinal `μ`. -/
theorem mk_ordinalCodes_le (hκ : ℵ₀ ≤ κ) (m n : Degree) :
    #(((ordinalCodes κ μ).obj m).obj n) ≤ 2 ^ κ := by
  let X := bisimplex.{u} m.unop.len n.unop.len
  let : Countable (Probe X) := countable_probe _ _
  refine (mk_le_of_injective (graphSet_injective (B := X) (κ := κ) (μ := μ))).trans ?_
  simp only [mk_set, mk_prod, lift_id]
  exact power_le_power_left two_ne_zero
    (mul_le_of_le hκ (mk_le_aleph0.trans hκ) (mul_le_of_le hκ mk_label mk_label))

end RzkBridge
