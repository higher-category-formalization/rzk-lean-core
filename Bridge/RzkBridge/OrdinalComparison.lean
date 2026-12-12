module

public import RzkBridge.OrdinalTotal

public section

/-!
# Comparing a charted display with its table

The labels identify the given display with the total space of its table.
Applied over each bisimplex, these comparisons supply the cartesian
squares that detect smallness and relative Reedy fibrancy globally.
-/

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ μ : Cardinal.{u}} {E B : BisimplicialSet.{u}} {m n m' n' : Degree}

/-- A chart identifies its source with the interval below its cut. -/
noncomputable def OrdinalChart.intervalEquiv {S : Type u} (C : OrdinalChart κ μ S) :
    S ≃ Set.Iio C.cut :=
  Equiv.ofBijective (fun e => ⟨C.label e, C.label_lt e⟩)
    ⟨fun _ _ h => C.label.injective (congrArg Subtype.val h), fun s => by
      obtain ⟨e, he⟩ := C.exists_label s.property
      exact ⟨e, Subtype.ext he⟩⟩

namespace OrdinalCharts

variable {q : E ⟶ B} (C : OrdinalCharts κ μ q)

/-- Retain the projected base cell and replace the point in its fiber by its label. -/
noncomputable def comparisonEquiv (m n : Degree) :
    (E.obj m).obj n ≃ (C.regular.totalSpace.obj m).obj n :=
  (Equiv.sigmaFiberEquiv ((q.app m).app n)).symm.trans
    (Equiv.sigmaCongrRight fun x => (C.chart x).intervalEquiv)

theorem comparisonEquiv_natural (α : m ⟶ m') (β : n ⟶ n') (e : (E.obj m).obj n) :
    C.comparisonEquiv m' n' (mapCell E α β e) =
      mapCell C.regular.totalSpace α β (C.comparisonEquiv m n e) := by
  let x := (q.app m).app n e
  let a : Fiber q x := ⟨e, rfl⟩
  refine Eq.trans ?_ (C.regular.mapCell_mk α β x ((C.chart x).label_lt a)).symm
  refine OrdinalTable.cell_ext (T := C.table) (mapCell_natural q α β e) ?_
  exact (C.label_congr ⟨mapCell E α β e, rfl⟩ (mapFiber q α β a) rfl).trans
    (C.action_label α β a).symm

/-- The natural map from the original display to its ordinal total space. -/
noncomputable def comparison : E ⟶ C.regular.totalSpace :=
  homOfMapCell (fun {m n} => C.comparisonEquiv m n) C.comparisonEquiv_natural

theorem comparison_apply (e : (E.obj m).obj n) :
    (C.comparison.app m).app n e =
      ⟨(q.app m).app n e, (C.chart _).label ⟨e, rfl⟩, (C.chart _).label_lt ⟨e, rfl⟩⟩ := by
  rfl

theorem comparison_isIso : IsIso C.comparison := by
  let : ∀ m n, IsIso ((C.comparison.app m).app n) := fun m n =>
    (isIso_iff_bijective _).mpr (C.comparisonEquiv m n).bijective
  let : ∀ m, IsIso (C.comparison.app m) := fun m => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The comparison is cartesian over the identity of the base. -/
theorem comparison_isPullback : IsPullback C.comparison q C.regular.proj (𝟙 B) := by
  let := C.comparison_isIso
  apply IsPullback.of_horiz_isIso
  constructor
  ext m n e
  rfl

end OrdinalCharts

namespace OrdinalTable

/-- A realization supplies a cartesian comparison with the canonical total space. -/
theorem Realizable.exists_comparison {T : OrdinalTable μ B} (h : T.Realizable κ) :
    ∃ A : SmallReedyDisplay B κ, ∃ a : A.total ⟶ h.regular.totalSpace,
      IsPullback a A.proj h.regular.proj (𝟙 B) := by
  obtain ⟨A, C, rfl⟩ := h
  exact ⟨A, C.comparison, C.comparison_isPullback⟩

/-- Local presentations give a small relative Reedy projection on the
canonical total space. -/
theorem projection_of_bisimplex (T : OrdinalTable μ B)
    (h : ∀ m n (b : bisimplex m n ⟶ B), (T.reindex b).Realizable κ) :
    IsReedyFibration (T.regular_of_bisimplex h).proj ∧
      HasSmallFibers (T.regular_of_bisimplex h).proj κ := by
  let r := T.regular_of_bisimplex h
  apply (smallReedyDisplay_iff_cartesianBisimplex _ _).mpr
  intro m n b
  obtain ⟨A, a, ha⟩ := (h m n b).exists_comparison
  refine ⟨A, a ≫ r.reindexMap b, ?_⟩
  simpa only [Category.id_comp] using ha.paste_horiz (r.reindex_isPullback b)

theorem Regular.bounded {T : OrdinalTable μ B} (r : T.Regular)
    (hs : HasSmallFibers r.proj κ) {m n : Degree} (x : (B.obj m).obj n) :
    Cardinal.mk (Set.Iio (T.cut x)) < κ := by
  rw [← Cardinal.mk_congr (r.fiberInterval x)]
  exact Cardinal.lift_lt.mp (hs x)

/-- A table is realizable as soon as its restriction to each bisimplex is.
No compatibility of the chosen local presentations is required. -/
theorem realizable_of_bisimplex (T : OrdinalTable μ B)
    (h : ∀ m n (b : bisimplex m n ⟶ B), (T.reindex b).Realizable κ) : T.Realizable κ := by
  let r := T.regular_of_bisimplex h
  have hp := T.projection_of_bisimplex h
  exact ⟨⟨_, r.proj, hp.1, hp.2⟩, r.charts (r.bounded hp.2), r.charts_table (r.bounded hp.2)⟩

end OrdinalTable

end RzkBridge
