module

public import RzkBridge.OrdinalCharts

public section

/-!
# Tables of selected ordinal coordinates

Each table records cuts and graphs over a base diagram in the same Lean
universe as the cells. Realizability requires these data to come from an
actual small Reedy display. This condition is propositional, so reindexing
tables does not depend on any choice of pullbacks or witnesses.
-/

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ μ : Cardinal.{u}} {P E X Y B : BisimplicialSet.{u}}

/-- The cuts and the labeled actions of both simplicial directions.
The raw data alone need not satisfy the simplicial identities. -/
@[ext] structure OrdinalTable (μ : Cardinal.{u}) (B : BisimplicialSet.{u}) : Type u where
  cut : ∀ {m n : Degree}, (B.obj m).obj n → μ.ord.ToType
  graph : ∀ {m m' n n' : Degree}, (m ⟶ m') → (n ⟶ n') → (B.obj m).obj n →
    Set (μ.ord.ToType × μ.ord.ToType)

/-- Substitution simply evaluates the old data at the image bisimplex. -/
@[expose] def OrdinalTable.reindex (T : OrdinalTable μ B) (f : X ⟶ B) : OrdinalTable μ X where
  cut {m n} x := T.cut ((f.app m).app n x)
  graph {m _ n _} α β x := T.graph α β ((f.app m).app n x)

theorem OrdinalTable.reindex_id (T : OrdinalTable μ B) : T.reindex (𝟙 B) = T := rfl

theorem OrdinalTable.reindex_comp (T : OrdinalTable μ B) (f : X ⟶ B) (g : Y ⟶ X) :
    T.reindex (g ≫ f) = (T.reindex f).reindex g := rfl

namespace OrdinalCharts

variable {a : P ⟶ E} {p : P ⟶ X} {q : E ⟶ B} {f : X ⟶ B}

/-- Forget the presentation of a family of labeled fibers. -/
@[expose] def table (C : OrdinalCharts κ μ q) : OrdinalTable μ B where
  cut b := (C.chart b).cut
  graph := C.graph

/-- Restriction along an actual pullback presents the reindexed table. -/
theorem restrict_table (C : OrdinalCharts κ μ q) (h : IsPullback a p q f) :
    (C.restrict h).table = C.table.reindex f := by
  apply OrdinalTable.ext
  · rfl
  · funext m m' n n' α β x
    exact C.restrict_graph h α β x

/-- Over a mono, any supplied cartesian extension of the small display
can be labeled to give exactly the prescribed table on the old base. -/
theorem extend_table {A : SmallReedyDisplay B κ} {j : P ⟶ A.total}
    (C : OrdinalCharts κ μ p) (le : κ ≤ μ) (h : IsPullback j p A.proj f) [Mono f] :
    (C.extend le h).table.reindex f = C.table := by
  rw [← restrict_table _ h, restrict_extend]

end OrdinalCharts

/-- A table is realizable when it records all the cuts and action graphs
of some selected charts on a small Reedy display. -/
@[expose] def OrdinalTable.Realizable (κ : Cardinal.{u}) (T : OrdinalTable μ B) : Prop :=
  ∃ A : SmallReedyDisplay B κ, ∃ C : OrdinalCharts κ μ A.proj, C.table = T

/-- An arbitrary base change preserves realizability. The pullback is
used only to construct a witness. -/
theorem OrdinalTable.Realizable.reindex {T : OrdinalTable μ B} (h : T.Realizable κ)
    (f : X ⟶ B) : (T.reindex f).Realizable κ := by
  obtain ⟨A, C, rfl⟩ := h
  let s := IsPullback.of_hasPullback A.proj f
  exact ⟨(A.baseChange s).display, C.restrict s, C.restrict_table s⟩

/-- The subtype retains no choice of a realizing display. -/
abbrev RealizedTable (κ μ : Cardinal.{u}) (B : BisimplicialSet.{u}) : Type u :=
  { T : OrdinalTable μ B // T.Realizable κ }

namespace RealizedTable

@[expose] def reindex (T : RealizedTable κ μ B) (f : X ⟶ B) : RealizedTable κ μ X :=
  ⟨T.val.reindex f, T.property.reindex f⟩

theorem reindex_id (T : RealizedTable κ μ B) : T.reindex (𝟙 B) = T := rfl

theorem reindex_comp (T : RealizedTable κ μ B) (f : X ⟶ B) (g : Y ⟶ X) :
    T.reindex (g ≫ f) = (T.reindex f).reindex g := rfl

/-- The table of a given small display with chosen coordinates. -/
@[expose] def ofCharts (A : SmallReedyDisplay B κ) (C : OrdinalCharts κ μ A.proj) :
    RealizedTable κ μ B :=
  ⟨C.table, A, C, rfl⟩

theorem ofCharts_reindex (A : SmallReedyDisplay B κ) (C : OrdinalCharts κ μ A.proj)
    {a : P ⟶ A.total} {p : P ⟶ X} {f : X ⟶ B} (h : IsPullback a p A.proj f) :
    (ofCharts A C).reindex f = ofCharts (A.baseChange h).display (C.restrict h) :=
  Subtype.ext (C.restrict_table h).symm

theorem ofCharts_extend {A : SmallReedyDisplay B κ} {D : SmallReedyDisplay X κ}
    {a : D.total ⟶ A.total} {f : X ⟶ B} [Mono f]
    (C : OrdinalCharts κ μ D.proj) (le : κ ≤ μ) (h : IsPullback a D.proj A.proj f) :
    (ofCharts A (C.extend le h)).reindex f = ofCharts D C :=
  Subtype.ext (C.extend_table le h)

end RealizedTable

/-- Realizable tables form a contravariant functor on bisimplicial sets. -/
@[expose] def ordinalTablePresheaf (κ μ : Cardinal.{u}) :
    (BisimplicialSet.{u})ᵒᵖ ⥤ Type u where
  obj X := RealizedTable κ μ X.unop
  map f := ↾fun T => T.reindex f.unop
  map_id _ := rfl
  map_comp _ _ := rfl

end RzkBridge
