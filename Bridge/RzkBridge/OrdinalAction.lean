module

public import RzkBridge.OrdinalTables
public import RzkBridge.ReedyLocality

public section

/-!
# Simplicial actions from ordinal tables

A regular table has a functional graph on each prescribed interval. The
laws can be checked at the identity pairs in representables. Its action
takes values in a common ordinal, so its equations require no transports.
-/

open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ μ : Cardinal.{u}} {E B X : BisimplicialSet.{u}}
variable {m n m' n' m'' n'' : Degree}

theorem mapCell_id (B : BisimplicialSet.{u}) (x : (B.obj m).obj n) :
    mapCell B (𝟙 m) (𝟙 n) x = x := by
  simp [mapCell]

theorem mapCell_comp (B : BisimplicialSet.{u}) (α : m ⟶ m') (β : n ⟶ n')
    (γ : m' ⟶ m'') (δ : n' ⟶ n'') (x : (B.obj m).obj n) :
    mapCell B (α ≫ γ) (β ≫ δ) x = mapCell B γ δ (mapCell B α β x) := by
  simp only [mapCell, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact congrArg ((B.obj m'').map δ ·)
    (ConcreteCategory.congr_hom ((B.map γ).naturality β) ((B.map α).app n x)).symm

theorem OrdinalChart.label_lt {S : Type u} (C : OrdinalChart κ μ S) (e : S) :
    C.label e < C.cut := by
  change C.label e ∈ Set.Iio C.cut
  rw [← C.range_eq]
  exact Set.mem_range_self e

theorem OrdinalChart.exists_label {S : Type u} (C : OrdinalChart κ μ S)
    {s : μ.ord.ToType} (hs : s < C.cut) : ∃ e, C.label e = s := by
  change s ∈ Set.range C.label
  rw [C.range_eq]
  exact hs

/-- Each graph is a function between its prescribed intervals, and
the graphs respect identities and compositions of pairs of operators. -/
structure OrdinalTable.Regular (T : OrdinalTable μ B) : Prop where
  total : ∀ {m n m' n' : Degree} (α : m ⟶ m') (β : n ⟶ n') (x : (B.obj m).obj n)
    {s : μ.ord.ToType}, s < T.cut x → ∃! t, (s, t) ∈ T.graph α β x
  bounds : ∀ {m n m' n' : Degree} (α : m ⟶ m') (β : n ⟶ n') (x : (B.obj m).obj n)
    {s t : μ.ord.ToType}, (s, t) ∈ T.graph α β x →
      s < T.cut x ∧ t < T.cut (mapCell B α β x)
  id : ∀ {m n : Degree} (x : (B.obj m).obj n) (s t : μ.ord.ToType),
    (s, t) ∈ T.graph (𝟙 m) (𝟙 n) x ↔ s < T.cut x ∧ s = t
  comp : ∀ {m n m' n' m'' n'' : Degree} (α : m ⟶ m') (β : n ⟶ n')
    (γ : m' ⟶ m'') (δ : n' ⟶ n'') (x : (B.obj m).obj n) (s r : μ.ord.ToType),
    (s, r) ∈ T.graph (α ≫ γ) (β ≫ δ) x ↔
      ∃ t, (s, t) ∈ T.graph α β x ∧ (t, r) ∈ T.graph γ δ (mapCell B α β x)

namespace OrdinalCharts

variable {q : E ⟶ B}

theorem label_congr (C : OrdinalCharts κ μ q) {x y : (B.obj m).obj n}
    (e : Fiber q x) (e' : Fiber q y) (h : e.val = e'.val) :
    (C.chart x).label e = (C.chart y).label e' := by
  have hxy := e.property.symm.trans ((congrArg ((q.app m).app n ·) h).trans e'.property)
  subst y
  rw [Subtype.ext h]

/-- Actual labeled fibers always produce a regular table. -/
theorem regular (C : OrdinalCharts κ μ q) : C.table.Regular where
  total α β x s hs := by
    obtain ⟨e, he⟩ := (C.chart x).exists_label hs
    refine ⟨_, (C.mem_graph α β x s _).mpr ⟨e, he, rfl⟩, ?_⟩
    intro t ht
    obtain ⟨e', he', ht'⟩ := (C.mem_graph α β x s t).mp ht
    obtain rfl := (C.chart x).label.injective (he'.trans he.symm)
    exact ht'.symm
  bounds α β x s t h := by
    obtain ⟨e, rfl, rfl⟩ := (C.mem_graph α β x s t).mp h
    exact ⟨(C.chart x).label_lt e, (C.chart _).label_lt _⟩
  id x s t := by
    rw [table, C.mem_graph]
    constructor
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨(C.chart x).label_lt e, C.label_congr _ _ (mapCell_id E e.val).symm⟩
    · rintro ⟨hs, rfl⟩
      obtain ⟨e, he⟩ := (C.chart x).exists_label hs
      exact ⟨e, he, (C.label_congr _ e (mapCell_id E e.val)).trans he⟩
  comp α β γ δ x s r := by
    simp only [table, C.mem_graph]
    constructor
    · rintro ⟨e, he, hr⟩
      exact ⟨_, ⟨e, he, rfl⟩, mapFiber q α β e, rfl,
        (C.label_congr _ _ (mapCell_comp E α β γ δ e.val).symm).trans hr⟩
    · rintro ⟨t, ⟨e, he, ht⟩, e', ht', hr⟩
      obtain rfl := (C.chart _).label.injective (ht'.trans ht.symm)
      exact ⟨e, he, (C.label_congr _ _ (mapCell_comp E α β γ δ e.val)).trans hr⟩

end OrdinalCharts

namespace OrdinalTable

variable {T : OrdinalTable μ B}

theorem Realizable.regular (h : T.Realizable κ) : T.Regular := by
  obtain ⟨A, C, rfl⟩ := h
  exact C.regular

theorem Regular.reindex (h : T.Regular) (f : X ⟶ B) : (T.reindex f).Regular where
  total α β x _ hs := h.total α β _ hs
  bounds α β x _ _ hm := by
    simpa only [OrdinalTable.reindex, mapCell_natural] using h.bounds α β _ hm
  id x s t := h.id _ s t
  comp α β γ δ x s r := by
    simpa only [OrdinalTable.reindex, mapCell_natural] using
      h.comp α β γ δ ((f.app _).app _ x) s r

private theorem bisimplexMap_id_cell (x : (B.obj m).obj n) :
    ((bisimplexMap x).app m).app n (bisimplexId m.unop.len n.unop.len) = x :=
  bisimplexMap_id x

/-- The action laws are local at the source cell of each graph. -/
theorem regular_of_bisimplex_regular (T : OrdinalTable μ B)
    (h : ∀ m n (b : bisimplex m n ⟶ B), (T.reindex b).Regular) : T.Regular where
  total {m n _ _} α β x s := by
    simpa only [reindex, bisimplexMap_id_cell] using
      (h _ _ (bisimplexMap x)).total α β (bisimplexId m.unop.len n.unop.len) (s := s)
  bounds {m n _ _} α β x s t := by
    simpa only [reindex, mapCell_natural, bisimplexMap_id_cell] using
      (h _ _ (bisimplexMap x)).bounds α β (bisimplexId m.unop.len n.unop.len) (s := s) (t := t)
  id {m n} x s t := by
    simpa only [reindex, bisimplexMap_id_cell] using
      (h _ _ (bisimplexMap x)).id (bisimplexId m.unop.len n.unop.len) s t
  comp {m n _ _ _ _} α β γ δ x s r := by
    simpa only [reindex, mapCell_natural, bisimplexMap_id_cell] using
      (h _ _ (bisimplexMap x)).comp α β γ δ (bisimplexId m.unop.len n.unop.len) s r

/-- Realizability over every bisimplex suffices to define the global action. -/
theorem regular_of_bisimplex (T : OrdinalTable μ B)
    (h : ∀ m n (b : bisimplex m n ⟶ B), (T.reindex b).Realizable κ) : T.Regular :=
  T.regular_of_bisimplex_regular fun m n b => (h m n b).regular

namespace Regular

variable (h : T.Regular) (α : m ⟶ m') (β : n ⟶ n')
variable (γ : m' ⟶ m'') (δ : n' ⟶ n'')
variable (x : (B.obj m).obj n) {s t : μ.ord.ToType} (hs : s < T.cut x)

/-- The unique target label associated to a source label. -/
noncomputable def action (h : T.Regular) (α : m ⟶ m') (β : n ⟶ n')
    (x : (B.obj m).obj n) {s : μ.ord.ToType} (hs : s < T.cut x) : μ.ord.ToType :=
  (h.total α β x hs).exists.choose

theorem action_mem : (s, h.action α β x hs) ∈ T.graph α β x :=
  (h.total α β x hs).exists.choose_spec

theorem action_lt : h.action α β x hs < T.cut (mapCell B α β x) :=
  (h.bounds α β x (h.action_mem α β x hs)).2

theorem action_eq_of_mem (hm : (s, t) ∈ T.graph α β x) : h.action α β x hs = t :=
  (h.total α β x hs).unique (h.action_mem α β x hs) hm

theorem action_id : h.action (𝟙 m) (𝟙 n) x hs = s :=
  h.action_eq_of_mem _ _ x hs ((h.id x s s).mpr ⟨hs, rfl⟩)

theorem action_comp :
    h.action (α ≫ γ) (β ≫ δ) x hs =
      h.action γ δ (mapCell B α β x) (h.action_lt α β x hs) :=
  h.action_eq_of_mem _ _ x hs ((h.comp α β γ δ x _ _).mpr
    ⟨_, h.action_mem α β x hs, h.action_mem γ δ _ (h.action_lt α β x hs)⟩)

theorem action_reindex (h : T.Regular) (f : X ⟶ B) (α : m ⟶ m') (β : n ⟶ n')
    (x : (X.obj m).obj n) {s : μ.ord.ToType} (hs : s < (T.reindex f).cut x) :
    (h.reindex f).action α β x hs = h.action α β ((f.app m).app n x) hs :=
  (h.reindex f).action_eq_of_mem α β x hs (h.action_mem α β _ hs)

end Regular
end OrdinalTable

/-- On a chart label the extracted action computes restriction in the display. -/
theorem OrdinalCharts.action_label {q : E ⟶ B} (C : OrdinalCharts κ μ q)
    (α : m ⟶ m') (β : n ⟶ n') {x : (B.obj m).obj n} (e : Fiber q x) :
    C.regular.action α β x ((C.chart x).label_lt e) =
      (C.chart (mapCell B α β x)).label (mapFiber q α β e) :=
  C.regular.action_eq_of_mem α β x _ ((C.mem_graph α β x _ _).mpr ⟨e, rfl, rfl⟩)

end RzkBridge
