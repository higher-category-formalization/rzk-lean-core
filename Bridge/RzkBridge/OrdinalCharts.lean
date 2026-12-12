module

public import RzkBridge.OrdinalDisplays

public section

/-!
# Extending selected ordinal coordinates across a monomorphism

Labels live in a fixed ordinal shared by all fibers. An actual cartesian
square over a mono lets us retain previously chosen labels on the smaller
base. The two simplicial actions then have literally the same graphs there.

The larger small Reedy display and the cartesian square are inputs. This
does not construct an extension of the fibration or a generic classifier.
-/

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces
open scoped Ordinal

namespace RzkBridge

universe u

variable {κ μ : Cardinal.{u}}

/-- A bijection onto an initial interval of a fixed ordinal. The cut may
be any ordinal below the bound, including a noninitial ordinal. -/
@[ext] structure OrdinalChart (κ μ : Cardinal.{u}) (T : Type u) where
  cut : μ.ord.ToType
  small : Ordinal.typein (α := μ.ord.ToType) (· < ·) cut < κ.ord
  label : T ↪ μ.ord.ToType
  range_eq : Set.range label = Set.Iio cut

/-- Transport a selected chart without changing its cut. -/
@[expose] def OrdinalChart.comap {S T : Type u} (C : OrdinalChart κ μ T) (e : S ≃ T) :
    OrdinalChart κ μ S where
  cut := C.cut
  small := C.small
  label := e.toEmbedding.trans C.label
  range_eq := (e.surjective.range_comp C.label).trans C.range_eq

/-- Realize a small type inside the common ordinal using coordinates
in its initial ordinal. -/
noncomputable def OrdinalChart.ofEquiv {T : Type u} (le : κ ≤ μ)
    (small : Cardinal.mk T < κ) (e : (Cardinal.mk T).ord.ToType ≃ T) :
    OrdinalChart κ μ T := by
  have h : typeLT (Cardinal.mk T).ord.ToType < typeLT μ.ord.ToType := by
    rw [Ordinal.type_toType, Ordinal.type_toType]
    exact Cardinal.ord_lt_ord.mpr (small.trans_le le)
  let seg := Classical.choice (Ordinal.type_lt_iff.mp h)
  exact {
    cut := seg.top
    small := by
      rw [Ordinal.typein_top, Ordinal.type_toType]
      exact Cardinal.ord_lt_ord.mpr small
    label := e.symm.toEmbedding.trans seg.toRelEmbedding.toEmbedding
    range_eq := (e.symm.surjective.range_comp seg.toRelEmbedding).trans seg.range_eq_Iio }

variable {P E X B : BisimplicialSet.{u}}

/-- A selected chart at each bisimplex of the base of a display. -/
@[ext] structure OrdinalCharts (κ μ : Cardinal.{u}) (q : E ⟶ B) where
  chart : ∀ {m n : Degree} (b : (B.obj m).obj n), OrdinalChart κ μ (Fiber q b)

/-- All the actual fibers admit charts using their ordinal presentations. -/
noncomputable def SmallReedyDisplay.ordinalCharts (A : SmallReedyDisplay B κ) (le : κ ≤ μ) :
    OrdinalCharts κ μ A.proj where
  chart b := OrdinalChart.ofEquiv le (Cardinal.lift_lt.mp (A.small b)) (ordinalFiberEquiv A.proj b)

private noncomputable def extendFamily {S T : Type u} (f : S → T) {C : T → Type u}
    (old : ∀ s, C (f s)) (fallback : ∀ t, C t) (t : T) : C t := by
  classical
  exact if h : ∃ s, f s = t then h.choose_spec ▸ old h.choose else fallback t

private theorem extendFamily_apply {S T : Type u} {f : S → T} (hf : Function.Injective f)
    {C : T → Type u} (old : ∀ s, C (f s)) (fallback : ∀ t, C t) (s : S) :
    extendFamily f old fallback (f s) = old s := by
  have h : ∃ x, f x = f s := ⟨s, rfl⟩
  rw [extendFamily, dite_eq_left h]
  have he : ∀ x, f x = f s → HEq (old x) (old s) := fun x e => by rw [hf e]
  exact eq_of_heq ((eqRec_heq _ _).trans (he h.choose h.choose_spec))

namespace OrdinalCharts

variable {a : P ⟶ E} {p : P ⟶ X} {q : E ⟶ B} {i : X ⟶ B}

/-- The graph of the restriction between two labeled fibers, in a
common type independent of the base and the display. -/
def graph (C : OrdinalCharts κ μ p) {m m' n n' : Degree}
    (α : m ⟶ m') (β : n ⟶ n') (x : (X.obj m).obj n) :
    Set (μ.ord.ToType × μ.ord.ToType) :=
  {st | ∃ e : Fiber p x, (C.chart x).label e = st.1 ∧
    (C.chart (mapCell X α β x)).label (mapFiber p α β e) = st.2}

theorem mem_graph (C : OrdinalCharts κ μ p) {m m' n n' : Degree}
    (α : m ⟶ m') (β : n ⟶ n') (x : (X.obj m).obj n) (s t : μ.ord.ToType) :
    (s, t) ∈ C.graph α β x ↔ ∃ e : Fiber p x, (C.chart x).label e = s ∧
      (C.chart (mapCell X α β x)).label (mapFiber p α β e) = t := Iff.rfl

private theorem label_transport (C : OrdinalCharts κ μ q) {m n : Degree}
    {b b' : (B.obj m).obj n} (h : b = b') (e : Fiber q b) :
    (C.chart b').label (e.transport h) = (C.chart b).label e := by
  subst b'
  rfl

/-- If labels agree in a cartesian square, then the graphs agree
for every pair of simplicial operators, including at degenerate cells. -/
theorem graph_eq (h : IsPullback a p q i) (C : OrdinalCharts κ μ p) (D : OrdinalCharts κ μ q)
    (labels : ∀ {m n : Degree} (x : (X.obj m).obj n) (e : Fiber p x),
      (D.chart ((i.app m).app n x)).label (fiberEquiv h x e) = (C.chart x).label e)
    {m m' n n' : Degree} (α : m ⟶ m') (β : n ⟶ n') (x : (X.obj m).obj n) :
    D.graph α β ((i.app m).app n x) = C.graph α β x := by
  ext ⟨s, t⟩
  rw [mem_graph, mem_graph, ← (fiberEquiv h x).exists_congr_right]
  apply exists_congr
  intro e
  rw [labels, ← fiberEquiv_natural h, label_transport, labels]

/-- Restrict selected charts along any cartesian square. -/
@[expose] noncomputable def restrict (D : OrdinalCharts κ μ q) (h : IsPullback a p q i) :
    OrdinalCharts κ μ p where
  chart {m n} x := (D.chart ((i.app m).app n x)).comap (fiberEquiv h x)

theorem restrict_cut (D : OrdinalCharts κ μ q) (h : IsPullback a p q i)
    {m n : Degree} (x : (X.obj m).obj n) :
    ((D.restrict h).chart x).cut = (D.chart ((i.app m).app n x)).cut := rfl

theorem restrict_label (D : OrdinalCharts κ μ q) (h : IsPullback a p q i)
    {m n : Degree} (x : (X.obj m).obj n) (e : Fiber p x) :
    ((D.restrict h).chart x).label e = (D.chart ((i.app m).app n x)).label (fiberEquiv h x e) :=
  rfl

theorem restrict_graph (D : OrdinalCharts κ μ q) (h : IsPullback a p q i)
    {m m' n n' : Degree} (α : m ⟶ m') (β : n ⟶ n') (x : (X.obj m).obj n) :
    (D.restrict h).graph α β x = D.graph α β ((i.app m).app n x) :=
  (graph_eq h (D.restrict h) D (fun _ _ => rfl) α β x).symm

variable {A : SmallReedyDisplay B κ} {j : P ⟶ A.total}

/-- Use the given labels over the old base and initial ordinals elsewhere. -/
noncomputable def extend (C : OrdinalCharts κ μ p) (le : κ ≤ μ)
    (h : IsPullback j p A.proj i) [Mono i] : OrdinalCharts κ μ A.proj where
  chart {m n} := extendFamily (fun x => (i.app m).app n x)
    (fun x => (C.chart x).comap (fiberEquiv h x).symm)
    (A.ordinalCharts le).chart

/-- On the image of a mono the chosen chart is precisely the transported one. -/
theorem extend_chart (C : OrdinalCharts κ μ p) (le : κ ≤ μ)
    (h : IsPullback j p A.proj i) [Mono i] {m n : Degree} (x : (X.obj m).obj n) :
    ((C.extend le h).chart ((i.app m).app n x)) = (C.chart x).comap (fiberEquiv h x).symm :=
  extendFamily_apply (C := fun b : (B.obj m).obj n => OrdinalChart κ μ (Fiber A.proj b))
    (injective_of_mono ((bidegree m n).map i))
    (fun x => (C.chart x).comap (fiberEquiv h x).symm) (A.ordinalCharts le).chart x

theorem extend_cut (C : OrdinalCharts κ μ p) (le : κ ≤ μ)
    (h : IsPullback j p A.proj i) [Mono i] {m n : Degree} (x : (X.obj m).obj n) :
    ((C.extend le h).chart ((i.app m).app n x)).cut = (C.chart x).cut := by
  rw [extend_chart]
  rfl

theorem extend_label (C : OrdinalCharts κ μ p) (le : κ ≤ μ)
    (h : IsPullback j p A.proj i) [Mono i] {m n : Degree} (x : (X.obj m).obj n) (e : Fiber p x) :
    ((C.extend le h).chart ((i.app m).app n x)).label (fiberEquiv h x e) =
      (C.chart x).label e := by
  rw [extend_chart]
  exact congrArg (C.chart x).label ((fiberEquiv h x).symm_apply_apply e)

/-- Extension along a mono is a section of restriction on chart families. -/
theorem restrict_extend (C : OrdinalCharts κ μ p) (le : κ ≤ μ)
    (h : IsPullback j p A.proj i) [Mono i] :
    (C.extend le h).restrict h = C := by
  apply OrdinalCharts.ext
  funext m n x
  apply OrdinalChart.ext
  · exact C.extend_cut le h x
  · exact Function.Embedding.ext (C.extend_label le h x)

/-- Both simplicial actions restrict to exactly the prescribed graphs. -/
theorem extend_graph (C : OrdinalCharts κ μ p) (le : κ ≤ μ)
    (h : IsPullback j p A.proj i) [Mono i] {m m' n n' : Degree}
    (α : m ⟶ m') (β : n ⟶ n') (x : (X.obj m).obj n) :
    (C.extend le h).graph α β ((i.app m).app n x) = C.graph α β x := by
  rw [← restrict_graph _ h, restrict_extend]

end OrdinalCharts

end RzkBridge
