module

public import RzkBridge.OrdinalAction

public section

/-!
# Total spaces of regular ordinal tables

Each cell is a pair of a base cell and a label below its cut. The action
gives the two simplicial operators together. Substitution only changes
the base coordinate, hence gives an actual cartesian square.
-/

open CategoryTheory Limits
open scoped CategoryTheory.Prod
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ μ : Cardinal.{u}} {E B X : BisimplicialSet.{u}}
variable {m n m' n' : Degree}

/-- Assemble a morphism from its action on cells in all bidegrees. -/
@[expose] def homOfMapCell (p : ∀ {m n : Degree}, (E.obj m).obj n → (B.obj m).obj n)
    (nat : ∀ {m n m' n' : Degree} (α : m ⟶ m') (β : n ⟶ n') (z : (E.obj m).obj n),
      p (mapCell E α β z) = mapCell B α β (p z)) : E ⟶ B where
  app m := {
    app _ := ↾p
    naturality := by
      intro n n' β
      ext z
      simpa [mapCell] using nat (𝟙 m) β z }
  naturality := by
    intro m m' α
    ext n z
    simpa [mapCell] using nat α (𝟙 n) z

namespace OrdinalTable

variable {T : OrdinalTable μ B}

theorem cell_ext {z z' : Σ x : (B.obj m).obj n, Set.Iio (T.cut x)}
    (hx : z.1 = z'.1) (hs : z.2.1 = z'.2.1) : z = z' := by
  rcases z with ⟨x, s, h⟩
  rcases z' with ⟨x', s', h'⟩
  change x = x' at hx
  change s = s' at hs
  subst x' s'
  rfl

namespace Regular

variable (h : T.Regular)

/-- The action of pairs of operators on the labeled cells. -/
@[expose, implicit_reducible] noncomputable def diagram (h : T.Regular) : Degree × Degree ⥤ Type u where
  obj mn := Σ x : (B.obj mn.1).obj mn.2, Set.Iio (T.cut x)
  map f := ↾fun z => ⟨mapCell B f.1 f.2 z.1, h.action f.1 f.2 z.1 z.2.2,
    h.action_lt f.1 f.2 z.1 z.2.2⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro z
    refine cell_ext (T := T) ?_ ?_
    exact (mapCell_id B z.1)
    exact (h.action_id z.1 z.2.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    refine cell_ext (T := T) ?_ ?_
    exact (mapCell_comp B f.1 f.2 g.1 g.2 z.1)
    exact (h.action_comp f.1 f.2 g.1 g.2 z.1 z.2.2)

/-- The bisimplicial set of labeled cells. -/
@[expose, implicit_reducible] noncomputable def totalSpace (h : T.Regular) : BisimplicialSet.{u} :=
  Functor.curry.obj h.diagram

theorem mapCell_mk (α : m ⟶ m') (β : n ⟶ n') (x : (B.obj m).obj n)
    {s : μ.ord.ToType} (hs : s < T.cut x) :
    mapCell h.totalSpace α β ⟨x, s, hs⟩ =
      ⟨mapCell B α β x, h.action α β x hs, h.action_lt α β x hs⟩ := by
  change (h.diagram.map (𝟙 m' ×ₘ β)) (h.diagram.map (α ×ₘ 𝟙 n) ⟨x, s, hs⟩) =
    h.diagram.map (α ×ₘ β) ⟨x, s, hs⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  simp

/-- Forget the label. -/
@[expose] noncomputable def proj (h : T.Regular) : h.totalSpace ⟶ B :=
  homOfMapCell (fun z => z.1) (by
    rintro m n m' n' α β ⟨x, s, hs⟩
    exact congrArg Sigma.fst (h.mapCell_mk α β x hs))

/-- The fiber over a cell consists precisely of the labels below its cut. -/
@[expose] noncomputable def fiberInterval (h : T.Regular) (x : (B.obj m).obj n) :
    Fiber h.proj x ≃ Set.Iio (T.cut x) where
  toFun e := ⟨e.1.2.1, by
    have he : e.1.1 = x := e.2
    exact (congrArg (fun y => e.1.2.1 < T.cut y) he).mp e.1.2.2⟩
  invFun s := ⟨⟨x, s⟩, rfl⟩
  left_inv e := Subtype.ext (cell_ext (T := T) e.2.symm rfl)
  right_inv _ := rfl

variable (bounded : ∀ {m n : Degree} (x : (B.obj m).obj n),
  Cardinal.mk (Set.Iio (T.cut x)) < κ)

/-- Use the second coordinate as the ordinal chart of each fiber. -/
@[expose] noncomputable def charts (h : T.Regular)
    (bounded : ∀ {m n : Degree} (x : (B.obj m).obj n), Cardinal.mk (Set.Iio (T.cut x)) < κ) :
    OrdinalCharts κ μ h.proj where
  chart x := {
    cut := T.cut x
    small := by
      rw [Cardinal.lt_ord, Ordinal.card_typein]
      exact bounded x
    label := (h.fiberInterval x).toEmbedding.trans (Function.Embedding.subtype _)
    range_eq := by
      exact ((h.fiberInterval x).surjective.range_comp Subtype.val).trans
        Subtype.range_coe_subtype }

private theorem map_label (α : m ⟶ m') (β : n ⟶ n') (x : (B.obj m).obj n)
    {s : μ.ord.ToType} (hs : s < T.cut x) :
    ((h.charts bounded).chart (mapCell B α β x)).label
      (mapFiber h.proj α β (b := x) ⟨⟨x, s, hs⟩, rfl⟩) = h.action α β x hs :=
  congrArg (fun z => z.2.1) (h.mapCell_mk α β x hs)

/-- The canonical charts recover all cuts and all graphs of the table. -/
theorem charts_table : (h.charts bounded).table = T := by
  apply OrdinalTable.ext
  · rfl
  · funext m m' n n' α β x
    ext ⟨s, t⟩
    rw [OrdinalCharts.table, OrdinalCharts.mem_graph]
    constructor
    · rintro ⟨⟨⟨y, u, hu⟩, hy⟩, rfl, rfl⟩
      change y = x at hy
      subst y
      rw [h.map_label bounded α β x hu]
      exact h.action_mem α β x hu
    · intro hm
      have hs := (h.bounds α β x hm).1
      exact ⟨⟨⟨x, s, hs⟩, rfl⟩, rfl,
        (h.map_label bounded α β x hs).trans (h.action_eq_of_mem α β x hs hm)⟩

/-- Substitution leaves the label unchanged. -/
@[expose] noncomputable def reindexMap (h : T.Regular) (f : X ⟶ B) :
    (h.reindex f).totalSpace ⟶ h.totalSpace :=
  homOfMapCell (fun {m n} z => ⟨(f.app m).app n z.1, z.2⟩) (by
    rintro m n m' n' α β ⟨x, s, hs⟩
    rw [(h.reindex f).mapCell_mk α β x hs]
    refine Eq.trans ?_ (h.mapCell_mk α β ((f.app m).app n x) hs).symm
    refine cell_ext (T := T) ?_ ?_
    · exact mapCell_natural f α β x
    · exact h.action_reindex f α β x hs)

/-- The square is cartesian in every bidegree. A compatible pair gives
the base cell in the new base and the label in the old total space. -/
theorem reindex_isPullback (f : X ⟶ B) :
    IsPullback (h.reindexMap f) (h.reindex f).proj h.proj f := by
  refine IsPullback.of_forall_isPullback_app fun m =>
    IsPullback.of_forall_isPullback_app fun n =>
      (Types.isPullback_iff _ _ _ _).mpr ⟨rfl, ?_, ?_⟩
  · rintro z z' ⟨hz, hx⟩
    refine cell_ext (T := T.reindex f) hx ?_
    exact congrArg (fun w => w.2.1) hz
  · rintro ⟨y, s, hs⟩ x hy
    change y = (f.app m).app n x at hy
    subst y
    exact ⟨⟨x, s, hs⟩, rfl, rfl⟩

end Regular
end OrdinalTable
end RzkBridge
