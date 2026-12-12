import RzkCore.Bounded
import Semantics.DecodedUniverses

/-!
# Model-derived validity for raw judgments

Interpretations of expressions are partial. A valid judgment exhibits the
interpreted data and equality required by its form. Validity is a predicate of
the raw judgment at the model's fixed valuation, independent of a derivation.
When additional syntax is interpreted, adequacy must agree with the semantic
telescope and give coherent interpretations under substitution and conversion.
-/

namespace Semantics

universe u v w

/-- A semantic telescope is a sequence of actual context extensions. -/
inductive InterpretedTelescope (M : SplitComprehensionCat) : M.Ctx → Type _ where
  | base (Γ : M.Ctx) : InterpretedTelescope M Γ
  | extend {Γ : M.Ctx} : InterpretedTelescope M Γ → (A : M.Ty Γ) → InterpretedTelescope M (M.ext Γ A)

/-- An interpreted context contains its chosen telescope and the resulting context object. -/
abbrev InterpretedContext (M : SplitComprehensionCat) := Sigma (InterpretedTelescope M)

/-- A term with its interpreted type. -/
abbrev InterpretedTerm (M : SplitComprehensionCat) (Γ : M.Ctx) :=
  Sigma (fun A : M.Ty Γ => Section M A)

namespace InterpretedTelescope

variable {M : SplitComprehensionCat}

def depth {Γ : M.Ctx} : InterpretedTelescope M Γ → Nat
  | .base _ => 0
  | .extend older _ => older.depth + 1

/-- The newest variable is the generic section. Older sections pull back along the projection. -/
def lookup (P : Comprehension M) {Γ : M.Ctx} :
    InterpretedTelescope M Γ → Nat → Option (InterpretedTerm M Γ)
  | .base _, _ => none
  | .extend _ A, 0 => some ⟨M.reindexTy (M.proj A) A, P.generic A⟩
  | .extend older A, i + 1 =>
      (older.lookup P i).map fun ⟨B, b⟩ => ⟨M.reindexTy (M.proj A) B, P.reindex (M.proj A) b⟩

/-- Every index in the interpreted telescope has a semantic term. -/
theorem lookup_exists (P : Comprehension M) {Γ : M.Ctx} (tel : InterpretedTelescope M Γ)
    {i : Nat} (h : i < tel.depth) : ∃ a, tel.lookup P i = some a := by
  induction tel generalizing i with
  | base Γ => simp [depth] at h
  | extend older A ih =>
      cases i with
      | zero => exact ⟨_, rfl⟩
      | succ i =>
          obtain ⟨a, ha⟩ := ih (Nat.lt_of_succ_lt_succ h)
          simp [lookup, ha]

end InterpretedTelescope

/-- A presheaf in which to compare values of sections. Faithfulness only
compares two sections of the *same* type. No untyped operation constructs
sections, and there is no presumed equality between distinct types. -/
structure SectionValues {M : SplitComprehensionCat.{u,v,w}} (P : Comprehension M) where
  Value : M.Ctx → Type (max v w)
  pull : ∀ {Γ Δ}, M.Subst Γ Δ → Value Δ → Value Γ
  pull_id : ∀ {Γ} (x : Value Γ), pull (M.idSubst Γ) x = x
  pull_comp : ∀ {Γ Δ Θ} (τ : M.Subst Δ Θ) (σ : M.Subst Γ Δ) (x : Value Θ),
    pull (M.compSubst τ σ) x = pull σ (pull τ x)
  encode : ∀ {Γ} {A : M.Ty Γ}, Section M A → Value Γ
  faithful : ∀ {Γ} {A : M.Ty Γ} {a b : Section M A}, encode a = encode b → a = b
  natural : ∀ {Γ Δ} (σ : M.Subst Γ Δ) {A : M.Ty Δ} (a : Section M A),
    encode (P.reindex σ a) = pull σ (encode a)

namespace SectionValues

variable {M : SplitComprehensionCat} {Γ : M.Ctx} {A B : M.Ty Γ}

private theorem pack_eq {a : Section M A} {b : Section M B}
    (e : A = B) (h : a.transport e = b) :
    (⟨A, a⟩ : InterpretedTerm M Γ) = ⟨B, b⟩ := by
  cases e
  cases h
  rfl

/-- Keep the type tag. This recovers exact telescope lookup, even in a
model with no chosen identification between different fibers. -/
def tagged (P : Comprehension M) : SectionValues P where
  Value := InterpretedTerm M
  pull σ t := ⟨_, P.reindex σ t.2⟩
  pull_id t := pack_eq _ (P.reindex_id t.2)
  pull_comp τ σ t := pack_eq _ (P.reindex_comp τ σ t.2)
  encode a := ⟨_, a⟩
  faithful h := eq_of_heq (Sigma.mk.inj h).2
  natural := by intros; rfl

/-- Read the stored section, including all weakenings along projections,
then compare its value in the requested fiber. Missing indices stay missing. -/
def read {P : Comprehension M} (V : SectionValues P) (tel : InterpretedTelescope M Γ)
    (i : Nat) : Option (V.Value Γ) :=
  (tel.lookup P i).map fun t => V.encode t.2

theorem read_tagged (P : Comprehension M) (tel : InterpretedTelescope M Γ) (i : Nat) :
    (tagged P).read tel i = tel.lookup P i := by
  unfold read
  cases tel.lookup P i <;> rfl

end SectionValues

/-- Partial semantic data. `interpOtherTerm` is the extension point for non-variable
constructors. Variable interpretation follows from the actual context extensions. -/
structure PartialInterpretation (M : CCTTWithShapes) (limits : RzkCore.UniverseLimits) where
  comprehension : Comprehension M.toSplitComprehensionCat
  universes : DecodedUniverses M comprehension limits.height
  values : SectionValues comprehension := .tagged comprehension
  interpCtx : RzkCore.Context → Option (InterpretedContext M.toSplitComprehensionCat)
  interpType : RzkCore.Context → (G : InterpretedContext M.toSplitComprehensionCat) →
    RzkCore.Expr → Option (M.Ty G.1)
  interpOtherTerm : RzkCore.Context → (G : InterpretedContext M.toSplitComprehensionCat) →
    (A : M.Ty G.1) → RzkCore.Expr → Option (Section M.toSplitComprehensionCat A)
  interpCoercion : RzkCore.Context → (G : InterpretedContext M.toSplitComprehensionCat) →
    (A B : M.Ty G.1) → RzkCore.Expr → Option (M.TyHom A B)

namespace PartialInterpretation

variable {M : CCTTWithShapes} {limits : RzkCore.UniverseLimits} (I : PartialInterpretation M limits)

/-- A successful semantic context has a checked raw telescope and matches its depth. -/
def ContextReady (ctx : RzkCore.Context) (G : InterpretedContext M.toSplitComprehensionCat) : Prop :=
  I.interpCtx ctx = some G ∧ RzkCore.CheckedContext limits ctx ∧ G.2.depth = ctx.types.length

/-- Interpret a term as a section of the chosen type. A variable uses the
value of actual telescope lookup. The expected type need not be the stored one. -/
def TermDenotes (ctx : RzkCore.Context) (G : InterpretedContext M.toSplitComprehensionCat)
    (A : M.Ty G.1) (t : RzkCore.Expr) (a : Section M.toSplitComprehensionCat A) : Prop :=
  match t with
  | .var i => I.values.read G.2 i = some (I.values.encode a)
  | _ => I.interpOtherTerm ctx G A t = some a

/-- Fixed inputs determine at most one section. -/
theorem termDenotes_unique {ctx : RzkCore.Context} {G : InterpretedContext M.toSplitComprehensionCat}
    {A : M.Ty G.1} {t : RzkCore.Expr} {a b : Section M.toSplitComprehensionCat A}
    (ha : I.TermDenotes ctx G A t a) (hb : I.TermDenotes ctx G A t b) : a = b := by
  cases t <;> simp only [TermDenotes] at ha hb
  case var =>
    exact I.values.faithful (Option.some.inj (ha.symm.trans hb))
  all_goals exact Option.some.inj (ha.symm.trans hb)

/-- A valid raw judgment exhibits real semantic data. Conversion compares the chosen
interpretations by equality, and explicit subtyping exhibits a morphism over the context. -/
def Valid : RzkCore.Judgment → Prop
  | .isContext ctx => ∃ G, I.ContextReady ctx G
  | .isType ctx A l =>
      ∃ G, I.ContextReady ctx G ∧ ∃ A', I.interpType ctx G A = some A' ∧
        l.WellScoped limits.arity ∧
        ∃ i : Fin limits.height, i.val = l.eval limits.valuation ∧ I.universes.Small i A'
  | .hasType ctx t A =>
      ∃ G, I.ContextReady ctx G ∧ ∃ A', I.interpType ctx G A = some A' ∧
        ∃ a, I.TermDenotes ctx G A' t a
  | .convType ctx A B =>
      ∃ G, I.ContextReady ctx G ∧ ∃ A',
        I.interpType ctx G A = some A' ∧ I.interpType ctx G B = some A'
  | .typeEq ctx A B l =>
      ∃ G, I.ContextReady ctx G ∧ ∃ A',
        I.interpType ctx G A = some A' ∧ I.interpType ctx G B = some A' ∧
        l.WellScoped limits.arity ∧
        ∃ i : Fin limits.height, i.val = l.eval limits.valuation ∧ I.universes.Small i A'
  | .convTerm ctx t u A | .termEq ctx t u A =>
      ∃ G, I.ContextReady ctx G ∧ ∃ A', I.interpType ctx G A = some A' ∧
        ∃ a, I.TermDenotes ctx G A' t a ∧ I.TermDenotes ctx G A' u a
  | .subType ctx A B c =>
      ∃ G, I.ContextReady ctx G ∧ ∃ A' B',
        I.interpType ctx G A = some A' ∧ I.interpType ctx G B = some B' ∧
        ∃ m, I.interpCoercion ctx G A' B' c = some m

/-- Project the interpreted section from a valid term typing judgment. -/
theorem section_of_valid {ctx : RzkCore.Context} {t A : RzkCore.Expr}
    (h : I.Valid (.hasType ctx t A)) :
    ∃ G A', I.ContextReady ctx G ∧ I.interpType ctx G A = some A' ∧
      ∃ a : Section M.toSplitComprehensionCat A', I.TermDenotes ctx G A' t a := by
  obtain ⟨G, hctx, A', htype, a, ht⟩ := h
  exact ⟨G, A', hctx, htype, a, ht⟩

/-- A valid formation supplies a classifier code at the evaluated level. -/
theorem code_of_valid {ctx : RzkCore.Context} {A : RzkCore.Expr} {l : RzkCore.Level}
    (h : I.Valid (.isType ctx A l)) :
    ∃ G A', ∃ i : Fin limits.height, I.ContextReady ctx G ∧ I.interpType ctx G A = some A' ∧
      i.val = l.eval limits.valuation ∧
      ∃ a : I.universes.universes.Code G.1 i, I.universes.decode i a = A' := by
  obtain ⟨G, hctx, A', htype, _, i, hlevel, hsmall⟩ := h
  exact ⟨G, A', i, hctx, htype, hlevel, I.universes.classify i A' hsmall,
    I.universes.decode_classify i A' hsmall⟩

/-- Type conversion forces equality of the interpreted types. -/
theorem type_eq_of_valid {ctx : RzkCore.Context} {A B : RzkCore.Expr}
    {G : InterpretedContext M.toSplitComprehensionCat} {A' B' : M.Ty G.1}
    (h : I.Valid (.convType ctx A B)) (hctx : I.interpCtx ctx = some G)
    (hA : I.interpType ctx G A = some A') (hB : I.interpType ctx G B = some B') : A' = B' := by
  obtain ⟨G₀, hg, C, ha, hb⟩ := h
  have heq := Option.some.inj (hg.1.symm.trans hctx)
  subst G₀
  exact Option.some.inj (hA.symm.trans (ha.trans (hb.symm.trans hB)))

/-- Term conversion forces equality of the actual sections over the common interpreted type. -/
theorem term_eq_of_valid {ctx : RzkCore.Context} {t u A : RzkCore.Expr}
    {G : InterpretedContext M.toSplitComprehensionCat} {A' : M.Ty G.1}
    {a b : Section M.toSplitComprehensionCat A'} (h : I.Valid (.convTerm ctx t u A))
    (hctx : I.interpCtx ctx = some G) (hA : I.interpType ctx G A = some A')
    (ha : I.TermDenotes ctx G A' t a) (hb : I.TermDenotes ctx G A' u b) : a = b := by
  obtain ⟨G₀, hg, C, hc, c, ht, hu⟩ := h
  have hG := Option.some.inj (hg.1.symm.trans hctx)
  subst G₀
  have htype := Option.some.inj (hc.symm.trans hA)
  subst C
  exact (I.termDenotes_unique ha ht).trans (I.termDenotes_unique hu hb)

/-- A valid explicit coercion is represented by a map of extensions over the same base. -/
theorem coercion_of_valid {ctx : RzkCore.Context} {A B c : RzkCore.Expr}
    (h : I.Valid (.subType ctx A B c)) :
    ∃ G, I.ContextReady ctx G ∧ ∃ A' B',
      I.interpType ctx G A = some A' ∧ I.interpType ctx G B = some B' ∧
      ∃ m, I.interpCoercion ctx G A' B' c = some m ∧
        M.compSubst (M.proj B') (I.comprehension.typeMap m) = M.proj A' := by
  obtain ⟨G, hctx, A', B', ha, hb, m, hm⟩ := h
  exact ⟨G, hctx, A', B', ha, hb, m, hm, I.comprehension.typeMap_proj m⟩

/-- A variable judgment is valid when its annotation is interpreted by the type
of the actual lookup section. This equality is the variable coherence premise. -/
theorem valid_variable {ctx : RzkCore.Context} {G : InterpretedContext M.toSplitComprehensionCat}
    {i : Nat} {A : RzkCore.Expr} {A' : M.Ty G.1} {a : Section M.toSplitComprehensionCat A'}
    (hctx : I.ContextReady ctx G) (hA : I.interpType ctx G A = some A')
    (hlookup : G.2.lookup I.comprehension i = some ⟨A', a⟩) :
    I.Valid (.hasType ctx (.var i) A) :=
  ⟨G, hctx, A', hA, a, by simp only [TermDenotes, SectionValues.read, hlookup, Option.map_some]⟩

/-- The newest variable is valid at the weakening of the interpreted annotation. -/
theorem valid_newest_variable {ctx : RzkCore.Context} {Γ : M.Ctx}
    {tel : InterpretedTelescope M.toSplitComprehensionCat Γ} {A : RzkCore.Expr} {A' : M.Ty Γ}
    (hctx : I.ContextReady ctx ⟨M.ext Γ A', .extend tel A'⟩)
    (hA : I.interpType ctx ⟨M.ext Γ A', .extend tel A'⟩ A = some (M.reindexTy (M.proj A') A')) :
    I.Valid (.hasType ctx (.var 0) A) :=
  I.valid_variable hctx hA (a := I.comprehension.generic A') rfl

end PartialInterpretation
end Semantics
