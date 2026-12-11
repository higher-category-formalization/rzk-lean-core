import Semantics.CCTT

/-!
# Terms as sections of split comprehension

Terms are sections of the context projection. Chosen cartesian squares give
pairing and reindexing, with coherent maps over identity and composite
substitutions. The equations below derive from their universal properties.
-/

namespace Semantics

/-- An arrow to a context extension above a specified base substitution. -/
def ArrowOver (M : SplitComprehensionCat) {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (A : M.Ty Δ) :=
  { f : M.Subst Γ (M.ext Δ A) // M.compSubst (M.proj A) f = σ }

/-- A term of `A` over `Γ` is a section of the projection from `Γ.A`. -/
abbrev Section (M : SplitComprehensionCat) {Γ : M.Ctx} (A : M.Ty Γ) :=
  ArrowOver M (M.idSubst Γ) A

/-- Transport a section along an equality of its types over one context. -/
def Section.transport {M : SplitComprehensionCat} {Γ : M.Ctx} {A B : M.Ty Γ}
    (h : A = B) (a : Section M A) : Section M B := h ▸ a

theorem Section.transport_trans {M : SplitComprehensionCat} {Γ : M.Ctx} {A B C : M.Ty Γ}
    (h : A = B) (k : B = C) (a : Section M A) :
    (a.transport h).transport k = a.transport (h.trans k) := by
  cases h
  cases k
  rfl

/-- Precompose an arrow above `τ` to obtain an arrow above `τ ∘ σ`. -/
def ArrowOver.precomp {M : SplitComprehensionCat} {Γ Δ Θ : M.Ctx} {τ : M.Subst Δ Θ}
    {A : M.Ty Θ} (f : ArrowOver M τ A) (σ : M.Subst Γ Δ) :
    ArrowOver M (M.compSubst τ σ) A :=
  ⟨M.compSubst f.val σ, by rw [M.comp_assoc, f.property]⟩

/-- A chosen cartesian square of context extensions over a substitution. -/
structure ComprehensionSquare (M : SplitComprehensionCat) {Γ Δ : M.Ctx}
    (σ : M.Subst Γ Δ) (A : M.Ty Δ) where
  map : M.Subst (M.ext Γ (M.reindexTy σ A)) (M.ext Δ A)
  commutes : M.compSubst (M.proj A) map = M.compSubst σ (M.proj (M.reindexTy σ A))
  lift : ∀ {Θ : M.Ctx} (δ : M.Subst Θ Γ) (f : M.Subst Θ (M.ext Δ A)),
    M.compSubst (M.proj A) f = M.compSubst σ δ →
      { g : M.Subst Θ (M.ext Γ (M.reindexTy σ A)) //
        M.compSubst (M.proj (M.reindexTy σ A)) g = δ ∧ M.compSubst map g = f }
  lift_unique : ∀ {Θ : M.Ctx} (δ : M.Subst Θ Γ) (f : M.Subst Θ (M.ext Δ A))
    (h : M.compSubst (M.proj A) f = M.compSubst σ δ)
    (g : M.Subst Θ (M.ext Γ (M.reindexTy σ A))),
      M.compSubst (M.proj (M.reindexTy σ A)) g = δ → M.compSubst map g = f →
      g = (lift δ f h).val

private theorem ComprehensionSquare.hom_ext {M : SplitComprehensionCat} {Γ Δ Θ : M.Ctx}
    {σ : M.Subst Γ Δ} {A : M.Ty Δ} (s : ComprehensionSquare M σ A)
    {f g : M.Subst Θ (M.ext Γ (M.reindexTy σ A))}
    (hproj : M.compSubst (M.proj (M.reindexTy σ A)) f = M.compSubst (M.proj (M.reindexTy σ A)) g)
    (hmap : M.compSubst s.map f = M.compSubst s.map g) : f = g := by
  have h : M.compSubst (M.proj A) (M.compSubst s.map f) =
      M.compSubst σ (M.compSubst (M.proj (M.reindexTy σ A)) f) := by
    rw [M.comp_assoc, s.commutes, ← M.comp_assoc]
  exact (s.lift_unique _ _ h f rfl rfl).trans
    (s.lift_unique _ _ h g hproj.symm hmap.symm).symm

/-- Change the extension at the source of a substitution along an equality of types. -/
def changeSource {M : SplitComprehensionCat} {Γ Δ : M.Ctx} {A B : M.Ty Γ} (h : A = B)
    (f : M.Subst (M.ext Γ A) Δ) : M.Subst (M.ext Γ B) Δ := h ▸ f

private theorem comp_changeSource {M : SplitComprehensionCat} {Γ Δ : M.Ctx} {A B : M.Ty Γ}
    (h : A = B) (f : M.Subst (M.ext Γ A) Δ) (a : Section M A) :
    M.compSubst (changeSource h f) (a.transport h).val = M.compSubst f a.val := by
  cases h
  rfl

/-- Split, chosen cartesian comprehension and the interpretation of type morphisms. -/
structure Comprehension (M : SplitComprehensionCat) where
  square : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (A : M.Ty Δ), ComprehensionSquare M σ A
  square_id : ∀ {Γ : M.Ctx} (A : M.Ty Γ),
    changeSource (M.reindexTy_id A) (square (M.idSubst Γ) A).map = M.idSubst (M.ext Γ A)
  square_comp : ∀ {Γ Δ Θ : M.Ctx} (τ : M.Subst Δ Θ) (σ : M.Subst Γ Δ) (A : M.Ty Θ),
    changeSource (M.reindexTy_comp τ σ A) (square (M.compSubst τ σ) A).map =
      M.compSubst (square τ A).map (square σ (M.reindexTy τ A)).map
  typeMap : ∀ {Γ : M.Ctx} {A B : M.Ty Γ}, M.TyHom A B → M.Subst (M.ext Γ A) (M.ext Γ B)
  typeMap_proj : ∀ {Γ : M.Ctx} {A B : M.Ty Γ} (f : M.TyHom A B),
    M.compSubst (M.proj B) (typeMap f) = M.proj A
  typeMap_id : ∀ {Γ : M.Ctx} (A : M.Ty Γ), typeMap (M.idTyHom A) = M.idSubst (M.ext Γ A)
  typeMap_comp : ∀ {Γ : M.Ctx} {A B C : M.Ty Γ} (g : M.TyHom B C) (f : M.TyHom A B),
    typeMap (M.compTyHom g f) = M.compSubst (typeMap g) (typeMap f)

namespace Comprehension

variable {M : SplitComprehensionCat} (P : Comprehension M)

/-- Pair a substitution and a term of the reindexed type. The projection is the substitution. -/
def pair {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (A : M.Ty Δ) (a : Section M (M.reindexTy σ A)) :
    ArrowOver M σ A :=
  ⟨M.compSubst (P.square σ A).map a.val,
    by rw [M.comp_assoc, (P.square σ A).commutes, ← M.comp_assoc, a.property, M.id_comp]⟩

/-- Recover the term of the pullback type from an arrow above `σ`. -/
def unpair {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (A : M.Ty Δ) (f : ArrowOver M σ A) :
    Section M (M.reindexTy σ A) :=
  let g := (P.square σ A).lift (M.idSubst Γ) f.val (by rw [f.property, M.id_comp])
  ⟨g.val, g.property.1⟩

theorem pair_unpair {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (A : M.Ty Δ) (f : ArrowOver M σ A) :
    P.pair σ A (P.unpair σ A f) = f :=
  Subtype.ext ((P.square σ A).lift (M.idSubst Γ) f.val (by rw [f.property, M.id_comp])).property.2

theorem unpair_pair {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (A : M.Ty Δ)
    (a : Section M (M.reindexTy σ A)) : P.unpair σ A (P.pair σ A a) = a :=
  Subtype.ext ((P.square σ A).lift_unique (M.idSubst Γ) (P.pair σ A a).val
    (by rw [(P.pair σ A a).property, M.id_comp]) a.val a.property rfl).symm

/-- Pull a section back along a substitution using the chosen square. -/
def reindex {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) {A : M.Ty Δ} (a : Section M A) :
    Section M (M.reindexTy σ A) :=
  P.unpair σ A ⟨M.compSubst a.val σ, by rw [M.comp_assoc, a.property, M.comp_id]⟩

theorem pair_reindex {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) {A : M.Ty Δ} (a : Section M A) :
    (P.pair σ A (P.reindex σ a)).val = M.compSubst a.val σ :=
  congrArg Subtype.val (P.pair_unpair σ A _)

/-- Substitution along the identity, transported along the model's type equality. -/
theorem reindex_id {Γ : M.Ctx} {A : M.Ty Γ} (a : Section M A) :
    (P.reindex (M.idSubst Γ) a).transport (M.reindexTy_id A) = a := by
  let b := P.reindex (M.idSubst Γ) a
  apply Subtype.ext
  calc
    (b.transport (M.reindexTy_id A)).val =
        M.compSubst (M.idSubst (M.ext Γ A)) (b.transport (M.reindexTy_id A)).val :=
      (M.comp_id _).symm
    _ = (P.pair (M.idSubst Γ) A b).val := by
      rw [← P.square_id A]
      exact comp_changeSource _ _ _
    _ = M.compSubst a.val (M.idSubst Γ) := P.pair_reindex _ _
    _ = a.val := M.id_comp _

private theorem pair_comp {Γ Δ Θ : M.Ctx} (τ : M.Subst Δ Θ) (σ : M.Subst Γ Δ) (A : M.Ty Θ)
    (b : Section M (M.reindexTy (M.compSubst τ σ) A)) :
    (P.pair (M.compSubst τ σ) A b).val = M.compSubst (P.square τ A).map
      (P.pair σ (M.reindexTy τ A) (b.transport (M.reindexTy_comp τ σ A))).val := by
  change M.compSubst (P.square (M.compSubst τ σ) A).map b.val =
    M.compSubst (P.square τ A).map (M.compSubst (P.square σ (M.reindexTy τ A)).map
      (b.transport (M.reindexTy_comp τ σ A)).val)
  rw [M.comp_assoc, ← P.square_comp]
  exact (comp_changeSource _ _ _).symm

private theorem unpair_precomp {Γ Δ Θ : M.Ctx} (τ : M.Subst Δ Θ) (σ : M.Subst Γ Δ) (A : M.Ty Θ)
    (f : ArrowOver M τ A) :
    (P.unpair (M.compSubst τ σ) A (f.precomp σ)).transport (M.reindexTy_comp τ σ A) =
      P.reindex σ (P.unpair τ A f) := by
  let b := P.unpair (M.compSubst τ σ) A (f.precomp σ)
  let b' := b.transport (M.reindexTy_comp τ σ A)
  let c := P.reindex σ (P.unpair τ A f)
  have hf : (P.pair (M.compSubst τ σ) A b).val = M.compSubst f.val σ :=
    congrArg Subtype.val (P.pair_unpair (M.compSubst τ σ) A (f.precomp σ))
  have hpair : P.pair σ (M.reindexTy τ A) b' = P.pair σ (M.reindexTy τ A) c := by
    apply Subtype.ext
    apply (P.square τ A).hom_ext
    · rw [(P.pair σ (M.reindexTy τ A) b').property, (P.pair σ (M.reindexTy τ A) c).property]
    · calc
        _ = (P.pair (M.compSubst τ σ) A b).val := (P.pair_comp τ σ A b).symm
        _ = M.compSubst f.val σ := hf
        _ = M.compSubst (P.pair τ A (P.unpair τ A f)).val σ := by rw [P.pair_unpair]
        _ = _ := by
          change M.compSubst (M.compSubst (P.square τ A).map (P.unpair τ A f).val) σ =
            M.compSubst (P.square τ A).map (P.pair σ (M.reindexTy τ A) c).val
          rw [← M.comp_assoc, P.pair_reindex]
  have hu := congrArg (P.unpair σ (M.reindexTy τ A)) hpair
  simpa only [P.unpair_pair] using hu

/-- Composite substitution agrees with iterated substitution after transport. -/
theorem reindex_comp {Γ Δ Θ : M.Ctx} (τ : M.Subst Δ Θ) (σ : M.Subst Γ Δ) {A : M.Ty Θ}
    (a : Section M A) :
    (P.reindex (M.compSubst τ σ) a).transport (M.reindexTy_comp τ σ A) =
      P.reindex σ (P.reindex τ a) := by
  let f : ArrowOver M τ A :=
    ⟨M.compSubst a.val τ, by rw [M.comp_assoc, a.property, M.comp_id]⟩
  have hf : f.precomp σ =
      (⟨M.compSubst a.val (M.compSubst τ σ),
        by rw [M.comp_assoc, a.property, M.comp_id]⟩ : ArrowOver M (M.compSubst τ σ) A) :=
    Subtype.ext (M.comp_assoc a.val τ σ).symm
  have h := P.unpair_precomp τ σ A f
  rw [hf] at h
  exact h

/-- The generic variable over `Γ.A` corresponds to the identity on `Γ.A`. -/
def generic {Γ : M.Ctx} (A : M.Ty Γ) : Section M (M.reindexTy (M.proj A) A) :=
  P.unpair (M.proj A) A ⟨M.idSubst (M.ext Γ A), M.id_comp (M.proj A)⟩

theorem pair_generic {Γ : M.Ctx} (A : M.Ty Γ) :
    (P.pair (M.proj A) A (P.generic A)).val = M.idSubst (M.ext Γ A) :=
  congrArg Subtype.val (P.pair_unpair (M.proj A) A _)

private theorem unpair_transport {Γ Δ : M.Ctx} {σ τ : M.Subst Γ Δ} (h : σ = τ) (A : M.Ty Δ)
    (f : ArrowOver M σ A) :
    (P.unpair σ A f).transport (congrArg (fun δ => M.reindexTy δ A) h) =
      P.unpair τ A ⟨f.val, f.property.trans h⟩ := by
  subst τ
  rfl

/-- Substituting a pair into the generic variable recovers the paired term. -/
theorem reindex_generic_pair {Γ Δ : M.Ctx} (σ : M.Subst Γ Δ) (A : M.Ty Δ)
    (a : Section M (M.reindexTy σ A)) :
    (P.reindex (P.pair σ A a).val (P.generic A)).transport
      ((M.reindexTy_comp (M.proj A) (P.pair σ A a).val A).symm.trans
        (congrArg (fun δ => M.reindexTy δ A) (P.pair σ A a).property)) = a := by
  let pair := P.pair σ A a
  let f : ArrowOver M (M.proj A) A := ⟨M.idSubst (M.ext Δ A), M.id_comp (M.proj A)⟩
  let e := M.reindexTy_comp (M.proj A) pair.val A
  let k := congrArg (fun δ => M.reindexTy δ A) pair.property
  have he := P.unpair_precomp (M.proj A) pair.val A f
  change ((P.unpair (M.compSubst (M.proj A) pair.val) A (f.precomp pair.val)).transport e) =
    P.reindex pair.val (P.generic A) at he
  rw [← he, Section.transport_trans]
  rw [show e.trans (e.symm.trans k) = k from Subsingleton.elim _ _]
  rw [P.unpair_transport pair.property]
  have hpair : (⟨(f.precomp pair.val).val, (f.precomp pair.val).property.trans pair.property⟩ :
      ArrowOver M σ A) = pair := Subtype.ext (M.comp_id pair.val)
  rw [hpair]
  exact P.unpair_pair σ A a

/-- A type morphism acts on sections by composition over the base context. -/
def mapSection {Γ : M.Ctx} {A B : M.Ty Γ} (f : M.TyHom A B) (a : Section M A) : Section M B :=
  ⟨M.compSubst (P.typeMap f) a.val, by rw [M.comp_assoc, P.typeMap_proj, a.property]⟩

theorem mapSection_id {Γ : M.Ctx} {A : M.Ty Γ} (a : Section M A) :
    P.mapSection (M.idTyHom A) a = a := by
  apply Subtype.ext
  change M.compSubst (P.typeMap (M.idTyHom A)) a.val = a.val
  rw [P.typeMap_id, M.comp_id]

theorem mapSection_comp {Γ : M.Ctx} {A B C : M.Ty Γ} (g : M.TyHom B C) (f : M.TyHom A B)
    (a : Section M A) : P.mapSection (M.compTyHom g f) a = P.mapSection g (P.mapSection f a) := by
  apply Subtype.ext
  change M.compSubst (P.typeMap (M.compTyHom g f)) a.val =
    M.compSubst (P.typeMap g) (M.compSubst (P.typeMap f) a.val)
  rw [P.typeMap_comp, M.comp_assoc]

end Comprehension

-- Functions between types form a model with one constant Boolean type in each context.
private def boolTypes : SplitComprehensionCat where
  Ctx := Type
  Subst Γ Δ := Γ → Δ
  idSubst _ x := x
  compSubst τ σ x := τ (σ x)
  comp_id _ := rfl
  id_comp _ := rfl
  comp_assoc _ _ _ := rfl
  Ty _ := Unit
  TyHom _ _ := Bool → Bool
  idTyHom _ b := b
  compTyHom g f b := g (f b)
  reindexTy _ A := A
  reindexTy_id _ := rfl
  reindexTy_comp _ _ _ := rfl
  ext Γ _ := Γ × Bool
  proj _ := Prod.fst

private def boolSquare {Γ Δ : Type} (σ : Γ → Δ) (A : Unit) :
    ComprehensionSquare boolTypes σ A where
  map x := (σ x.1, x.2)
  commutes := rfl
  lift δ f h := ⟨fun x => (δ x, (f x).2), rfl, by
    funext x
    exact Prod.ext (congrFun h x).symm rfl⟩
  lift_unique δ f h g hproj hmap := by
    funext x
    have hsnd : (g x).2 = (f x).2 := congrArg (fun y : Δ × Bool => y.2) (congrFun hmap x)
    exact Prod.ext (congrFun hproj x) hsnd

private def boolComprehension : Comprehension boolTypes where
  square := boolSquare
  square_id _ := rfl
  square_comp _ _ _ := rfl
  typeMap f x := (x.1, f x.2)
  typeMap_proj _ := rfl
  typeMap_id _ := rfl
  typeMap_comp _ _ := rfl

-- The interpreted generic variable returns the actual Boolean in the extended context.
example : (boolComprehension.generic (Γ := Unit) ()).val ((), false) = (((), false), false) := rfl
example : (boolComprehension.generic (Γ := Unit) ()).val ((), true) = (((), true), true) := rfl

end Semantics
