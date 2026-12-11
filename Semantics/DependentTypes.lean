import Semantics.Validity

/-!
# Dependent type operations in split comprehension

The model supplies chosen type formers and the stability of their defining
operations. Application, projection and based elimination use reindexing
along actual sections of the comprehension display.
-/

namespace Semantics

variable {M : SplitComprehensionCat}

namespace Comprehension

/-- A commuting square identifies the two pullbacks of any family. -/
theorem typeAlongSquare {Γ Δ Θ Ω : M.Ctx}
    {σ : M.Subst Γ Δ} {τ : M.Subst Δ Ω} {ρ : M.Subst Γ Θ} {κ : M.Subst Θ Ω}
    (commutes : M.compSubst τ σ = M.compSubst κ ρ) (A : M.Ty Ω) :
    M.reindexTy σ (M.reindexTy τ A) = M.reindexTy ρ (M.reindexTy κ A) :=
  (M.reindexTy_comp τ σ A).symm.trans
    ((congrArg (fun f => M.reindexTy f A) commutes).trans (M.reindexTy_comp κ ρ A))

private theorem reindex_congr (P : Comprehension M) {Γ Δ : M.Ctx}
    {f g : M.Subst Γ Δ} (e : f = g) {A : M.Ty Δ} (a : Section M A) :
    (P.reindex f a).transport (congrArg (fun h => M.reindexTy h A) e) = P.reindex g a := by
  cases e
  rfl

/-- Actual sections pulled back around a commuting square agree after the
corresponding type transport. -/
theorem reindexAlongSquare (P : Comprehension M) {Γ Δ Θ Ω : M.Ctx}
    {σ : M.Subst Γ Δ} {τ : M.Subst Δ Ω} {ρ : M.Subst Γ Θ} {κ : M.Subst Θ Ω}
    (commutes : M.compSubst τ σ = M.compSubst κ ρ) {A : M.Ty Ω} (a : Section M A) :
    (P.reindex σ (P.reindex τ a)).transport (typeAlongSquare commutes A) =
      P.reindex ρ (P.reindex κ a) := by
  let h := congrArg (fun f => M.reindexTy f A) commutes
  calc
    _ = ((P.reindex (M.compSubst τ σ) a).transport (M.reindexTy_comp τ σ A)).transport
          (typeAlongSquare commutes A) := congrArg (Section.transport (typeAlongSquare commutes A))
            (P.reindex_comp τ σ a).symm
    _ = ((P.reindex (M.compSubst τ σ) a).transport h).transport (M.reindexTy_comp κ ρ A) := by
          rw [Section.transport_trans, Section.transport_trans]
    _ = (P.reindex (M.compSubst κ ρ) a).transport (M.reindexTy_comp κ ρ A) :=
          congrArg (Section.transport (M.reindexTy_comp κ ρ A)) (P.reindex_congr commutes a)
    _ = _ := P.reindex_comp κ ρ a

/-- Instantiating an already reindexed family is the same as reindexing
the original instantiated family. -/
theorem instantiate_reindex (P : Comprehension M) {Γ Δ : M.Ctx}
    (σ : M.Subst Δ Γ) {A : M.Ty Γ} (B : M.Ty (M.ext Γ A)) (a : Section M A) :
    M.reindexTy σ (M.reindexTy a.val B) =
      M.reindexTy (P.reindex σ a).val (M.reindexTy (P.square σ A).map B) :=
  typeAlongSquare (P.pair_reindex σ a).symm B

/-- Pairing commutes with changing the base of the displayed section. -/
theorem pair_precomp (P : Comprehension M) {Γ Δ Θ : M.Ctx} (τ : M.Subst Δ Θ)
    (σ : M.Subst Γ Δ) (A : M.Ty Θ) (b : Section M (M.reindexTy τ A)) :
    M.compSubst (P.pair τ A b).val σ =
      (P.pair (M.compSubst τ σ) A
        ((P.reindex σ b).transport (M.reindexTy_comp τ σ A).symm)).val := by
  rw [P.pair_comp, Section.transport_trans]
  change M.compSubst (M.compSubst (P.square τ A).map b.val) σ =
    M.compSubst (P.square τ A).map (P.pair σ (M.reindexTy τ A) (P.reindex σ b)).val
  rw [← M.comp_assoc, P.pair_reindex]

private theorem pair_transported (P : Comprehension M) {Γ Δ : M.Ctx}
    {σ τ : M.Subst Γ Δ} (e : σ = τ) (A : M.Ty Δ) (b : Section M (M.reindexTy σ A)) :
    (P.pair σ A b).val =
      (P.pair τ A (b.transport (congrArg (fun f => M.reindexTy f A) e))).val := by
  cases e
  rfl

/-- The generic term is preserved by each chosen cartesian comparison. -/
theorem generic_square (P : Comprehension M) {Γ Δ : M.Ctx}
    (σ : M.Subst Δ Γ) (A : M.Ty Γ) :
    (P.reindex (P.square σ A).map (P.generic A)).transport
      (typeAlongSquare (P.square σ A).commutes A) = P.generic (M.reindexTy σ A) := by
  let s := P.square σ A
  let B := M.reindexTy σ A
  let v := (P.reindex s.map (P.generic A)).transport (typeAlongSquare s.commutes A)
  have e := P.pair_precomp (M.proj A) s.map A (P.generic A)
  rw [P.pair_generic, M.comp_id, P.pair_transported s.commutes, P.pair_comp,
    Section.transport_trans, Section.transport_trans] at e
  let w := P.pair (M.proj B) B v
  have hw : w.val = M.idSubst (M.ext Δ B) := by
    let h : M.compSubst (M.proj A) s.map = M.compSubst σ (M.proj B) := s.commutes
    exact (s.lift_unique _ _ h w.val w.property e.symm).trans
      (s.lift_unique _ _ h _ (M.id_comp _) (M.id_comp _)).symm
  have hp : w = P.pair (M.proj B) B (P.generic B) :=
    Subtype.ext (hw.trans (P.pair_generic B).symm)
  have hv := congrArg (P.unpair (M.proj B) B) hp
  unfold w at hv
  simpa only [P.unpair_pair] using hv

/-- Pairing around a square, with a transported family on the lower base. -/
theorem pair_square (P : Comprehension M) {Γ Δ Θ Ω : M.Ctx}
    {σ : M.Subst Γ Δ} {τ : M.Subst Δ Ω} {ρ : M.Subst Γ Θ} {κ : M.Subst Θ Ω}
    (commutes : M.compSubst τ σ = M.compSubst κ ρ) (A : M.Ty Ω)
    {B : M.Ty Θ} (e : M.reindexTy κ A = B) (b : Section M (M.reindexTy τ A)) :
    M.compSubst (P.pair τ A b).val σ =
      M.compSubst (changeSource e (P.square κ A).map)
        (P.pair ρ B ((P.reindex σ b).transport ((typeAlongSquare commutes A).trans
          (congrArg (M.reindexTy ρ) e)))).val := by
  cases e
  rw [P.pair_precomp, P.pair_transported commutes, P.pair_comp,
    Section.transport_trans, Section.transport_trans]
  rfl

end Comprehension

/-- Chosen dependent products and the bijection for their sections. The
model supplies preservation of the uncurried body under base substitution. -/
structure DependentProducts (P : Comprehension M) where
  form : ∀ {Γ : M.Ctx} (A : M.Ty Γ), M.Ty (M.ext Γ A) → M.Ty Γ
  intro : ∀ {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)},
    Section M B → Section M (form A B)
  body : ∀ {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)},
    Section M (form A B) → Section M B
  body_intro : ∀ {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (b : Section M B),
    body (intro b) = b
  intro_body : ∀ {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : Section M (form A B)), intro (body f) = f
  form_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)),
    M.reindexTy σ (form A B) = form (M.reindexTy σ A) (M.reindexTy (P.square σ A).map B)
  body_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : Section M (form A B)),
    body ((P.reindex σ f).transport (form_reindex σ A B)) = P.reindex (P.square σ A).map (body f)

namespace DependentProducts

variable {P : Comprehension M} (D : DependentProducts P) {Γ Δ : M.Ctx}
  {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}

/-- Application specializes the function body along the argument section. -/
def apply (f : Section M (D.form A B)) (a : Section M A) : Section M (M.reindexTy a.val B) :=
  P.reindex a.val (D.body f)

theorem beta (b : Section M B) (a : Section M A) : D.apply (D.intro b) a = P.reindex a.val b :=
  congrArg (P.reindex a.val) (D.body_intro b)

theorem intro_reindex (σ : M.Subst Δ Γ) (b : Section M B) :
    (P.reindex σ (D.intro b)).transport (D.form_reindex σ A B) = D.intro (P.reindex (P.square σ A).map b) := by
  have h := D.body_reindex σ (D.intro b)
  rw [D.body_intro] at h
  exact (D.intro_body _).symm.trans (congrArg D.intro h)

theorem apply_reindex (σ : M.Subst Δ Γ) (f : Section M (D.form A B)) (a : Section M A) :
    (P.reindex σ (D.apply f a)).transport (P.instantiate_reindex σ B a) =
      D.apply ((P.reindex σ f).transport (D.form_reindex σ A B)) (P.reindex σ a) := by
  change (P.reindex σ (P.reindex a.val (D.body f))).transport (P.instantiate_reindex σ B a) =
    P.reindex (P.reindex σ a).val (D.body ((P.reindex σ f).transport (D.form_reindex σ A B)))
  rw [D.body_reindex]
  exact P.reindexAlongSquare (P.pair_reindex σ a).symm (D.body f)

end DependentProducts

/-- The second component of a dependent pair lives over its own first component. -/
abbrev PairSections {Γ : M.Ctx} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :=
  Σ a : Section M A, Section M (M.reindexTy a.val B)

def PairSections.reindex (P : Comprehension M) {Γ Δ : M.Ctx}
    (σ : M.Subst Δ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (ab : PairSections A B) :
    PairSections (M.reindexTy σ A) (M.reindexTy (P.square σ A).map B) :=
  ⟨P.reindex σ ab.1, (P.reindex σ ab.2).transport (P.instantiate_reindex σ B ab.1)⟩

/-- Chosen dependent sums, with the dependent section correspondence. -/
structure DependentSums (P : Comprehension M) where
  form : ∀ {Γ : M.Ctx} (A : M.Ty Γ), M.Ty (M.ext Γ A) → M.Ty Γ
  pair : ∀ {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)},
    PairSections A B → Section M (form A B)
  components : ∀ {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)},
    Section M (form A B) → PairSections A B
  components_pair : ∀ {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (ab : PairSections A B),
    components (pair ab) = ab
  pair_components : ∀ {Γ : M.Ctx} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : Section M (form A B)), pair (components a) = a
  form_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)),
    M.reindexTy σ (form A B) = form (M.reindexTy σ A) (M.reindexTy (P.square σ A).map B)
  components_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : Section M (form A B)),
    components ((P.reindex σ a).transport (form_reindex σ A B)) = (components a).reindex P σ

namespace DependentSums

variable {P : Comprehension M} (D : DependentSums P) {Γ Δ : M.Ctx}
  {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}

def fst (p : Section M (D.form A B)) : Section M A := (D.components p).1

def snd (p : Section M (D.form A B)) : Section M (M.reindexTy (D.fst p).val B) :=
  (D.components p).2

private theorem PairSections.snd_eq {a b : PairSections A B} (e : a = b) :
    a.2.transport (congrArg (fun t : PairSections A B => M.reindexTy t.1.val B) e) = b.2 := by
  cases e
  rfl

theorem fst_beta (ab : PairSections A B) : D.fst (D.pair ab) = ab.1 :=
  congrArg Sigma.fst (D.components_pair ab)

theorem snd_beta (ab : PairSections A B) :
    (D.snd (D.pair ab)).transport (congrArg (fun a : Section M A => M.reindexTy a.val B)
      (D.fst_beta ab)) = ab.2 :=
  PairSections.snd_eq (D.components_pair ab)

theorem pair_reindex (σ : M.Subst Δ Γ) (ab : PairSections A B) :
    (P.reindex σ (D.pair ab)).transport (D.form_reindex σ A B) = D.pair (ab.reindex P σ) := by
  have h := D.components_reindex σ (D.pair ab)
  rw [D.components_pair] at h
  exact (D.pair_components _).symm.trans (congrArg D.pair h)

theorem fst_reindex (σ : M.Subst Δ Γ) (p : Section M (D.form A B)) :
    D.fst ((P.reindex σ p).transport (D.form_reindex σ A B)) = P.reindex σ (D.fst p) :=
  congrArg Sigma.fst (D.components_reindex σ p)

theorem snd_reindex (σ : M.Subst Δ Γ) (p : Section M (D.form A B)) :
    (D.snd ((P.reindex σ p).transport (D.form_reindex σ A B))).transport
      (congrArg (fun a : Section M (M.reindexTy σ A) =>
        M.reindexTy a.val (M.reindexTy (P.square σ A).map B)) (D.fst_reindex σ p)) =
    (P.reindex σ (D.snd p)).transport (P.instantiate_reindex σ B (D.fst p)) :=
  PairSections.snd_eq (D.components_reindex σ p)

end DependentSums

/-- A chosen terminal family with stable formation. Stability of the
canonical term follows from terminality. -/
structure UnitFamily (M : SplitComprehensionCat) where
  form : ∀ Γ : M.Ctx, M.Ty Γ
  element : ∀ Γ : M.Ctx, Section M (form Γ)
  unique : ∀ {Γ : M.Ctx} (a : Section M (form Γ)), a = element Γ
  form_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ), M.reindexTy σ (form Γ) = form Δ

theorem UnitFamily.element_reindex (D : UnitFamily M) (P : Comprehension M)
    {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ) :
    (P.reindex σ (D.element Γ)).transport (D.form_reindex σ) = D.element Δ :=
  D.unique _

namespace Comprehension

/-- Specializing the generic type along a section recovers the original type. -/
theorem sectionProjectionType {Γ : M.Ctx} {A : M.Ty Γ} (y : Section M A) :
    M.reindexTy y.val (M.reindexTy (M.proj A) A) = A :=
  (M.reindexTy_comp (M.proj A) y.val A).symm.trans
    ((congrArg (fun f => M.reindexTy f A) y.property).trans (M.reindexTy_id A))

/-- Pulling back a fixed endpoint and substituting the chosen point cancel. -/
theorem reindex_projection_section (P : Comprehension M) {Γ : M.Ctx}
    {A : M.Ty Γ} (y a : Section M A) :
    (P.reindex y.val (P.reindex (M.proj A) a)).transport (sectionProjectionType y) = a := by
  let e := congrArg (fun f => M.reindexTy f A) y.property
  calc
    _ = ((P.reindex (M.compSubst (M.proj A) y.val) a).transport e).transport (M.reindexTy_id A) := by
      rw [← P.reindex_comp, Section.transport_trans, Section.transport_trans]
    _ = (P.reindex (M.idSubst Γ) a).transport (M.reindexTy_id A) :=
      congrArg (Section.transport (M.reindexTy_id A)) (P.reindex_congr y.property a)
    _ = a := P.reindex_id a

/-- The generic endpoint specializes to the chosen argument itself. -/
theorem reindex_generic_section (P : Comprehension M) {Γ : M.Ctx}
    {A : M.Ty Γ} (y : Section M A) :
    (P.reindex y.val (P.generic A)).transport (sectionProjectionType y) = y := by
  let v := P.reindex (M.idSubst Γ) y
  let p := P.pair (M.idSubst Γ) A v
  have e : p.val = y.val := (P.pair_reindex (M.idSubst Γ) y).trans (M.id_comp y.val)
  have h := P.reindex_generic_pair (M.idSubst Γ) A v
  have same : (⟨p.val, p.property⟩ : Section M A) = y := Subtype.ext e
  have hp : (P.reindex p.val (P.generic A)).transport
      (sectionProjectionType (⟨p.val, p.property⟩ : Section M A)) = y := by
    exact (Section.transport_trans _ _ _).symm.trans
      ((congrArg (Section.transport (M.reindexTy_id A)) h).trans (P.reindex_id y))
  exact (congrArg (fun t : Section M A =>
    (P.reindex t.val (P.generic A)).transport (sectionProjectionType t)) same).symm.trans hp

end Comprehension

/-- Chosen homogeneous identity and reflexivity, stable under reindexing. -/
structure IdentityTypes (P : Comprehension M) where
  form : ∀ {Γ : M.Ctx} {A : M.Ty Γ}, Section M A → Section M A → M.Ty Γ
  refl : ∀ {Γ : M.Ctx} {A : M.Ty Γ} (a : Section M A), Section M (form a a)
  form_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ) {A : M.Ty Γ} (a y : Section M A),
    M.reindexTy σ (form a y) = form (P.reindex σ a) (P.reindex σ y)
  refl_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ) {A : M.Ty Γ} (a : Section M A),
    (P.reindex σ (refl a)).transport (form_reindex σ a a) = refl (P.reindex σ a)

namespace IdentityTypes

variable {P : Comprehension M} (D : IdentityTypes P) {Γ Δ : M.Ctx} {A : M.Ty Γ}

/-- Over the generic endpoint, paths start at the chosen point pulled back
from the base. -/
def pathBinder (a : Section M A) : M.Ty (M.ext Γ A) :=
  D.form (P.reindex (M.proj A) a) (P.generic A)

private theorem form_transport {X Y : M.Ty Γ} (e : X = Y) (a y : Section M X) :
    D.form a y = D.form (a.transport e) (y.transport e) := by
  cases e
  rfl

/-- Evaluating the path family at a chosen endpoint gives the original
identity type, at the actual interpreted endpoints. -/
theorem pathBinder_at (a y : Section M A) : M.reindexTy y.val (D.pathBinder a) = D.form a y := by
  unfold pathBinder
  refine (D.form_reindex y.val _ _).trans ((D.form_transport (Comprehension.sectionProjectionType y) _ _).trans ?_)
  rw [P.reindex_projection_section y a, P.reindex_generic_section y]

/-- The motive ranges over the context extended by both endpoint and path. -/
abbrev PathContext (a : Section M A) : M.Ctx := M.ext (M.ext Γ A) (D.pathBinder a)

/-- Substitute the endpoint and path together. The second component is
transported into the fiber above the supplied first component. -/
def pathTuple (a y : Section M A) (p : Section M (D.form a y)) : M.Subst Γ (D.PathContext a) :=
  (P.pair y.val (D.pathBinder a) (p.transport (D.pathBinder_at a y).symm)).val

theorem pathTuple_endpoint (a y : Section M A) (p : Section M (D.form a y)) :
    M.compSubst (M.proj (D.pathBinder a)) (D.pathTuple a y p) = y.val :=
  (P.pair y.val (D.pathBinder a) _).property

/-- The weakening and generic endpoint in the path binder commute with
pullback by the same comparison of types. -/
theorem pathBinder_reindex (σ : M.Subst Δ Γ) (a : Section M A) :
    M.reindexTy (P.square σ A).map (D.pathBinder a) = D.pathBinder (P.reindex σ a) := by
  unfold pathBinder
  refine (D.form_reindex _ _ _).trans
    ((D.form_transport (Comprehension.typeAlongSquare (P.square σ A).commutes A) _ _).trans ?_)
  rw [P.reindexAlongSquare (P.square σ A).commutes, P.generic_square]

/-- The comparison induced by the two chosen cartesian squares over the
substituted point and path. -/
def pathMap (σ : M.Subst Δ Γ) (a : Section M A) :
    M.Subst (D.PathContext (P.reindex σ a)) (D.PathContext a) :=
  changeSource (D.pathBinder_reindex σ a) (P.square (P.square σ A).map (D.pathBinder a)).map

private theorem reindex_transport {X Y : M.Ty Γ} (σ : M.Subst Δ Γ) (e : X = Y)
    (x : Section M X) :
    P.reindex σ (x.transport e) = (P.reindex σ x).transport (congrArg (M.reindexTy σ) e) := by
  cases e
  rfl

/-- Both components of a path tuple, including the chosen path, commute
with substitution. This uses no stability assumption on the eliminator. -/
theorem tuple_reindex (σ : M.Subst Δ Γ) (a y : Section M A) (p : Section M (D.form a y)) :
    M.compSubst (D.pathTuple a y p) σ = M.compSubst (D.pathMap σ a)
      (D.pathTuple (P.reindex σ a) (P.reindex σ y)
        ((P.reindex σ p).transport (D.form_reindex σ a y))) := by
  unfold pathTuple pathMap
  rw [P.pair_square (P.pair_reindex σ y).symm _ (D.pathBinder_reindex σ a),
    reindex_transport, Section.transport_trans, Section.transport_trans]

theorem reflexiveTuple_reindex (σ : M.Subst Δ Γ) (a : Section M A) :
    M.compSubst (D.pathTuple a a (D.refl a)) σ =
      M.compSubst (D.pathMap σ a) (D.pathTuple (P.reindex σ a) (P.reindex σ a) (D.refl (P.reindex σ a))) :=
  (D.tuple_reindex σ a a (D.refl a)).trans
    (congrArg (fun p => M.compSubst (D.pathMap σ a) (D.pathTuple (P.reindex σ a) (P.reindex σ a) p))
      (D.refl_reindex σ a))

end IdentityTypes

/-- A based eliminator supplies a chosen extension from the reflexive tuple,
with its restriction equation and stability under base change. -/
structure BasedElimination {P : Comprehension M} (D : IdentityTypes P) where
  extend : ∀ {Γ : M.Ctx} {A : M.Ty Γ} (a : Section M A) (B : M.Ty (D.PathContext a)),
    Section M (M.reindexTy (D.pathTuple a a (D.refl a)) B) → Section M B
  extend_refl : ∀ {Γ : M.Ctx} {A : M.Ty Γ} (a : Section M A) (B : M.Ty (D.PathContext a))
    (d : Section M (M.reindexTy (D.pathTuple a a (D.refl a)) B)),
    P.reindex (D.pathTuple a a (D.refl a)) (extend a B d) = d
  extension_reindex : ∀ {Γ Δ : M.Ctx} (σ : M.Subst Δ Γ) {A : M.Ty Γ} (a : Section M A)
    (B : M.Ty (D.PathContext a)) (d : Section M (M.reindexTy (D.pathTuple a a (D.refl a)) B)),
    P.reindex (D.pathMap σ a) (extend a B d) =
      extend (P.reindex σ a) (M.reindexTy (D.pathMap σ a) B)
        ((P.reindex σ d).transport (Comprehension.typeAlongSquare (D.reflexiveTuple_reindex σ a) B))

namespace BasedElimination

variable {P : Comprehension M} {D : IdentityTypes P} (J : BasedElimination D)
  {Γ Δ : M.Ctx} {A : M.Ty Γ}

/-- The based eliminator evaluates the extended method at the actual path tuple. -/
def apply (a : Section M A) (B : M.Ty (D.PathContext a))
    (d : Section M (M.reindexTy (D.pathTuple a a (D.refl a)) B))
    (y : Section M A) (p : Section M (D.form a y)) :
    Section M (M.reindexTy (D.pathTuple a y p) B) :=
  P.reindex (D.pathTuple a y p) (J.extend a B d)

theorem beta (a : Section M A) (B : M.Ty (D.PathContext a))
    (d : Section M (M.reindexTy (D.pathTuple a a (D.refl a)) B)) :
    J.apply a B d a (D.refl a) = d := J.extend_refl a B d

theorem apply_reindex (σ : M.Subst Δ Γ) (a : Section M A) (B : M.Ty (D.PathContext a))
    (d : Section M (M.reindexTy (D.pathTuple a a (D.refl a)) B))
    (y : Section M A) (p : Section M (D.form a y)) :
    (P.reindex σ (J.apply a B d y p)).transport
      (Comprehension.typeAlongSquare (D.tuple_reindex σ a y p) B) =
    J.apply (P.reindex σ a) (M.reindexTy (D.pathMap σ a) B)
      ((P.reindex σ d).transport (Comprehension.typeAlongSquare (D.reflexiveTuple_reindex σ a) B))
      (P.reindex σ y) ((P.reindex σ p).transport (D.form_reindex σ a y)) :=
  (P.reindexAlongSquare (D.tuple_reindex σ a y p) (J.extend a B d)).trans
    (congrArg (P.reindex (D.pathTuple (P.reindex σ a) (P.reindex σ y)
      ((P.reindex σ p).transport (D.form_reindex σ a y)))) (J.extension_reindex σ a B d))

end BasedElimination

end Semantics
