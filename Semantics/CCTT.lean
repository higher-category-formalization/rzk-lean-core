/-!
# Comprehension-Category Semantics with Shapes & Restrictions (Path 2 / CCTT)

Abstract semantic interface for Stratified Rzk Core following Path 2:
modeling Rzk's free-standing restrictions and coercive subtyping directly via
split comprehension categories with shapes (`CCTTsplit` + 3-layer fibration
tower `A ↠ Γ ↠ Φ ↪ I`).
-/

namespace Semantics

universe u v w

/--
Minimal split comprehension category core carrying proof-relevant type morphisms
(coercive subtyping `Γ ⊢ A ≤_c B`), inspired by Najmaei–van der Weide–Ahrens–North
(CCTT, POPL 2026).
-/
structure SplitComprehensionCat where
  Ctx : Type u
  Subst : Ctx → Ctx → Type v
  idSubst : ∀ Γ, Subst Γ Γ
  compSubst : ∀ {Γ Δ Θ}, Subst Δ Θ → Subst Γ Δ → Subst Γ Θ
  comp_id : ∀ {Γ Δ} (σ : Subst Γ Δ), compSubst (idSubst Δ) σ = σ
  id_comp : ∀ {Γ Δ} (σ : Subst Γ Δ), compSubst σ (idSubst Γ) = σ
  comp_assoc : ∀ {Γ Δ Θ Ω} (τ : Subst Θ Ω) (σ : Subst Δ Θ) (ρ : Subst Γ Δ),
    compSubst τ (compSubst σ ρ) = compSubst (compSubst τ σ) ρ
  Ty : Ctx → Type w
  /-- Proof-relevant type morphisms (coercions) over a fixed context `Γ`. -/
  TyHom : ∀ {Γ}, Ty Γ → Ty Γ → Type v
  idTyHom : ∀ {Γ} (A : Ty Γ), TyHom A A
  compTyHom : ∀ {Γ} {A B C : Ty Γ}, TyHom B C → TyHom A B → TyHom A C
  /-- Strict reindexing of types along context substitutions. -/
  reindexTy : ∀ {Γ Δ}, Subst Γ Δ → Ty Δ → Ty Γ
  reindexTy_id : ∀ {Γ} (A : Ty Γ), reindexTy (idSubst Γ) A = A
  reindexTy_comp : ∀ {Γ Δ Θ} (τ : Subst Δ Θ) (σ : Subst Γ Δ) (A : Ty Θ),
    reindexTy (compSubst τ σ) A = reindexTy σ (reindexTy τ A)
  /-- Context extension `Γ.A` and projection `p : Γ.A → Γ`. -/
  ext : ∀ (Γ : Ctx), Ty Γ → Ctx
  proj : ∀ {Γ} (A : Ty Γ), Subst (ext Γ A) Γ

/--
Shape and restriction layer attached to a `SplitComprehensionCat`.
Captures the 3-layer tower `A ↠ Γ ↠ Φ ↪ I` together with restriction types
`A [φ ↦ a]` and their forgetful coercion `A [φ ↦ a] → A`.
-/
structure CCTTWithShapes extends SplitComprehensionCat.{u, v, w} where
  Shape : Ctx → Type v
  /-- Restriction type formation given a shape `φ` over `Γ` and boundary section data. -/
  Restrict : ∀ {Γ}, Ty Γ → Shape Γ → Ty Γ
  /-- Canonical forgetful coercion `A [φ ↦ a] ≤ A`. -/
  restrictForget : ∀ {Γ} (A : Ty Γ) (φ : Shape Γ), TyHom (Restrict A φ) A
  /-- Strict stability of restriction under substitution (target property). -/
  reindexShape : ∀ {Γ Δ}, Subst Γ Δ → Shape Δ → Shape Γ
  reindexRestrict : ∀ {Γ Δ} (σ : Subst Γ Δ) (A : Ty Δ) (φ : Shape Δ),
    reindexTy σ (Restrict A φ) = Restrict (reindexTy σ A) (reindexShape σ φ)

/-- A realization of a face as a monomorphism into the ambient context. -/
structure CCTTWithShapes.FaceContext (M : CCTTWithShapes.{u, v, w})
    {Γ : M.Ctx} (_φ : M.Shape Γ) where
  domain : M.Ctx
  inclusion : M.Subst domain Γ
  cancel : ∀ {Δ} {f g : M.Subst Δ domain},
    M.compSubst inclusion f = M.compSubst inclusion g → f = g

/--
Finite-height internal universe hierarchy `U_0 : U_1 : ... : U_{N-1}` inside a
`CCTTWithShapes` model (following SynthLean/HoTTLean's finite-stack strategy
for concrete proof-relevant models in Lean).
-/
structure UniverseStack (M : CCTTWithShapes.{u, v, w}) (height : Nat) where
  univCode : ∀ {Γ : M.Ctx}, Fin height → M.Ty Γ
  /-- Cumulativity coercion `U_i ≤ U_{i+1}`. -/
  liftCode : ∀ {Γ : M.Ctx} {i j : Fin height}, i.val ≤ j.val →
    M.TyHom (univCode (Γ := Γ) i) (univCode (Γ := Γ) j)

end Semantics
