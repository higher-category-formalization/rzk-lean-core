import Semantics.Restriction
import RzkCore.Restriction

/-!
# Coherence of explicit restriction forgetting

An explicit path over a fixed base uses identities, forgetting maps of
specified boundaries, and composition. Its chain records the boundary at each
step. Reindexing retains the actual pullback coordinates of each display.
-/

namespace Semantics.RestrictionModel

open ShapeContexts

universe u

variable {Γ X : BisimplicialSet.{u}} {A B C D : Display Γ} {S : Subobject Γ}

/-- A type morphism over a fixed context. -/
structure DisplayHom {Γ : BisimplicialSet.{u}} (A B : Display Γ) where
  hom : BisimplicialHom A.total B.total
  over : B.proj.comp hom = A.proj

namespace DisplayHom

theorem ext {f g : DisplayHom A B} (h : ∀ p q x, f.hom.app p q x = g.hom.app p q x) :
    f = g := by
  have e := BisimplicialHom.ext h
  cases f
  cases g
  cases e
  rfl

def id (A : Display Γ) : DisplayHom A A where
  hom := BisimplicialHom.id A.total
  over := by
    apply BisimplicialHom.ext
    intros
    rfl

def comp (g : DisplayHom B C) (f : DisplayHom A B) : DisplayHom A C where
  hom := g.hom.comp f.hom
  over := (show C.proj.comp (g.hom.comp f.hom) = (C.proj.comp g.hom).comp f.hom from rfl)
    |>.trans ((congrArg (fun h => h.comp f.hom) g.over).trans f.over)

@[simp] theorem id_comp (f : DisplayHom A B) : (id B).comp f = f := by
  apply ext
  intros
  rfl

@[simp] theorem comp_id (f : DisplayHom A B) : f.comp (id A) = f := by
  apply ext
  intros
  rfl

theorem comp_assoc (h : DisplayHom C D) (g : DisplayHom B C) (f : DisplayHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  apply ext
  intros
  rfl

def forget (a : DisplaySection A S.inclusion) : DisplayHom (restrict a) A where
  hom := RestrictionModel.forget a
  over := rfl

/-- Base change keeps the new base coordinate and applies the map to the fiber coordinate. -/
def pullback (f : DisplayHom A B) (σ : BisimplicialHom X Γ) (laws : X.IsDiagram) :
    DisplayHom (A.pullback σ laws) (B.pullback σ laws) where
  hom.app p q x := ⟨(x.1.1, f.hom.app p q x.1.2),
    (congrArg (fun h => h.app p q x.1.2) f.over).trans x.2⟩
  hom.naturality h k x := Subtype.ext (Prod.ext rfl (f.hom.naturality h k x.1.2))
  over := by
    apply BisimplicialHom.ext
    intros
    rfl

@[simp] theorem pullback_id (σ : BisimplicialHom X Γ) (laws : X.IsDiagram) :
    (id A).pullback σ laws = id (A.pullback σ laws) := by
  apply ext
  intros
  rfl

theorem pullback_comp (g : DisplayHom B C) (f : DisplayHom A B)
    (σ : BisimplicialHom X Γ) (laws : X.IsDiagram) :
    (g.comp f).pullback σ laws = (g.pullback σ laws).comp (f.pullback σ laws) := by
  apply ext
  intros
  rfl

/-- Comparison at a boundary, followed by forgetting the reindexed boundary. -/
def reindexedForget (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) : DisplayHom ((restrict a).pullback σ laws) (A.pullback σ laws) :=
  (forget (a.pullback σ laws)).comp
    ⟨restrictPullbackTo a σ laws, restrictPullback_over a σ laws⟩

theorem pullback_forget (a : DisplaySection A S.inclusion) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) : (forget a).pullback σ laws = reindexedForget a σ laws := by
  apply ext
  intro p q x
  exact congrArg (fun h => h.app p q x) (forget_pullback a σ laws).symm

end DisplayHom

/-- The allowed explicit witnesses of restriction forgetting. Each
primitive witness names the actual boundary that it forgets. -/
inductive ForgettingPath {Γ : BisimplicialSet.{u}} : Display Γ → Display Γ → Type (u + 1) where
  | id (A : Display Γ) : ForgettingPath A A
  | forget {A : Display Γ} {S : Subobject Γ} (a : DisplaySection A S.inclusion) :
      ForgettingPath (restrict a) A
  | comp {A B C : Display Γ} :
      ForgettingPath B C → ForgettingPath A B → ForgettingPath A C

/-- An ordered chain of boundary removals with typed intermediate displays. -/
inductive ForgettingChain {Γ : BisimplicialSet.{u}} : Display Γ → Display Γ → Type (u + 1) where
  | nil (A : Display Γ) : ForgettingChain A A
  | cons {A B : Display Γ} {S : Subobject Γ} (a : DisplaySection A S.inclusion) :
      ForgettingChain A B → ForgettingChain (restrict a) B

namespace ForgettingChain

def append : {A B C : Display Γ} → ForgettingChain A B → ForgettingChain B C → ForgettingChain A C
  | _, _, _, .nil _, g => g
  | _, _, _, .cons a rest, g => .cons a (rest.append g)

@[simp] theorem append_nil (f : ForgettingChain A B) : f.append (.nil B) = f := by
  induction f with
  | nil => rfl
  | cons a rest ih =>
    change cons a (rest.append (.nil _)) = cons a rest
    rw [ih]

theorem append_assoc (f : ForgettingChain A B) (g : ForgettingChain B C)
    (h : ForgettingChain C D) : (f.append g).append h = f.append (g.append h) := by
  induction f with
  | nil => rfl
  | cons a rest ih =>
    change cons a ((rest.append g).append h) = cons a (rest.append (g.append h))
    rw [ih]

def denote : {A B : Display Γ} → ForgettingChain A B → DisplayHom A B
  | _, _, .nil A => .id A
  | _, _, .cons a rest => rest.denote.comp (.forget a)

theorem denote_append (f : ForgettingChain A B) (g : ForgettingChain B C) :
    (f.append g).denote = g.denote.comp f.denote := by
  induction f with
  | nil => exact (DisplayHom.comp_id _).symm
  | cons a rest ih =>
    change (rest.append g).denote.comp (.forget a) = g.denote.comp (rest.denote.comp (.forget a))
    rw [ih, DisplayHom.comp_assoc]

/-- Interpret the chain using freshly reindexed boundaries and the comparison at every step. -/
def denoteReindexed (σ : BisimplicialHom X Γ) (laws : X.IsDiagram) :
    {A B : Display Γ} → ForgettingChain A B → DisplayHom (A.pullback σ laws) (B.pullback σ laws)
  | _, _, .nil A => .id (A.pullback σ laws)
  | _, _, .cons a rest => (denoteReindexed σ laws rest).comp (.reindexedForget a σ laws)

theorem denote_pullback (σ : BisimplicialHom X Γ) (laws : X.IsDiagram) (f : ForgettingChain A B) :
    f.denote.pullback σ laws = f.denoteReindexed σ laws := by
  induction f with
  | nil => exact DisplayHom.pullback_id σ laws
  | cons a rest ih =>
    change (rest.denote.comp (.forget a)).pullback σ laws =
      (rest.denoteReindexed σ laws).comp (.reindexedForget a σ laws)
    rw [DisplayHom.pullback_comp, ih, DisplayHom.pullback_forget]

end ForgettingChain

namespace ForgettingPath

def denote : {A B : Display Γ} → ForgettingPath A B → DisplayHom A B
  | _, _, .id A => .id A
  | _, _, .forget a => .forget a
  | _, _, .comp g f => g.denote.comp f.denote

/-- Remove identities and record the primitive boundaries in application order. -/
def chain : {A B : Display Γ} → ForgettingPath A B → ForgettingChain A B
  | _, _, .id A => .nil A
  | _, _, .forget a => .cons a (.nil _)
  | _, _, .comp g f => f.chain.append g.chain

theorem denote_eq_chain (f : ForgettingPath A B) : f.denote = f.chain.denote := by
  induction f with
  | id => rfl
  | forget a => exact (DisplayHom.id_comp (.forget a)).symm
  | comp g f hg hf =>
    change g.denote.comp f.denote = (f.chain.append g.chain).denote
    rw [hg, hf, ForgettingChain.denote_append]

/-- Inserting identities or changing the parentheses of a fixed chain
leaves the type morphism unchanged. -/
theorem coherent {f g : ForgettingPath A B} (same : f.chain = g.chain) : f.denote = g.denote :=
  f.denote_eq_chain.trans (same ▸ g.denote_eq_chain.symm)

theorem denote_pullback (f : ForgettingPath A B) (σ : BisimplicialHom X Γ)
    (laws : X.IsDiagram) : f.denote.pullback σ laws = f.chain.denoteReindexed σ laws := by
  rw [f.denote_eq_chain, ForgettingChain.denote_pullback]

end ForgettingPath

open RzkCore

/-- A realization of a typed explicit witness in the concrete display model.
The displays and sections are supplied interpretations of the well-typed
source types and boundaries. The primitive cases realize `Derivable.subRefl`
and `Derivable.restrictForget` at their typed endpoints. Composition is
explicit in this fragment. -/
inductive RealizedForgetting (limits : UniverseLimits) (ctx : Context) {Γ : BisimplicialSet.{u}} :
    Expr → Display Γ → Expr → Display Γ → Type (u + 1) where
  | id {ty : Expr} (A : Display Γ) {l : Level} (formed : Derivable limits (.isType ctx ty l)) :
      RealizedForgetting limits ctx ty A ty A
  | forget {ty boundary : Expr} {φ : Tope} {l : Level} {A : Display Γ} {S : Subobject Γ}
      (formed : Derivable limits (.isType ctx (.restrict ty φ boundary) l))
      (value : DisplaySection A S.inclusion) :
      RealizedForgetting limits ctx (.restrict ty φ boundary) (restrict value) ty A
  | comp {ty mid out : Expr} {A B C : Display Γ} :
      RealizedForgetting limits ctx mid B out C → RealizedForgetting limits ctx ty A mid B →
      RealizedForgetting limits ctx ty A out C

/-- Each realized primitive gives its specified map. Composition follows
the common intermediate display. -/
def RealizedForgetting.path {limits : UniverseLimits} {ctx : Context} :
    {ty : Expr} → {A : Display Γ} → {out : Expr} → {B : Display Γ} →
    RealizedForgetting limits ctx ty A out B → ForgettingPath A B
  | _, _, _, _, .id A _ => .id A
  | _, _, _, _, .forget _ value => .forget value
  | _, _, _, _, .comp g f => .comp g.path f.path

end Semantics.RestrictionModel
