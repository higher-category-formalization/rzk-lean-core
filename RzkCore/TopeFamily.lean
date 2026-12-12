import RzkCore.FullVerify

/-!
# Bounded tope families at a resolved cube

Rzk fbd8b267 and 575d5954, TypeCheck/Judgements.hs (checking a lambda
at a family kind, shape binders and App) and TypeCheck/Unify.hs
(TypeFunT with UniverseTopeT codomain). A family on a restricted
domain denotes the intersection with that domain. Its bound can be
widened covariantly using the source bound alone.

Here the bound and the concrete body are scoped topes under one cube
binder. We always retain the intersection, including when redundant.
The comparison uses a fixed cube sort. Family variables, inference,
and the source checker's warning for changed bodies are separate.
-/

namespace RzkCore.FullVerify.TopeFamily

structure Family where
  cube : Cube
  bound : Tope
  body : Tope

namespace Family

variable {Ξ Δ : CubeCtx} {f : Family} {ψ χ : Tope} {c : TopeCert}

def effective (f : Family) := Tope.conj f.bound f.body

/-- Reading the family through a wider parameter preserves its original
intersection, even if the new parameter has no bound beyond TOP. -/
def widen (f : Family) (ψ : Tope) : Family := ⟨f.cube, ψ, f.effective⟩

/-- S-TopeFam compares bounds in the singleton context [bound].
The body and any local assumptions cannot justify this comparison. -/
def check (Ξ : CubeCtx) (f : Family) (ψ : Tope) (c : TopeCert) : Bool :=
  f.body.checkScope (f.cube :: Ξ) &&
    verifyTopeCert (f.cube :: Ξ) [f.bound] c ψ

structure Valid (Ξ : CubeCtx) (f : Family) (ψ : Tope) : Prop where
  bound : f.bound.checkScope (f.cube :: Ξ)
  body : f.body.checkScope (f.cube :: Ξ)
  target : ψ.checkScope (f.cube :: Ξ)
  inclusion : TopeEntails (f.cube :: Ξ) [f.bound] ψ

theorem check_sound (ok : f.check Ξ ψ c) : f.Valid Ξ ψ := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨body, cert⟩ := ok
  obtain ⟨source, target⟩ := verifyTopeCert_sorted cert
  exact ⟨source _ (.head _), body, target, verifyTopeCert_sound cert⟩

theorem Valid.scoped (ok : f.Valid Ξ ψ) :
    (f.widen ψ).effective.checkScope (f.cube :: Ξ) := by
  simp [effective, widen, Tope.checkScope, ok.bound, ok.body, ok.target]

/-- Widening twice justifies the direct bound comparison. -/
theorem Valid.trans (first : f.Valid Ξ ψ) (second : (f.widen ψ).Valid Ξ χ) :
    f.Valid Ξ χ := by
  refine ⟨first.bound, first.body, second.target, second.inclusion.refine ?_⟩
  intro φ mem
  obtain rfl := List.mem_singleton.mp mem
  exact first.inclusion

/-- Reindex the outer coordinates while keeping the family binder fresh. -/
def subst (σ : CubeSubst Δ Ξ) (f : Family) : Family :=
  ⟨f.cube, f.bound.subst (σ.lift f.cube), f.body.subst (σ.lift f.cube)⟩

theorem check_subst (σ : CubeSubst Δ Ξ) (ok : f.check Ξ ψ c) :
    (f.subst σ).check Δ (ψ.subst (σ.lift f.cube)) (c.subst (σ.lift f.cube)) := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨body, cert⟩ := ok
  simp only [check, Bool.and_eq_true]
  exact ⟨Tope.checkScope_subst (σ.lift f.cube) body,
    verifyTopeCert_subst (σ.lift f.cube) cert⟩

/-- The same guard can be used before and after widening. This also
holds after any sorted point substitution and under any local faces. -/
theorem Valid.guard_iff (ok : f.Valid Ξ ψ) (σ : CubeSubst Δ (f.cube :: Ξ)) (Φ : TopeCtx) :
    TopeEntails Δ Φ ((f.widen ψ).effective.subst σ) ↔
      TopeEntails Δ Φ (f.effective.subst σ) := by
  constructor
  · exact fun h => .conjElimR h
  · intro h
    refine .conjIntro ((ok.inclusion.subst σ).refine ?_) h
    intro φ mem
    change φ ∈ [f.bound.subst σ] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .conjElimL h

end Family

/-- Consume a member of the shape cut out by the widened family.
The function proof is local and closed with respect to declarations. -/
structure Application where
  ctx : Context
  family : Family
  target : Tope
  inclusion : TopeCert
  fn : Expr
  fiber : Expr
  proof : Proof
  arg : CubeTerm
  evidence : TopeCert
  result : Expr

namespace Application

variable {L : UniverseLimits} {a : Application}

def guard (a : Application) := (a.family.widen a.target).effective

def functionType (a : Application) := Expr.shapePi a.family.cube a.guard a.fiber

def verify (L : UniverseLimits) (a : Application) : Bool :=
  a.family.check a.ctx.cubes a.target a.inclusion &&
  (checker L).verify (.hasType a.ctx a.fn a.functionType) a.proof &&
  if h : checkCubeTyping a.ctx.cubes a.arg a.family.cube then
    let σ := CubeSubst.single (checkCubeTyping_sound h)
    verifyTopeCert a.ctx.cubes a.ctx.topes a.evidence (a.guard.subst σ) &&
      decide (a.result = a.fiber.substCube σ)
  else false

structure Valid (L : UniverseLimits) (a : Application) : Prop where
  family : a.family.Valid a.ctx.cubes a.target
  fn : Derivable L (.hasType a.ctx a.fn a.functionType)
  sorted : CubeTyping a.ctx.cubes a.arg a.family.cube
  enabled : TopeEntails a.ctx.cubes a.ctx.topes (a.guard.subst (CubeSubst.single sorted))
  fiber : a.result = a.fiber.substCube (CubeSubst.single sorted)

theorem verify_sound (ok : verify L a) : Valid L a := by
  simp only [verify, Bool.and_eq_true] at ok
  obtain ⟨⟨bound, fn⟩, point⟩ := ok
  split at point
  · rename_i sorted
    simp only [Bool.and_eq_true] at point
    obtain ⟨evidence, result⟩ := point
    exact ⟨Family.check_sound bound, (checker L).sound fn, checkCubeTyping_sound sorted,
      verifyTopeCert_sound evidence, of_decide_eq_true result⟩
  · contradiction

theorem Valid.typed (ok : Valid L a) :
    Derivable L (.hasType a.ctx (.shapeApp a.fn a.arg) a.result) := by
  rw [ok.fiber]
  exact .shapeApp ok.sorted ok.fn ok.enabled

theorem Valid.retained (ok : Valid L a) :
    TopeEntails a.ctx.cubes a.ctx.topes
      (a.family.bound.subst (CubeSubst.single ok.sorted)) :=
  .conjElimL ((ok.family.guard_iff _ _).mp ok.enabled)

end Application
end RzkCore.FullVerify.TopeFamily
