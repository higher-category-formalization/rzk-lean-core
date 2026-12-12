import RzkCore.PatternCompilation
import RzkCore.ConversionCertificate

/-!
# Replay of resolved ordinary pattern binders

A binder supplies one scrutinee proof, even when a projection is used
several times or the pattern discards every component. The body consists
of bound names, resolved ordinary inputs and explicit applications.
Each ordinary input contributes its own typing obligation in source order.
-/

namespace RzkCore.FullVerify

inductive BinderBody where
  | bound (name : String)
  | given (term ty : Expr)
  | app (fn arg : BinderBody)

structure BinderStep where
  subject : Expr
  ty : Expr
  pattern : Patterns.Pattern
  body : BinderBody

namespace BinderStep

variable (q : BinderStep) (L : UniverseLimits) (Γ : Context)

private structure Projection where
  term : Expr
  ty : Expr
  derive : Derivable L (.hasType Γ q.subject q.ty) → Derivable L (.hasType Γ term ty)

variable {q L Γ}

private def components (v : Projection q L Γ) (A B : Expr) (h : v.ty = .sigma A B) :
    Projection q L Γ × Projection q L Γ :=
  have pair : Derivable L (.hasType Γ q.subject q.ty) →
      Derivable L (.hasType Γ v.term (.sigma A B)) := h ▸ v.derive
  (⟨.fst v.term, A, fun d => .sigmaFst (pair d)⟩,
   ⟨.snd v.term, B.substTerm Γ.cubes (.single (.fst v.term)), fun d => .sigmaSnd (pair d)⟩)

private theorem separate (js ks : List Judgment)
    (ok : ConversionPlan.Premises L (js ++ ks)) :
    ConversionPlan.Premises L js ∧ ConversionPlan.Premises L ks := by
  induction js with
  | nil => exact ⟨trivial, ok⟩
  | cons _ _ ih =>
    obtain ⟨left, right⟩ := ih ok.2
    exact ⟨⟨ok.1, left⟩, right⟩

private structure BodyPlan (q : BinderStep) (L : UniverseLimits) (Γ : Context) where
  term : Expr
  ty : Expr
  premises : List Judgment
  derive : Derivable L (.hasType Γ q.subject q.ty) → ConversionPlan.Premises L premises →
    Derivable L (.hasType Γ term ty)

private def compile (locals : List (String × Projection q L Γ)) :
    BinderBody → Option (BodyPlan q L Γ)
  | .bound n => do
    let (_, v) ← locals.find? (fun b => b.1 == n)
    return ⟨v.term, v.ty, [], fun d _ => v.derive d⟩
  | .given t A => some ⟨t, A, [.hasType Γ t A], fun _ h => h.1⟩
  | .app fn arg => do
    let f ← compile locals fn
    let x ← compile locals arg
    match e : f.ty with
    | .pi A B =>
      if a : x.ty = A then
        return ⟨.app f.term x.term, B.substTerm Γ.cubes (.single x.term), f.premises ++ x.premises,
          fun d kids => by
            obtain ⟨hf, hx⟩ := separate f.premises x.premises kids
            exact .piApp (e ▸ f.derive d hf) (a ▸ x.derive d hx)⟩
      else none
    | _ => none

/-- The pattern determines the names and projections. No certificate
can choose a different term or dependent type for a bound name. -/
def plan (q : BinderStep) (L : UniverseLimits) (Γ : Context) : Option (ConversionPlan L) := do
  let root : Projection q L Γ := ⟨q.subject, q.ty, id⟩
  let locals ← (Patterns.destructWith Projection.ty components
    (fun _ n v => (n, v)) Prod.fst root [] q.pattern).toOption
  let b ← compile locals q.body
  return ⟨.hasType Γ b.term b.ty, .hasType Γ q.subject q.ty :: b.premises,
    fun kids => b.derive kids.1 kids.2⟩

end BinderStep
end RzkCore.FullVerify
