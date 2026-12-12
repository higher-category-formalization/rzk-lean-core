import RzkCore.ShapeTyping

/-!
# Guard admission at an ordinary source site

For each original guard in a consistent ambient context the exporter
supplies a closed cube substitution making both the guard and all ambient
topes true. These substitutions may differ between arms. As in Rzk's
checkTopeAgainstContext, a proof of ambient contradiction exempts the
whole site. This check is separate from reindexing a derived judgment.
-/

namespace RzkCore.FullVerify

structure GuardWitness where
  images : List CubeTerm
  facts : List TopeCert

inductive Admission where
  | impossible (empty : TopeCert)
  | points (witnesses : List GuardWitness)

namespace Admission

def Valid (Γ : Context) (faces : List Tope) : Prop :=
  TopeEntails Γ.cubes Γ.topes .bot ∨
    ∀ φ ∈ faces, ∃ σ : CubeSubst [] Γ.cubes, ∀ ψ ∈ φ :: Γ.topes, TopeEntails [] [] (ψ.subst σ)

private def substitution : (Ξ : CubeCtx) → List CubeTerm → Option (CubeSubst [] Ξ)
  | [], [] => some (.empty [])
  | I :: tail, t :: rest => do
    if h : checkCubeTyping [] t I then
      let σ ← substitution tail rest
      return .cons (checkCubeTyping_sound h) σ
    else none
  | _, _ => none

private def validate {Ξ : CubeCtx} (σ : CubeSubst [] Ξ) :
    (Φ : TopeCtx) → List TopeCert →
    Option (PLift (∀ ψ ∈ Φ, TopeEntails [] [] (ψ.subst σ)))
  | [], [] => some ⟨by simp⟩
  | φ :: tail, c :: rest => do
    if h : verifyTopeCert [] [] c (φ.subst σ) then
      let facts ← validate σ tail rest
      return ⟨fun ψ m => (List.mem_cons.mp m).elim
        (fun e => e.symm ▸ verifyTopeCert_sound h) (facts.down ψ)⟩
    else none
  | _, _ => none

private def checkEach (Γ : Context) : (faces : List Tope) → List GuardWitness →
    Option (PLift (∀ φ ∈ faces, ∃ σ : CubeSubst [] Γ.cubes,
      ∀ ψ ∈ φ :: Γ.topes, TopeEntails [] [] (ψ.subst σ)))
  | [], [] => some ⟨by simp⟩
  | φ :: tail, w :: rest => do
    let σ ← substitution Γ.cubes w.images
    let facts ← validate σ (φ :: Γ.topes) w.facts
    let others ← checkEach Γ tail rest
    return ⟨by
      intro ψ m
      rcases List.mem_cons.mp m with rfl | t
      · exact ⟨σ, facts.down⟩
      · exact others.down ψ t⟩
  | _, _ => none

def check (Γ : Context) (faces : List Tope) :
    Admission → Option (PLift (Valid Γ faces))
  | .impossible c =>
    if h : verifyTopeCert Γ.cubes Γ.topes c .bot then
      some ⟨.inl (verifyTopeCert_sound h)⟩
    else none
  | .points ws => do
    let live ← checkEach Γ faces ws
    return ⟨.inr live.down⟩

end Admission
end RzkCore.FullVerify
