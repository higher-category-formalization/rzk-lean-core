import RzkCore.RestrictedReplay

/-!
# Directed comparison through ordinary products

A certificate dictates how to transform a term at the source type
into one at the target type. Function arguments travel in reverse.
The old result family is instantiated at the transformed argument.
For a pair, the new second component is checked at the family applied
to the transformed first component.
For shape functions the target guard must imply the source guard
under the fresh variable. These are explicit core terms.
-/

namespace RzkCore.FullVerify

inductive Adapt where
  | same
  | cast (level : Level)
  | forget (level : Level)
  | restrict (b r : Faces) (ty : Expr) (level : Level)
      (covers : TopeCert) (cells : List (List FaceCell))
  | pi (dom cod : Level) (argument result : Adapt)
  | shape (cod : Level) (entails : TopeCert) (body : Adapt)
  | sigma (dom cod : Level) (first second : Adapt)

namespace Adapt

structure Plan (L : UniverseLimits) (Γ : Context) (v S T : Expr) where
  term : Expr
  premises : List Judgment
  derive : Derivable L (.hasType Γ v S) → ConversionPlan.Premises L premises →
    Derivable L (.hasType Γ term T)

private theorem shift {L Γ v S A l} (hv : Derivable L (.hasType Γ v S))
    (ha : Derivable L (.isType Γ A l)) (scope : A.checkScope Γ.cubes Γ.types.length) :
    Derivable L (.hasType (Γ.withTerm A) (v.renameTerm Nat.succ) (S.renameTerm Nat.succ)) := by
  have rename (e : Expr) : e.renameTerm Nat.succ =
      e.substTerm Γ.cubes (fun i => .var (i + 1)) := by
    rw [← Expr.substTerm_id (e.renameTerm Nat.succ) Γ.cubes, Expr.substTerm_renameTerm]
  rw [rename, rename]
  exact hv.weakenTerm ha scope

/-- Applying the weakened function to the newest cube variable
recovers the original family, even in the presence of older cubes. -/
private theorem fresh {L Γ v J φ ψ B}
    (hv : Derivable L (.hasType Γ v (.shapePi J φ B)))
    (sorted : (Γ.withCubeGuard J ψ).topes.all (Tope.checkScope (J :: Γ.cubes)))
    (guard : TopeEntails (J :: Γ.cubes) (Γ.withCubeGuard J ψ).topes φ) :
    Derivable L (.hasType (Γ.withCubeGuard J ψ) (v.atCubeVar J Γ.cubes) B) := by
  let Δ := Γ.withCubeGuard J ψ
  let σ := CubeSubst.weaken J Γ.cubes
  let map : ShapeContextMap Δ Γ :=
    ⟨σ, rfl, sorted, fun _ m => .assume (.tail _ (List.mem_map_of_mem m))⟩
  have f : Derivable L (.hasType Δ (v.substCube σ)
      (.shapePi J (φ.subst (σ.lift J)) (B.substCube (σ.lift J)))) := hv.reindexCube map
  have x : CubeTyping (J :: Γ.cubes) (.var 0) J := .var rfl
  have cancel : (CubeSubst.single x).comp (σ.lift J) = CubeSubst.id (J :: Γ.cubes) := by
    exact CubeSubst.fresh_lift_weaken J Γ.cubes
  have active : TopeEntails (J :: Γ.cubes) Δ.topes
      ((φ.subst (σ.lift J)).subst (CubeSubst.single x)) := by
    rwa [← Tope.subst_comp, cancel, Tope.subst_id]
  have app := Derivable.shapeApp x f active
  erw [← Expr.substCube_comp, cancel, Expr.substCube_id] at app
  exact app

def compile (L : UniverseLimits) (Γ : Context) (v S T : Expr) :
    Adapt → Option (Plan L Γ v S T)
  | .same =>
    if e : S = T then some ⟨v, [], fun hv _ => e ▸ hv⟩ else none
  | .cast l => some ⟨v.cast S T, [.typeEq Γ S T l], fun hv p => hv.cast p.1⟩
  | .forget l =>
    match e : S with
    | .restrict A φ a =>
      if h : A = T then
        some ⟨v.cast S T, [.isType Γ T l, .hasType (Γ.withFace φ) a T],
          fun hv p => by
            subst S T
            exact .restrictForgetApply p.1 p.2.1 hv⟩
      else none
    | _ => none
  | .restrict b r A l cov cells => do
    if e : S = b.restriction A ∧ T = r.restriction A then
      let checked ← Alignment.check L Γ A l b r cells
      if h : verifyTopeCert Γ.cubes (r.cover :: Γ.topes) cov b.cover then
        return ⟨v.cast S A, checked.premises, fun hv p => by
          obtain ⟨rfl, rfl⟩ := e
          have c := checked.derive p
          exact c.source.weakenSection c.target hv (verifyTopeCert_sound h) c.grid⟩
      else none
    else none
  | .pi l k arg result => do
    match s : S, t : T with
    | .pi A B, .pi C D =>
      if scope : C.checkScope Γ.cubes Γ.types.length then
        let Δ := Γ.withTerm C
        let x ← compile L Δ (.var 0) (C.renameTerm Nat.succ) (A.renameTerm Nat.succ) arg
        let body := Expr.app (v.renameTerm Nat.succ) x.term
        let family := B.substTerm Γ.cubes (TermSubst.replaceNewest x.term)
        let y ← compile L Δ body family D result
        return ⟨.lam C y.term, .isType Γ C l :: .isType Δ D k :: (x.premises ++ y.premises),
          fun hv p => by
            obtain ⟨px, py⟩ := ConversionPlan.Premises.separate x.premises y.premises p.2.2
            have var : Derivable L (.hasType Δ (.var 0) (C.renameTerm Nat.succ)) :=
              .var (.extendContext hv.checkedContext p.1 scope) (i := 0) (A := C) rfl
            have f := shift (S := .pi A B) (s ▸ hv) p.1 scope
            have app := Derivable.piApp f (x.derive var px)
            have ty : Derivable L (.hasType Δ body family) := by
              have e : (fun i => TermSubst.single x.term (TermRenaming.lift Nat.succ i)) =
                  TermSubst.replaceNewest x.term := by
                funext i
                cases i <;> rfl
              rw [Expr.substTerm_renameTerm, e] at app
              exact app
            subst T
            exact .piLam p.1 p.2.1 (y.derive ty py)⟩
      else none
    | _, _ => none
  | .shape l cert body => do
    match s : S, t : T with
    | .shapePi J φ A, .shapePi K ψ B =>
      if same : J = K then
        let Δ := Γ.withCubeGuard J ψ
        if scope : Δ.topes.all (Tope.checkScope Δ.cubes) then
          if entailed : verifyTopeCert Δ.cubes Δ.topes cert φ then
            let d ← compile L Δ (v.atCubeVar J Γ.cubes) A B body
            return ⟨.shapeLam J ψ d.term, .isType Δ B l :: d.premises, fun hv p => by
              subst S T K
              exact .shapeLam hv.checkedContext p.1
                (d.derive (fresh hv scope (verifyTopeCert_sound entailed)) p.2)⟩
          else none
        else none
      else none
    | _, _ => none
  | .sigma l k first second => do
    match s : S, t : T with
    | .sigma A B, .sigma C D =>
      let x ← compile L Γ (.fst v) A C first
      let y ← compile L Γ (.snd v) (B.substTerm Γ.cubes (.single (.fst v)))
        (D.substTerm Γ.cubes (.single x.term)) second
      return ⟨.pair x.term y.term,
        .isType Γ C l :: .isType (Γ.withTerm C) D k :: (x.premises ++ y.premises),
        fun hv p => by
          obtain ⟨px, py⟩ := ConversionPlan.Premises.separate x.premises y.premises p.2.2
          subst S T
          exact .sigmaPair p.1 p.2.1 (x.derive (.sigmaFst hv) px) (y.derive (.sigmaSnd hv) py)⟩
    | _, _ => none

def plan (q : Adapt) (L : UniverseLimits) (Γ : Context) (v S T : Expr) :
    Option (ConversionPlan L) := do
  let a ← compile L Γ v S T q
  return ⟨.hasType Γ a.term T, .hasType Γ v S :: a.premises, fun p => a.derive p.1 p.2⟩

end Adapt
end RzkCore.FullVerify
