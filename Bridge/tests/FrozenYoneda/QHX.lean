import QHV
/-! First projection on an actual internal path of a dependent sum. This
is the J-elimination step in sHoTT first-path-Σ / covariant-uniqueness,
not a conversion of internal paths into definitional equality. -/
open RzkCore.C1 RzkCore.C1.Judgment
namespace QHX
variable {k n d c : Nat} {Γ : Block k n} {A : TypeAt k n d} {B : TypeAt k (n+1) c}
abbrev keep (k n : Nat) : RawMap k n k (n+2) := (QHV.wk k (n+1)).comp (QHV.wk k n)
theorem forget (q e : Term k n) : (pathInsertion q e).comp (keep k n) = Substitution.identity (root k n) := by
  apply Environment.root_ext
  · funext i; rfl
  · intro i
    rw [Substitution.variables_comp]
    change (Tm.var (i.castSucc.castSucc) : Term k (n+2)).subst (pathInsertion q e) = .var i
    exact pathInsertion_variables_earlier q e i
abbrev bindS (A : TypeAt k n d) (B : TypeAt k (n+1) c) := Binder.mk A B
abbrev first (A : TypeAt k n d) (B : TypeAt k (n+1) c) (p : Term k n) : Term k n :=
  .fst (bindS A B) p
def motive (A : TypeAt k n d) (B : TypeAt k (n+1) c) (p : Term k n) : TypeAt k (n+2) d :=
  .identity (A.subst (keep k n)) ((first A B p).subst (keep k n))
    (.fst ((bindS A B).subst (keep k n)) (.var (Fin.last n).castSucc))
theorem insert (A : TypeAt k n d) (B : TypeAt k (n+1) c) (p q e : Term k n) :
    instantiateMotive (motive A B p) q e = .identity A (first A B p) (first A B q) := by
  rw [← Ty.subst_pathInsertion]
  change Ty.identity ((A.subst (keep k n)).subst (pathInsertion q e))
    (((first A B p).subst (keep k n)).subst (pathInsertion q e))
    (.fst (((bindS A B).subst (keep k n)).subst (pathInsertion q e)) ((pathInsertion q e).variables (Fin.last n).castSucc)) = _
  rw [← Ty.subst_comp, ← Tm.subst_comp, ← Binder.subst_comp, forget, Ty.subst_id, Tm.subst_id, Binder.subst_id, pathInsertion_variables_endpoint]
theorem motiveForm {p : Term k n} (hv : Valid Γ) (hp : HasType Γ p (.sigma (.mk A B))) :
    Form ((Γ.snoc (.sigma (.mk A B))).snoc (pathBinder (.sigma (.mk A B)) p)) (motive A B p) := by
  let W := Ty.sigma (.mk A B)
  let P := pathBinder W p
  have y := (hv.snoc hp.formation).variable (Fin.last n)
  rw (config := {transparency := .default}) [Block.lookup_last] at y
  have yy := y.weakenTerm P
  have left := (hp.projectFirst.weakenTerm W).weakenTerm P
  rw (config := {transparency := .default}) [← Ty.subst_comp] at yy
  rw (config := {transparency := .default}) [← Ty.subst_comp,← Tm.subst_comp] at left
  exact .identity left.formation left yy.projectFirst
def fstPath (A : TypeAt k n d) (B : TypeAt k (n+1) c) (p q e : Term k n) : Term k n :=
  .j (.sigma (.mk A B)) p (motive A B p) (.refl A (first A B p)) q e
theorem checked {p q e : Term k n} (hv : Valid Γ) (hp : HasType Γ p (.sigma (.mk A B)))
    (hq : HasType Γ q (.sigma (.mk A B))) (he : HasType Γ e (.identity (.sigma (.mk A B)) p q)) :
    HasType Γ (fstPath A B p q e) (.identity A (first A B p) (first A B q)) := by
  have reflBranch := hp.projectFirst.identityReflexivity
  have branch : HasType Γ (.refl A (first A B p))
      (instantiateMotive (motive A B p) p (.refl (.sigma (.mk A B)) p)) := by rw [insert]; exact reflBranch
  have result := HasType.eliminateIdentity hv hp (motiveForm hv hp) branch hq he
  rw [insert] at result
  exact result
private theorem oneForget (t : Term k n) : (Substitution.single t).comp (QHV.wk k n) =
    Substitution.identity (root k n) := by
  apply Environment.root_ext
  · exact ShapeTuple.id_comp _
  · intro i
    exact Substitution.variables_single_earlier t i
private theorem pathsAt (W : TypeAt k n d) (w : Term k n) :
    (QHV.paths W).subst (Substitution.single w) = .pi (.mk W (pathBinder W w)) := by
  change Ty.pi (.mk ((W.subst (QHV.wk k n)).subst (Substitution.single w))
    ((pathBinder (W.subst (QHV.wk k n)) (.var (Fin.last n))).subst (Substitution.single w).bind)) = _
  rw (config := {transparency := .default}) [pathBinder_subst, ← Ty.subst_comp, oneForget, Ty.subst_id]
  congr 3
  exact Substitution.variables_single_bound w
abbrev centerW (W : TypeAt k n d) (c : Term k n) : Term k n := .fst (QHV.outer W) c
def contractPath (W : TypeAt k n d) (c q : Term k n) : Term k n :=
  .app (.mk W (pathBinder W (centerW W c))) (.snd (QHV.outer W) c) q
theorem pathChecked {W : TypeAt k n d} {c q : Term k n} (hv : Valid Γ) (hc : HasType Γ c (QHV.contr W))
    (hq : HasType Γ q W) : HasType Γ (contractPath W c q) (.identity W (centerW W c) q) := by
  have h := hc.projectSecond hv
  rw (config := {transparency := .default}) [pathsAt] at h
  have app := h.apply hv hq
  exact pathBinder_single W (centerW W c) q ▸ app
theorem uniqueFromCenter {c₀ lift : Term k n} (hv : Valid Γ)
    (hc : HasType Γ c₀ (QHV.contr (.sigma (.mk A B)))) (hu : HasType Γ lift (.sigma (.mk A B))) :
    ∃ e : Term k n, HasType Γ e (.identity A
      (first A B (centerW (.sigma (.mk A B)) c₀)) (first A B lift)) :=
  ⟨_, checked hv hc.projectFirst hu (pathChecked hv hc hu)⟩
/-- Covariant-uniqueness for the actual QHU lift space: any supplied lift
over the same (a,x,f,u) has endpoint propositionally equal to transport.
No equality reflection or function extensionality is assumed. -/
theorem uniqueEndpoint (l m : Nat) {Γ : Block 0 6} {c lift : Term 0 6}
    (hv : Valid Γ) (hc : HasType Γ c (QHV.contr (QHU.sigma l m))) (hu : HasType Γ lift (QHU.sigma l m)) :
    ∃ e : Term 0 6, HasType Γ e (.identity (RzkSource.C1.YonedaEvaluation.value l m 3 (.var (3 : Fin 6)))
      (.fst (QHV.inner l m) (centerW (QHU.sigma l m) c)) (.fst (QHV.inner l m) lift)) :=
  uniqueFromCenter hv hc hu
#print axioms checked
#print axioms uniqueEndpoint
end QHX
