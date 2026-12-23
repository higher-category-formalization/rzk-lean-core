import QIJ
/-! Actual computation at arbitrary u,x,f meets a supplied dependent lift
at its *own* endpoint. The displayed lift inhabitant is not replaced by
a variable already assuming the desired identity. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIK
def FstUnder {k n} (Γ : Block k n) : Term k n → Prop
  | .fst (.mk A B) p => HasType Γ p (.sigma (.mk A B))
  | _ => True
theorem fstInv {k n u : Nat} {Γ : Block k n} {t : Term k n} {T : TypeAt k n u} (h : HasType Γ t T) : FstUnder Γ t :=
  match h with
  | .fst _ p => p
  | .convert h _ _ => fstInv h
  | .var .. => True.intro
  | .star .. => True.intro
  | .line .. => True.intro
  | .quote .. => True.intro
  | .up .. => True.intro
  | .down .. => True.intro
  | .lam .. => True.intro
  | .app .. => True.intro
  | .pair .. => True.intro
  | .snd .. => True.intro
  | .abs .. => True.intro
  | .eval .. => True.intro
  | .identityRefl .. => True.intro
  | .j .. => True.intro
termination_by structural h
abbrev B (l m : Nat) := (QHV.inner l m).subst QHW.map3
abbrev W (l m : Nat) := (QHU.sigma l m).subst QHW.map3
abbrev Y (l m : Nat) := (YonedaEvaluation.value l m 3 (.var (3 : Fin 6))).subst QHW.map3
abbrev D (l m : Nat) := (Ty.extension (QHU.label l m)).subst QHW.map3.bind
abbrev cen (l m : Nat) := QHX.centerW (W l m) (QHW.atu l m)
private theorem out (l m : Nat) : (QHV.outer (QHU.sigma l m)).subst QHW.map3 = QHV.outer (W l m) := by
  have e := QHZ.contrSub (QHU.sigma l m) QHW.map3
  change Ty.sigma ((QHV.outer (QHU.sigma l m)).subst QHW.map3) = Ty.sigma (QHV.outer (W l m)) at e
  injection e with _ _ h
theorem covAt (l m : Nat) : HasType (QHW.G l m) (QHW.atu l m) (QHV.contr (W l m)) := by
  have b := (QIJ.betaF l m).typings.2
  have h := fstInv (fstInv b)
  change HasType (QHW.G l m) (QHW.atu l m) (.sigma ((QHV.outer (QHU.sigma l m)).subst QHW.map3)) at h
  rw [out] at h
  exact h
private theorem reduced (l m : Nat) : QHW.body l m = QHX.first (Y l m) (D l m) (cen l m) := by
  change Tm.fst (B l m) (.fst ((QHV.outer (QHU.sigma l m)).subst QHW.map3) (QHW.atu l m)) = _
  rw [out]
  rfl
private theorem changeRight {k n d : Nat} {Γ : Block k n} {A : TypeAt k n d} {a x y e : Term k n}
    (hv : Valid Γ) (ha : HasType Γ a A) (hxy : TermEq Γ x y A) (he : HasType Γ e (.identity A a x)) :
    HasType Γ e (.identity A a y) := by
  have eq := TypeEq.instantiate hv ha.formation (ha.pathBinderForm hv) hxy
  rw (config := {transparency := .default}) [pathBinder_single,pathBinder_single] at eq
  exact .convert he eq eq.formations.2
theorem endpoint (l m : Nat) {v edge : Term 0 7} (hv : HasType (QHW.G l m) v (Y l m))
    (hd : HasType (QHW.G l m) edge ((D l m).subst (Substitution.single v))) :
    ∃ h : Term 0 7, HasType (QHW.G l m) h (.identity (Y l m) (QIJ.three l m) v) := by
  let g := QIJ.ambient l m
  let c := covAt l m
  let p := Tm.pair (B l m) v edge
  have hp : HasType (QHW.G l m) p (W l m) := .pair c.formation.sigmaPremises.1 hv hd
  obtain ⟨e,he⟩ := QHX.uniqueFromCenter g c hp
  have endEq : TermEq (QHW.G l m) (QHX.first (Y l m) (D l m) p) v (Y l m) := .fstBeta hp.projectFirst hv hp
  have hr := changeRight g c.projectFirst.projectFirst endEq he
  have left := QIJ.betaF l m
  rw [reduced] at left
  exact ⟨e,QIE.changeLeft g left hv hr⟩
theorem outerSub {k n k' n' d : Nat} (W : TypeAt k n d) (s : RawMap k n k' n') :
    (QHV.outer W).subst s = QHV.outer (W.subst s) := by
  have eq := QHZ.contrSub W s
  change Ty.sigma ((QHV.outer W).subst s) = Ty.sigma (QHV.outer (W.subst s)) at eq
  injection eq with _ _ h
theorem endpointAt {k n : Nat} (l m : Nat) {Γ : Block k n} (s : RawMap 0 7 k n)
    (g : Valid Γ) (hs : OpenMap (QHW.G l m) Γ s)
    {v edge : Term k n} (hv : HasType Γ v ((Y l m).subst s))
    (hd : HasType Γ edge (((D l m).subst s.bind).subst (Substitution.single v))) :
    ∃ h : Term k n, HasType Γ h (.identity ((Y l m).subst s) ((QIJ.three l m).subst s) v) := by
  have c := (covAt l m).subst hs
  rw (config := {transparency := .default}) [QHZ.contrSub] at c
  let pp := Tm.pair ((B l m).subst s) v edge
  have hp : HasType Γ pp ((W l m).subst s) := .pair c.formation.sigmaPremises.1 hv hd
  obtain ⟨e,he⟩ := QHX.uniqueFromCenter g c hp
  have eq : TermEq Γ (.fst ((B l m).subst s) pp) v ((Y l m).subst s) := .fstBeta hp.projectFirst hv hp
  have hr := changeRight g c.projectFirst.projectFirst eq he
  have left := (QIJ.betaF l m).subst hs
  rw (config := {transparency := .default}) [reduced] at left
  change TermEq Γ ((QIJ.three l m).subst s)
    (.fst ((B l m).subst s) (.fst ((QHV.outer (W l m)).subst s) ((QHW.atu l m).subst s))) ((Y l m).subst s) at left
  rw (config := {transparency := .default}) [outerSub] at left
  exact ⟨e,QIE.changeLeft g left hv hr⟩
#print axioms endpointAt
#print axioms covAt
#print axioms endpoint
end QIK

