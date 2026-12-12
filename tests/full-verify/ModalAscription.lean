import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify
open RzkCore.Modal.Conversion

namespace ModalAscriptionTests

private def T := Tm.unitType
private def x := Tm.var 0
private def y := Tm.var 1
private def z := Tm.var 2
private def idApp (A a : Tm) := Tm.app .id (.lam .id A x) a
private def extract (A a : Tm) := Tm.letM .id .flat A (A.sub (fun i => .var (i+1))) (.intro .flat a) x
private def via (a : Tm) : Trace := .trans a .step (.symm .step)
private def fiber (p a : Tm) := Tm.app .id p (.intro .flat a)
private def source (p a : Tm) := fiber p (idApp T a)
private def target (p a : Tm) := fiber p (extract T a)
private def change (p a : Tm) := Trace.congr .flat (idApp T a) (extract T a) T (fiber p x) (via a)
private def family : Telescope :=
  [(.flat, .pi .id (.box .flat T) (.univ 0)), (.flat,T), (.flat,T)]
private def ann : Ascription :=
  ⟨(.id, source x y) :: family, .id, x, target y z, 0, change z z⟩
#guard ann.verify 3
#guard !Ascription.verify {ann with target := target y (.var 3)} 3
#guard !Ascription.verify {ann with trace := .step} 3
#guard !Ascription.verify {ann with level := 1} 3
#guard !Ascription.verify {ann with mode := .flat} 3
#guard Ascription.verify {ann with mode := .flat, locals := (.flat, source x y) :: family} 3

-- The annotations agree even at height two, but the erased middle doesn't fit.
private def high := Tm.app .id (.lam .id (.univ 1) T) (.univ 0)
private def hidden : Ascription := ⟨[], .id, .unit, T, 0, .trans high (.symm .step) .step⟩
#guard hidden.verify 3
#guard !hidden.verify 2
#guard Ascription.verify {hidden with trace := .step} 2

open RzkCore.MixedInterval RzkCore.FullVerify.Mixed

private def i := Term.incl (.var 0)
private def j := Term.var 1
private def one (t : Term) := Formula.atom ⟨.eq, .aux, t, .top .aux⟩
private def arm (f : Formula) (a : Tm) : Arm := ⟨f, f, a, .snd .same⟩
private def s := Tm.var 3
private def t := Tm.var 4
private def A := source z s
private def split : ConvertedSplit :=
  ⟨(.flat, source y z) :: (.flat, source x y) :: family, [(.id,.two),(.id,.aux)],
    .sharp, .either (one i) (one j), A, target z s, 0,
    arm (one i) (extract A x), arm (one j) (idApp A x),
    .cases (.inl .same) (.inr .same), change s s, via x, [true], [false,true]⟩
private def diagnostic (a : ConvertedSplit) (h := 3) :=
  match ConvertedSplit.verify h a with
  | .error e => some e
  | .ok _ => none
#guard diagnostic split = none
private def wrong := {split with right := arm (one j) (idApp A y)}
-- The guard projection alone cannot certify the original right branch.
#guard (Mixed.verify 3 wrong.lower).isOk
#guard diagnostic wrong = some (.split .overlap)
#guard diagnostic {split with agreement := .step} = some (.split .overlap)
#guard diagnostic {split with target := target z t} = some .comparison
#guard diagnostic {split with types := .step} = some .comparison
#guard diagnostic {split with level := 1} = some .comparison
#guard diagnostic {split with premise := one (.sup i j), cover := .rows [0,1]} =
  some (.split .coverage)
private def domain (u v : Term) : ConvertedSplit :=
  {split with right := ⟨one j, .atom ⟨.le, .aux, u, v⟩, split.right.term, .rows [0,1]⟩}
#guard diagnostic (domain i j) = none
#guard diagnostic (domain j i) = some (.split .right)

-- Erasure of the real right arm cannot hide an over-height argument.
private def large := Tm.app .id (.lam .id (.univ 1) y) (.univ 0)
private def bigRight := {split with right := arm (one j) large}
#guard (Mixed.verify 2 bigRight.lower).isOk
#guard diagnostic bigRight 2 = some (.split .overlap)
#guard diagnostic bigRight 3 = none

-- Each face must meet the premise. The two faces need not meet each other.
private def zeroI := endpoint .two 0 false
private def onlyOne (f : Formula) (w : List Bool) :=
  {split with premise := one i, right := arm f split.right.term, rightPoint := w, cover := .inl .same}
#guard diagnostic (onlyOne (one i) [true]) = none
#guard diagnostic (onlyOne zeroI []) = some (.split .right)
#guard diagnostic (onlyOne zeroI [true]) = some (.split .right)
#guard diagnostic (onlyOne .bot [true]) = some (.split .right)
#guard diagnostic {split with leftPoint := []} = some (.split .left)
#guard diagnostic {split with
  premise := .either (one i) zeroI
  right := arm zeroI split.right.term
  rightPoint := []} = none

private def L (h : Nat) : UniverseLimits := ⟨0, fun _ => 0, h⟩
private def stream (h : Nat) (a : ConvertedSplit) : List (Ordered.Command (L h)) :=
  [.ascribe ann, .splitConv a, .ascribe hidden]
#guard (Ordered.run [] (stream 3 split)).toOption.map (fun (_, rs) => Ordered.lookups (stream 3 split) rs) =
  some []
#guard (match Ordered.run [] (stream 2 split) with | .error err => some err | _ => none) =
  some (.locked .comparison)
#guard (match Ordered.run [] (stream 3 wrong) with | .error err => some err | _ => none) =
  some (.locked (.split .overlap))

example {h a ds rs} (ok : Ordered.run [] (stream h a) = .ok (ds, rs)) :
    ann.Valid h ∧ ConvertedSplit.Valid h a ∧ hidden.Valid h := by
  have cert := (Ordered.run_sound ok).ordered
  exact ⟨cert.localValid (.ascribe ann) (by simp [stream]),
    cert.localValid (.splitConv a) (by simp [stream]),
    cert.localValid (.ascribe hidden) (by simp [stream])⟩

#print axioms Ascribed.formed
#print axioms Ascribed.subst
#print axioms Ascribed.convert
#print axioms TypedAt.sound
#print axioms Ascription.verify_sound
#print axioms ConvertedSplit.Valid.arms
#print axioms ConvertedSplit.Valid.covered
#print axioms ConvertedSplit.verify
#print axioms Ordered.CheckedAt.localValid
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.run_sound

end ModalAscriptionTests
