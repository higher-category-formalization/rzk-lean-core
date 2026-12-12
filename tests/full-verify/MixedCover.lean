import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify
open RzkCore.Modal.Conversion RzkCore.MixedInterval RzkCore.FullVerify.Mixed

namespace MixedCoverTests

private def T := Tm.unitType
private def x := Tm.var 0
private def y := Tm.var 1
private def z := Tm.var 2
private def s := Tm.var 3
private def t := Tm.var 4
private def idApp (D a : Tm) := Tm.app .id (.lam .id D x) a
private def extract (D a : Tm) := Tm.letM .id .flat D (D.ren Nat.succ) (.intro .flat a) x
private def fiber (p a : Tm) := Tm.app .id p (.intro .flat a)
private def source (p a : Tm) := fiber p (idApp T a)
private def target (p a : Tm) := fiber p (extract T a)
private def via (a : Tm) : Trace := .trans a .step (.symm .step)
private def A := source z s
private def family : Telescope :=
  [(.flat, source y z), (.flat, source x y), (.flat, .pi .id (.box .flat T) (.univ 0)),
    (.flat,T), (.flat,T)]

private def i := Term.incl (.var 0)
private def j := Term.var 1
private def k := Term.var 2
private def one (u : Term) := Formula.atom ⟨.eq, .aux, u, .top .aux⟩
private def branch (f : Formula) (u : Tm) (w : List Bool) (tr : Trace) : Branch :=
  ⟨⟨f, f, u, .snd .same⟩, w, tr⟩
private def a := branch (one i) x [true] .step
private def b := branch (one j) (idApp A x) [false,true] (.symm .step)
private def c := branch (one k) (extract A x) [false,false,true] (.symm .step)
private def triple (l m r : Branch) : Cover :=
  ⟨family, [(.id,.two),(.id,.aux),(.id,.aux)], .sharp,
    .either l.face (.either m.face r.face), A, target z s, 0, l, [m,r], .same,
    .congr .flat (idApp T s) (extract T s) T (fiber s x) (via s)⟩
private def good := triple a b c

private def diagnostic (q : Cover) (h := 3) :=
  match Cover.verify h q with
  | .error e => some e
  | .ok _ => none

#guard diagnostic good = none
#guard diagnostic good 2 = none
#guard diagnostic {good with target := target z t} = some .comparison
#guard diagnostic {good with types := .step} = some .comparison
#guard diagnostic {good with level := 1} = some .comparison

-- Singleton and longer lists, including a repeat after the third arm.
#guard diagnostic {good with rest := [], premise := a.face, cover := .inl .same} = none
#guard diagnostic {good with
  rest := [b,c,a]
  premise := .either a.face (.either b.face (.either c.face a.face))} = none

-- Mutate each position. In every case the projected guard check succeeds.
private def variants (f : Branch → Branch) :=
  [triple (f a) b c, triple a (f b) c, triple a b (f c)]
private def rejectEach (f : Branch → Branch) (err : Locked.Error) :=
  (variants f).all fun q => (Mixed.verify 3 q.lower).isOk && decide (diagnostic q = some err)
#guard rejectEach (fun v => {v with term := y}) (.split .overlap)
#guard rejectEach (fun v => {v with agreement := .eta}) (.split .overlap)
#guard rejectEach (fun v => {v with domain := .bot, available := .rows [0,1,2]}) (.split .left)
#guard rejectEach (fun v => {v with domain := one (.var 3)}) .context
#guard rejectEach (fun v => {v with point := []}) (.split .left)
#guard rejectEach (fun v => {v with face := .bot, domain := .bot}) (.split .left)

-- The bad domain holds at all three supplied points but fails where
-- i and j are both one. Checking points alone would accept it.
private def domain (u : Term) (v : Branch) :=
  {v with domain := .atom ⟨.le, .aux, .inf i j, u⟩, available := .rows [0,1,2]}
#guard (variants (domain j)).all fun q => (diagnostic q).isNone
#guard good.arms.all fun v => ConvertedSplit.reachable v.face (domain (.bot .aux) v).domain v.point
#guard rejectEach (domain (.bot .aux)) (.split .left)
#guard (variants (fun v => {v with term := .var 5})).all fun q =>
  decide (diagnostic q = some (.split .left))

-- This witness meets the last face but misses the premise.
private def outside := {good with
  premise := a.face
  cover := .inl .same
  rest := [{b with point := [true,true]},c]}
#guard diagnostic outside = some (.split .left)
#guard diagnostic {outside with rest := [{b with point := [true,true]},
  {c with point := [true,false,true]}]} = none

-- Omit one of the three independently necessary faces while retaining
-- the old premise. The supplied coverage certificate fails at every position.
#guard ((variants (fun v => {v with face := .bot})).all fun q =>
  decide (diagnostic {q with premise := good.premise} = some (.split .coverage)))

-- A pointwise join suffices on singleton probes inside sharp. It fails
-- when the bits of one vertex can witness distinct alternatives.
private def joined := {good with premise := one (.sup i (.sup j k)), cover := .rows [0,1,2]}
#guard (Locked.splitAt 3 joined.lower.lower).isOk
#guard diagnostic joined = some (.split .coverage)

-- Forgetting an explicit sharp assumption destroys the middle domain proof.
private def anchor := branch .top x [] .step
private def hidden := {b with face := .sharp b.face, available := .rows [0,1,2]}
private def localTest (m : Branch) := {triple anchor m anchor with premise := .top, cover := .inl .same}
#guard diagnostic (localTest b) = none
#guard (Locked.splitAt 3 ((localTest hidden).individual hidden).lower).isOk
#guard diagnostic (localTest hidden) = some (.split .left)

-- The actual term in any position can erase an argument above the height.
private def large := Tm.app .id (.lam .id (.univ 1) y) (.univ 0)
private def high := [triple {a with term := large} {b with agreement := via x}
    {c with agreement := via x}, triple a {b with term := large} c, triple a b {c with term := large}]
#guard high.all fun q => (diagnostic q).isNone && decide (diagnostic q 2 = some .height)
#guard (Mixed.verify 2 (triple a b {c with term := large}).lower).isOk

#print axioms Cover.Valid.bounded
-- Ordered projection retains coverage. The original evidence is needed
-- separately to justify the actual branches, including non-head arms.
private def L : UniverseLimits := ⟨0, fun _ => 0, 3⟩
private def stream (q : Cover) : List (Ordered.Command L) :=
  [.split ⟨good.lower, .points a.point b.point⟩, .cover q, .cover good]
private def wrong := triple a {b with term := y} c
#guard (Ordered.run [] (stream good)).toOption.map
  (fun (_, rs) => Ordered.lookups (stream good) rs) = some []
#guard wrong.lower.left.term = good.lower.left.term
#guard (Mixed.verify 3 wrong.lower).isOk
#guard (match Ordered.run [] (stream wrong) with | .error e => some e | _ => none) =
  some (.locked (.split .overlap))
#guard (match Ordered.run [] (stream joined) with | .error e => some e | _ => none) =
  some (.locked (.split .coverage))

example {q ds rs} (ok : Ordered.run [] (stream q) = .ok (ds, rs)) :
    Cover.Valid 3 q ∧ Cover.Valid 3 good := by
  have cert := (Ordered.run_sound ok).ordered
  exact ⟨cert.localValid (.cover q) (by simp [stream]),
    cert.localValid (.cover good) (by simp [stream])⟩

#print axioms Ordered.CheckedAt.localValid
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.run_sound

#print axioms Cover.Valid.arms
#print axioms Cover.Valid.individual
#print axioms Cover.Valid.available
#print axioms Cover.Valid.reachable
#print axioms Cover.Valid.covered
#print axioms Cover.Valid.vertexAvailable
#print axioms Cover.Valid.localAvailable
#print axioms Cover.Valid.vertexCovered
#print axioms Cover.Valid.localCovered
#print axioms Cover.verify
#print axioms Cover.verify_sound

end MixedCoverTests
