import RzkCore.Inductive

open RzkCore RzkCore.PointData

namespace PointTests

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def origin (name : String) : DeclarationId :=
  ⟨"local", "point", "tests/inductive/point.rzk", [], name⟩
private def closed : Target := ⟨[], none⟩
private def vecAt (i : Index) : Target := ⟨[0], some i⟩
private def treeAt (i : Index) : Target := ⟨[], some i⟩

private def nat : Signature :=
  ⟨origin "nat", 0, false, [⟨"zero", [], closed⟩, ⟨"suc", [.child closed], closed⟩]⟩
private def vec : Signature :=
  ⟨origin "vec", 1, true, [⟨"nil", [], vecAt .zero⟩,
    ⟨"cons", [.nat, .element 0, .child (vecAt (.var 1))], vecAt (.succ (.var 2))⟩]⟩
private def graft : Point :=
  ⟨"graft", [.nat, .child (treeAt (.var 0)), .nat, .equal (.var 0) (.var 2),
    .child (treeAt (.var 1))], treeAt (.var 4)⟩
private def tree : Signature :=
  ⟨origin "tree", 0, true, [⟨"tip", [.nat], treeAt (.var 0)⟩, graft]⟩
private def env : Environment limits := ⟨[], []⟩

example : (env.install nat [.eliminate .induction (nat.eliminator .induction)]).isSome = true := rfl
example : (env.install vec [.eliminate .recursion (vec.eliminator .recursion)]).isSome = true := rfl
example : (env.install tree []).isSome = true := rfl
example : ((env.install nat []).bind (fun e => e.install nat [])).isSome = false := rfl
example : (check {limits with height := 1} vec []).isSome = false := rfl

-- The two hypotheses precede different sets of later binders.
example : graft.equation.binders =
    [.field .nat, .field (.child (treeAt (.var 0))), .hypothesis (treeAt (.var 1)),
      .field .nat, .field (.equal (.var 0) (.var 3)),
      .field (.child (treeAt (.var 1))), .hypothesis (treeAt (.var 2))] := rfl
example : graft.equation.result = treeAt (.var 6) := rfl

private def bad (fs : List Field) (r : Target) : Signature :=
  {vec with points := [⟨"bad", fs, r⟩]}

example : (check limits (bad [.arrow (.child (vecAt .zero)) .nat] (vecAt .zero)) []).isSome =
    false := rfl
example : (check limits (bad [.element 0] (vecAt (.var 0))) []).isSome = false := rfl
example : (check limits (bad [.nat] (vecAt (.var 1))) []).isSome = false := rfl
example : (check limits (bad [.element 1] (vecAt .zero)) []).isSome = false := rfl
example : (check limits (bad [] (vecAt (.succ .self))) []).isSome = false := rfl
example : (check limits (bad [.child (vecAt .self)] (vecAt .zero)) []).isSome = false := rfl
example : (check limits (bad [.child (treeAt .zero)] (vecAt .zero)) []).isSome = false := rfl
example : (check limits (bad [] ⟨[0], none⟩) []).isSome = false := rfl

private def altered := {nat.eliminator .induction with methods :=
  [⟨"zero", [], closed⟩, ⟨"suc", [.field (.child closed)], closed⟩]}
example : (env.install nat [.eliminate .induction altered]).isSome = false := rfl
example : (env.install nat [.compute .induction "suc" ⟨"suc", [], closed⟩]).isSome = false := rfl

private def N := (check limits nat []).get (by rfl)
private def P : Parameters N := fun _ => Unit
private abbrev Num := Tree P ()
private def zero : Num := Tree.node (P := P) ⟨0, by decide⟩ () (fun i => nomatch i)
private def suc (n : Num) : Num := Tree.node (P := P) ⟨1, by decide⟩ ⟨(), ()⟩ fun i =>
  match i with
  | none => n
  | some j => nomatch j

private def countMethods : Methods P (fun _ _ => Nat) := by
  rintro ⟨_|_|n, h⟩ x ts ih
  · exact 0
  · exact ih none + 1
  · exact False.elim (by change n + 2 < 2 at h; omega)

private def count (t : Num) := recurse P (fun _ => Nat) countMethods () t
example : count (suc (suc zero)) = 2 := rfl

-- Induction at a motive which mentions the scrutinee.
private def numberMethods : Methods P (fun _ t => Fin (count t + 1)) := by
  rintro ⟨_|_|n, h⟩ x ts ih
  · exact ⟨0, Nat.zero_lt_succ _⟩
  · exact (ih none).succ
  · exact False.elim (by change n + 2 < 2 at h; omega)

example : (eliminate P (fun _ t => Fin (count t + 1)) numberMethods () (suc (suc zero))).val = 2 := rfl

private def V := (check limits vec []).get (by rfl)
private def A : Parameters V := fun _ => Bool
private def nil : Tree A (0 : Nat) := Tree.node (P := A) ⟨0, by decide⟩ () (fun i => nomatch i)
private def cons (i : Nat) (b : Bool) (xs : Tree A i) : Tree A (i+1) :=
  Tree.node (P := A) ⟨1, by decide⟩ ⟨i, b, (), ()⟩ fun pos =>
    match pos with
    | none => xs
    | some j => nomatch j

private def lengthMethods : Methods A (fun i _ => Fin (Nat.succ i)) := by
  rintro ⟨_|_|n, h⟩ x ts ih
  · exact ⟨0, Nat.zero_lt_succ _⟩
  · exact (ih none).succ
  · exact False.elim (by change n + 2 < 2 at h; omega)

example : (eliminate A (fun i _ => Fin (Nat.succ i)) lengthMethods (2 : Nat)
    (cons 1 true (cons 0 false nil))).val = 2 := rfl

example : (recurse A (fun i => Fin (Nat.succ i)) lengthMethods (2 : Nat)
    (cons 1 true (cons 0 false nil))).val = 2 := rfl

-- A branch that actually consumes both recursive hypotheses and carries
-- a dependent equality field behind the first recursive argument.
private def T := (check limits tree []).get (by rfl)
private def B : Parameters T := fun _ => Unit
private def tip (n : Nat) : Tree B n :=
  Tree.node (P := B) ⟨0, by decide⟩ ⟨n, ()⟩ (fun i => nomatch i)
private def join (n : Nat) (p : Tree B n) (m : Nat) (e : m = n) (q : Tree B m) : Tree B n :=
  Tree.node (P := B) ⟨1, by decide⟩ ⟨n, (), m, ⟨e⟩, (), ()⟩ fun pos =>
    match pos with
    | none => p
    | some none => q
    | some (some j) => nomatch j

private def sizeBranches : Branches B (fun _ _ => Nat) := by
  rintro ⟨_|_|n, h⟩ x w
  · exact 1
  · exact (w none).2 + (w (some none)).2 + 1
  · exact False.elim (by change n + 2 < 2 at h; omega)
example (n : Nat) : recurse B (fun _ => Nat) (fromBranches B (fun _ _ => Nat) sizeBranches)
    n (join n (tip n) n rfl (tip n)) = 3 := rfl

private def wrongShift := {tree.eliminator .induction with methods :=
  [tree.points[0].equation, {graft.equation with result := treeAt (.var 4)}]}
example : (env.install tree [.eliminate .induction (tree.eliminator .induction)]).isSome =
    true := rfl
example : (env.install tree [.eliminate .induction wrongShift]).isSome = false := rfl
example : (env.install {nat with points := [⟨"rec-nat", [], closed⟩]} []).isSome = false := rfl

private def vary : Application V Bool where
  params b _ := if b then Bool else Nat
  tag := ⟨0, by decide⟩
  args _ := ()
  children _ i := nomatch i
example : (vary.subst Bool.not).construct = fun x => vary.construct (!x) :=
  vary.construct_subst Bool.not

example : (env.install {nat with points := [⟨"ind-b-nat", [], closed⟩]} []).isSome = false := rfl
example : (env.install {nat with points := []} []).isSome = true := rfl
example : (env.install nat [.eliminate .induction (nat.eliminator .recursion)]).isSome =
    false := rfl

#print axioms Application.recurse_subst
#print axioms Environment.installed
#print axioms compute_branches
#print axioms compute_rec
#print axioms pack_unpack
#print axioms unpack_pack
#print axioms Application.construct_subst
#print axioms Application.eliminate_subst
#print axioms checkFields_sound
#print axioms check_exact
#print axioms method_ok
#print axioms aligned_entry
#print axioms compute
#print axioms Application.compute_subst

#print axioms RzkCore.PointData.Index.sound
#print axioms RzkCore.PointData.Target.sound
#print axioms RzkCore.PointData.Field.sound
#print axioms RzkCore.PointData.Index.project
#print axioms RzkCore.PointData.Projects.advance
#print axioms RzkCore.PointData.Projects.hypothesis
#print axioms RzkCore.PointData.Index.Sorted.rename
#print axioms RzkCore.PointData.Target.Sorted.rename
#print axioms RzkCore.PointData.Telescope.methodSorted
#print axioms RzkCore.PointData.Target.project
#print axioms RzkCore.PointData.point_ok
#print axioms RzkCore.PointData.Telescope.aligned

end PointTests
