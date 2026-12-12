import RzkCore.IndexedModal

open RzkCore RzkCore.Modal RzkCore.FullVerify RzkCore.FullVerify.IndexedModal

namespace IndexedModalTests

private def limits (h : Nat) : UniverseLimits := ⟨0, fun _ => 0, h⟩
private def name (n : String) : DeclarationId := ⟨"repo", "sha", "module", [], n⟩
private def runAt (b : Block) (u : Use) (height := 2) : Option Locked.Error :=
  match install (L := limits height) ⟨[], []⟩ [] b with
  | none => some .invalidBlock
  | some prior => match applyAt prior u with
    | .ok _ => none
    | .error e => some e

private def D (slot : Nat) (i : Tm) := Tm.app .id (.var slot) i
private def tagged : Block := ⟨name "Tagged", "tagged", [], .unitType, .unit⟩
private def ident : Block := ⟨name "Id", "refl-con", [.var 0, .univ 0], .var 1, .var 0⟩

-- Rzk 575d5954, happy-match-modal.rzk:26–32 and 105–116. The family
-- and constructor slots are generated before the subject x is bound.
private def flat : Use :=
  ⟨0, name "Tagged", .flat, [(.flat, D 1 .unit)], .unit, .var 0,
    .lam .flat .unitType (.lam .flat (D 3 (.var 0)) (.box .flat .unitType)),
    [⟨"tagged", [], .intro .flat .unit⟩], .box .flat .unitType⟩
private def sharp : Use :=
  ⟨0, name "Id", .sharp, [(.sharp, D 1 (.var 2))], .var 3, .var 0,
    .lam .sharp (.var 4) (.lam .sharp (D 3 (.var 0)) (.box .sharp .unitType)),
    [⟨"refl-con", [], .intro .sharp .unit⟩], .box .sharp .unitType⟩
#guard runAt tagged flat = none
#guard runAt ident sharp = none
#guard flat.inductor = name "ind-b-Tagged"
#guard sharp.inductor = name "ind-sharp-Id"

-- Same source name is insufficient. Resolve the entire ID at the
-- requested declaration position, including the source revision.
#guard runAt tagged {flat with index := 1} = some .missing
#guard runAt tagged {flat with family := {flat.family with revision := "other"}} = some .wrongSource
#guard runAt tagged {flat with mode := .id} = some (.pattern .ordinary)
#guard runAt tagged {flat with subject := .unit} = some (.pattern .subject)
#guard runAt tagged {flat with argument := .unitType} = some (.pattern .subject)
-- The same D unit annotation forms in either context. Only the first
-- subject can be read under the matching lock.
#guard runAt tagged {flat with locals := [(.flat, D 1 .unit)]} = none
#guard runAt tagged {flat with locals := [(.id, D 1 .unit)]} = some (.pattern .subject)
private def opposite : Use :=
  {flat with
    mode := .op
    locals := [(.op, D 1 .unit)]
    motive := .lam .op .unitType (.lam .op (D 3 (.var 0)) (.box .op .unitType))
    arms := [⟨"tagged", [], .intro .op .unit⟩]
    goal := .box .op .unitType}
#guard runAt tagged opposite = none
-- Here even forming the annotation needs access to the opposite family.
#guard runAt tagged {opposite with locals := [(.id, D 1 .unit)]} = some .context

-- The explicit binder modes and domains must match, even if a constant
-- body would typecheck in a different telescope.
private def boxed := Tm.box .flat .unitType
#guard runAt tagged {flat with motive := .lam .flat (D 2 .unit) boxed} = some (.pattern .motive)
#guard runAt tagged {flat with
  motive := .lam .id .unitType (.lam .flat (D 3 (.var 0)) boxed)} = some (.pattern .motive)
#guard runAt tagged {flat with
  motive := .lam .flat .unitType (.lam .id (D 3 (.var 0)) boxed)} = some (.pattern .motive)
#guard runAt tagged {flat with
  motive := .lam .flat .unitType (.lam .flat (D 3 .unit) boxed)} = some (.pattern .motive)
#guard runAt tagged {flat with
  motive := .lam .flat .unitType (.lam .flat .unitType boxed)} = some (.pattern .motive)
#guard runAt tagged {flat with arms := []} = some (.pattern .branches)
#guard runAt tagged {flat with arms := flat.arms ++ flat.arms} = some (.pattern .branches)
#guard runAt tagged {flat with arms := [⟨"other", [], .intro .flat .unit⟩]} = some (.pattern .branches)
#guard runAt tagged {flat with arms := [⟨"tagged", [.flat], .intro .flat .unit⟩]} = some (.pattern .fields)
#guard runAt tagged {flat with arms := [⟨"tagged", [], .unit⟩]} = some (.pattern .body)
#guard runAt tagged {flat with goal := .unitType} = some (.pattern .result)

-- An abstract b : A with x : Id A a b, and locals C and H where
-- C i y : U and H i y : C i y. In the final context the slots are
-- x, b, H, C, refl-con A a, Id A a, a, A.
private def app (f i x : Nat) := Tm.app .sharp (.app .sharp (.var f) (.var i)) (.var x)
private def dep : Use :=
  {sharp with
    locals := [(.sharp, D 4 (.var 0)), (.sharp, .var 5),
      (.id, .pi .sharp (.var 4) (.pi .sharp (D 3 (.var 0)) (app 2 1 0))),
      (.id, .pi .sharp (.var 3) (.pi .sharp (D 2 (.var 0)) (.univ 0)))]
    argument := .var 1
    motive := .lam .sharp (.var 7) (.lam .sharp (D 6 (.var 0)) (app 5 1 0))
    arms := [⟨"refl-con", [], app 2 6 4⟩]
    goal := app 3 1 0}
#guard runAt ident dep = none
#guard runAt ident {dep with argument := .var 6} = some (.pattern .subject)
#guard runAt ident {dep with subject := .var 4} = some (.pattern .subject)
#guard runAt ident {dep with goal := app 3 6 4} = some (.pattern .result)
#guard runAt ident {dep with arms := [⟨"refl-con", [], app 2 1 0⟩]} = some (.pattern .body)
#guard runAt ident {dep with subject := .var 4, argument := .var 6, goal := app 3 6 4} = none

-- Fix the index but retain a neutral x in the constructor fiber.
-- H a x has the goal type, yet the branch still needs H a refl-con.
private def sameFiber : Use :=
  {dep with
    locals := (.sharp, D 4 (.var 5)) :: dep.locals.tail
    argument := .var 6
    goal := app 3 6 0}
#guard runAt ident sameFiber = none
#guard runAt ident {sameFiber with arms := [⟨"refl-con", [], app 2 6 0⟩]} = some (.pattern .body)
#guard runAt ident {sameFiber with goal := app 3 6 4} = some (.pattern .result)

-- Installation, freshness, and height including discarded arguments.
#guard runAt {ident with point := .var 1} sharp = some .invalidBlock
#guard runAt {ident with params := [.var 1, .univ 0]} sharp = some .invalidBlock
#guard runAt {tagged with point := .var 0} flat = some .invalidBlock
#guard runAt {tagged with constructorName := "ind-sharp-Tagged"} flat = some .invalidBlock
#guard runAt {tagged with constructorName := ""} flat = some .invalidBlock
#guard runAt tagged flat 1 = some .invalidBlock
private def hidden : Tm := .app .id (.lam .id (.univ 1) .unit) (.univ 0)
private def high := {flat with arms := [⟨"tagged", [], .intro .flat hidden⟩]}
#guard runAt tagged high 2 = some .height
#guard runAt tagged high 3 = none
#guard runAt {tagged with point := hidden} flat 2 = some .invalidBlock
#guard runAt {tagged with point := hidden} flat 3 = none

-- An unused parameter still has to fit, and hidden subterms of
-- the motive participate in the audit even under binders.
#guard runAt {tagged with params := [.univ 1]} flat 2 = some .invalidBlock
#guard runAt {tagged with params := [.univ 1]} flat 3 = none
private def highType : Tm := .app .id (.lam .id (.univ 1) .unitType) (.univ 0)
private def highMotive : Use :=
  {flat with
    motive := .lam .flat .unitType (.lam .flat (D 3 (.var 0)) (.pi .id highType .unitType))
    arms := [⟨"tagged", [], .lam .id highType .unit⟩]
    goal := .pi .id highType .unitType}
#guard runAt tagged highMotive 2 = some .height
#guard runAt tagged highMotive 3 = none

example (I : Type) (j : I) (C : (i : I) → Fiber j i → Type) (c : C j .point) :
    eliminate C c j .point = c := rfl

#print axioms installed
#print axioms specialize_eq
#print axioms specialize_typed
#print axioms applyAt
#print axioms Applied.reserved
#print axioms Plan.compute
#print axioms Realization.run
#print axioms Realization.compute

end IndexedModalTests
