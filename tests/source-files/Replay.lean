import RzkCore.SourceFiles
import RzkCore.Certificate

namespace RzkCore.SourceFiles.Tests

private def a : FileKey := ⟨"upstream", "revA", "A.rzk", "lib/A.rzk", "shaA", "codeA"⟩
private def b : FileKey := ⟨"client", "revB", "B.rzk.md", "B.rzk.md", "shaB", "codeB"⟩
private def manifest : Manifest :=
  ⟨"client", "revB", "shaManifest", "fbd8b2676c1aeabdad4ec3fc4df8b0948218584a",
    ["rzk-1", "--rstt-safe=off", "holes=forbidden"], [a,b]⟩
private def cmd (i : Nat) (tag : String) (names : List String) (text : String) : Event :=
  ⟨i, 1, i+1, 1, text, false, tag, names, [], [], [], [], []⟩
private def x := cmd 2 "postulate" ["x"] "#postulate x : U"
private def option := cmd 3 "set" ["verbosity","normal"] "#set-option \"verbosity\" = \"normal\""
private def identity : Event := { cmd 4 "definition" ["identity"]
    "#define identity (P : U) (x : P) : P := x" with
  locals := ["x", "P"], header := ["P"], body := ["x"] }
private def first : File := ⟨a, [], [x]⟩
private def second : File := ⟨b, [a], [option, identity]⟩
private def input : Input := ⟨manifest, [first, second]⟩
private def shadowed : Site := ⟨⟨a.owner, a.revision, a.path, [], "x"⟩, 0⟩
private def target : Site := ⟨⟨b.owner, b.revision, b.path, [], "identity"⟩, 1⟩
private def row : Row :=
  ⟨target, 0, identity, [], [], [⟨b, [], 0, option⟩], [shadowed]⟩
private def req : Request := ⟨manifest, row⟩

example : accepts input target req = true := by rfl
example : accepts input target { req with manifest := { manifest with order := [b,a] } } =
    false := by rfl
example : accepts input target { req with manifest := { manifest with order :=
    [{ a with digest := "other" }, b] } } = false := by rfl
example : accepts input target { req with row := { row with options := [] } } = false := by rfl
example : accepts input shadowed req = false := by rfl
example : resolve ⟨manifest, [first, { second with imports := [{a with digest := "other"}] }]⟩ =
    none := by rfl
example : resolve ⟨manifest, [first, { second with imports := [] }]⟩ = none := by rfl
example : resolve ⟨manifest, [{first with events := [{ x with hole := true }]}, second]⟩ =
    none := by rfl
example : resolve ⟨manifest, [first, { second with events := [{identity with uses := ["y"]}] }]⟩ =
    none := by rfl
example : readTree [] [shadowed] ["x"] = some (.imported shadowed.id) := by rfl
example : readTree ["x"] [shadowed] ["x"] = some (.localName "x") := by rfl
example : readTree ["P"] [shadowed] ["x", "P", ""] =
    some (.app (.imported shadowed.id) (.localName "P")) := by rfl

private def ctx : Context := ⟨[], [], [(.id, .var 0), (.id, .univ .zero)]⟩
private def env : Source.Environment := ⟨ctx, ["x", "P"], [], [], 2⟩
private theorem ok : env.Valid := by
  have empty : Derivable env.limits (.isContext ⟨[], [], []⟩) := .boundedContext rfl .nil
  have one : env.limits.Allows (.succ .zero) := ⟨by trivial, by decide⟩
  have zero : env.limits.Allows .zero := ⟨by trivial, by decide⟩
  have P := Derivable.extendContext empty (empty.univForm (l := .zero) one) rfl
  exact ⟨.extendContext P (.typeOfMember (.var (A := .univ .zero) (i := 0) P rfl) zero) rfl,
    rfl, by decide, by simp [env]⟩

private def sub : Source.Submission :=
  ⟨env, ⟨target.id, .localName "P", .localName "x"⟩, env.key target.id, [], [],
    .hasType ctx (.var 0) (.var 1)⟩
private def cert := BoundedCertificate.variable ctx 0 (.var 0)

theorem fromFiles : Bound input target req ∧ project row env = some sub.source ∧
    Source.Corresponds env sub.source sub :=
  verify_sound (ok := ok) (checker := boundedCertifyingChecker env.limits) (cert := cert) (by rfl)

example : verify input target req ok {sub with source := {sub.source with
    body := .imported shadowed.id}} (boundedCertifyingChecker env.limits) cert = false := by rfl
example : project row {env with names := ["P","x"]} = none := by rfl

#print axioms importsOK_prefix
#print axioms accepts_sound
#print axioms verify_sound
#print axioms fromFiles

end RzkCore.SourceFiles.Tests
