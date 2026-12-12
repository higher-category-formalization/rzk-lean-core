import RzkCore.SourceReplay
import Lean.Data.Json

open RzkCore RzkCore.SourceFiles RzkCore.SourceReplay

deriving instance Lean.FromJson, Lean.ToJson for Cube, CubeTerm, Tope, Modality, Level, Expr
deriving instance Lean.FromJson, Lean.ToJson for FileKey, Manifest, Event
deriving instance Lean.FromJson for RzkCore.SourceFiles.File, Input
deriving instance Lean.FromJson, Lean.ToJson for Origin, Template, Plan
deriving instance Lean.FromJson, Lean.ToJson for DeclarationId, Site, SchemaKind, SchemaBinding, SchemaArg,
  DeclarationArgument, DeclarationKey, Context, Judgment, DeclarationUse, Entry, SourceReplay.Request

private def reject (label : String) (accepted : Bool) : IO Unit := do
  if accepted then throw (IO.userError s!"unexpected acceptance: {label}")

def main (args : List String) : IO Unit := do
  let [capture, trusted, action, path] := args
    | throw (IO.userError "expected independent capture, trusted plan and emit/check PATH")
  let input : Input ← IO.ofExcept <| Lean.fromJson? (← IO.ofExcept <| Lean.Json.parse
    (← IO.FS.readFile capture))
  let plan : Plan ← IO.ofExcept <| Lean.fromJson? (← IO.ofExcept <| Lean.Json.parse
    (← IO.FS.readFile trusted))
  let some r := prepare input plan | throw (IO.userError "failed to prepare closure")
  let some history := audit r | throw (IO.userError "failed level or dependency audit")
  unless SourceReplay.accepts input plan r do throw (IO.userError "positive control failed")
  let some checked := history.head? | throw (IO.userError "empty history")
  unless checked.key = r.root.key ∧ checked.declaration.instanceData.judgment = r.root.goal ∧
      history.length = 37 ∧ checked.reportedAssumptions = [] do
    throw (IO.userError "unexpected root")
  let a :: b :: files := input.manifest.order | throw (IO.userError "expected modules")
  reject "module swap" (prepare {input with manifest := {input.manifest with order := b::a::files}}
    plan).isSome
  let root := r.root
  reject "missing direct use" (SourceReplay.accepts input plan
    {r with root := {root with proofUses := root.proofUses.drop 1}})
  reject "missing conversion lookup" (SourceReplay.accepts input plan
    {r with root := {root with conversionUses := root.conversionUses.drop 1}})
  reject "missing premise" (audit {r with earlier := r.earlier.drop 1}).isSome
  reject "different level" (audit
    {r with root := {root with key := {root.key with levelValues := [1]}}}).isSome
  reject "insufficient height" (audit
    {r with root := {root with key := {root.key with height := 2}}}).isSome
  reject "wrong source goal" (SourceReplay.accepts input plan
    {r with root := {root with ty := .unitType}})
  let .lam _ body := root.value | throw (IO.userError "missing FunExt binder")
  reject "erased FunExt" (SourceReplay.accepts input plan
    {r with root := {root with value := body}})
  reject "wrong source profile" (SourceReplay.accepts input plan
    {r with plan := {plan with manifest := {plan.manifest with flags := []}}})
  match action with
  | "emit" => IO.FS.writeFile path ((Lean.toJson r).compress ++ "\n")
  | "check" =>
    let proposed : SourceReplay.Request ← IO.ofExcept <| Lean.fromJson? (← IO.ofExcept <|
      Lean.Json.parse (← IO.FS.readFile path))
    unless SourceReplay.accepts input plan proposed do
      throw (IO.userError "submitted replay differs from checked input")
  | _ => throw (IO.userError "expected emit or check")
  IO.println s!"{checked.key.source.name}: {history.length} checked inputs, {root.proofUses.length} direct, {root.conversionUses.length} consultations, all controls passed"
