import RzkCore.SourceFiles
import Lean.Data.Json

open Lean RzkCore.SourceFiles

deriving instance FromJson for FileKey
deriving instance FromJson for Manifest
deriving instance FromJson for Event
deriving instance FromJson for RzkCore.SourceFiles.File
deriving instance FromJson for Input

def main (args : List String) : IO Unit := do
  let path :: rest := args | throw (IO.userError "expected an independent capture")
  let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let input : Input ← IO.ofExcept <| fromJson? data
  match rest with
  | [] => pure ()
  | [candidate] =>
    let payload ← IO.ofExcept <| Json.parse (← IO.FS.readFile candidate)
    let proposed : Input ← IO.ofExcept <| fromJson? payload
    unless proposed = input do throw (IO.userError "capture mismatch")
  | _ => throw (IO.userError "expected capture [candidate]")
  let some rows := resolve input | throw (IO.userError "rejected source environment")
  let some row := rows.getLast? | throw (IO.userError "empty environment")
  unless accepts input row.site ⟨input.manifest, row⟩ do
    throw (IO.userError "failed to recover the last entry")
  IO.println s!"{input.manifest.owner} modules={input.modules.length} entries={rows.length} last={row.site.id.name}"
