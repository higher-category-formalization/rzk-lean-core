import RzkCore.SourceCorrespondence

/-!
# Ordered input correspondence for the pinned rzk-1 parser

The trusted adapter reads the two project manifests separately, hashes raw
and literate-extracted text, parses commands, reports holes, generated names
and projects simple application trees. See tools/source-files. The caller
must supply that independent capture, never a capture chosen by the exporter.

Here we check order and *every* import prefix, replay section and declaration
scope, and bind an exact site to that run. Flags are retained as located
directives, without trying to interpret the release checker's warning policy.
No type checking of general Rzk terms or section generalization is inferred.
-/

namespace RzkCore.SourceFiles

structure FileKey where
  owner : String
  revision : String
  path : String
  mounted : String
  digest : String
  codeDigest : String
  deriving DecidableEq

structure Manifest where
  owner : String
  revision : String
  digest : String
  parser : String
  flags : List String
  order : List FileKey
  deriving DecidableEq

/-- Half-open command envelope, ending at the next command or past EOF.
The original spelling is committed by the file digest. -/
structure Event where
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  canonical : String
  hole : Bool
  tag : String
  names : List String
  uses : List String
  generated : List String
  locals : List String
  header : List String
  body : List String
  deriving DecidableEq

structure File where
  key : FileKey
  imports : List FileKey
  events : List Event
  deriving DecidableEq

structure Input where
  manifest : Manifest
  modules : List File
  deriving DecidableEq

/-- In this CLI each module sees exactly the preceding modules in order. -/
def importsOK (prior : List FileKey) : List File → Bool
  | [] => true
  | m :: ms => decide (m.imports = prior) && importsOK (prior ++ [m.key]) ms

theorem importsOK_prefix {prior files} (ok : importsOK prior files = true)
    (before : List File) (m : File) (after : List File)
    (cut : files = before ++ m :: after) :
    m.imports = prior ++ before.map File.key := by
  subst files
  induction before generalizing prior with
  | nil => simpa [importsOK] using (Bool.and_eq_true_iff.mp ok).1
  | cons x xs ih =>
    have h := ih (prior := prior ++ [x.key]) (Bool.and_eq_true_iff.mp ok).2
    simpa using h

/-- An index disambiguates declarations and parameters even in anonymous sections. -/
structure Site where
  id : DeclarationId
  index : Nat
  deriving DecidableEq

structure Directive where
  file : FileKey
  sections : List String
  index : Nat
  command : Event
  deriving DecidableEq

/-- Scope at a definition, postulate, data type or generated entry. The slot
is zero for the written name, then one-based in its generated list. -/
structure Row where
  site : Site
  slot : Nat
  command : Event
  parameters : List Site
  explicitUses : List Site
  options : List Directive
  earlier : List Site
  deriving DecidableEq

private structure Scope where
  sections : List (String × List Site) := []
  parameters : List Site := []
  options : List Directive := []
  globals : List Site := []
  rows : List Row := []

private def findName (xs : List Site) (n : String) : Option Site :=
  xs.find? fun x => x.id.name == n

private def step (file : FileKey) (s : Scope) (pair : Event × Nat) : Option Scope := do
  let (e, i) := pair
  guard (!e.canonical.isEmpty)
  guard (e.line > 0 ∧ e.column > 0 ∧ e.endColumn > 0 ∧
    (e.line < e.endLine ∨ (e.line = e.endLine ∧ e.column < e.endColumn)))
  let path := (s.sections.map Prod.fst).reverse
  let site := fun name => Site.mk ⟨file.owner, file.revision, file.path, path, name⟩ i
  let fresh := fun (n : String) => !n.isEmpty &&
    (findName s.parameters n).isNone && (findName s.globals n).isNone
  match e.tag, e.names with
  | "open", [n] => return { s with sections := (n, s.parameters) :: s.sections }
  | "close", [n] =>
    let (name, saved) :: rest := s.sections | none
    guard (name = n)
    -- Decl.splitSectionCommands flattens inner blocks into the outer section.
    -- Keep their lexical path, but pop parameters only at the outer close.
    return { s with sections := rest, parameters := if rest.isEmpty then saved else s.parameters }
  | "set", [_, _] | "unset", [_] =>
    return { s with options := ⟨file, path, i, e⟩ :: s.options }
  | "diagnostic", [] => return s
  | "parameter", names =>
    guard (!names.isEmpty && decide names.Nodup && names.all fresh)
    return { s with parameters := (names.map site).reverse ++ s.parameters }
  | "definition", [n] | "postulate", [n] | "data", [n] =>
    guard (e.tag = "data" ∨ e.generated = [])
    let names := n :: e.generated
    guard (decide names.Nodup && names.all fresh)
    let uses ← e.uses.mapM fun x => findName s.parameters x <|> findName s.globals x
    let entries := names.map site
    let rows := entries.zipIdx.map fun (x, slot) =>
      Row.mk x slot e s.parameters uses s.options s.globals
    return { s with globals := entries.reverse ++ s.globals, rows := rows.reverse ++ s.rows }
  | _, _ => none

private def scanFile (s : Scope) (m : File) : Option Scope := do
  let next ← m.events.zipIdx.foldlM (step m.key) s
  guard next.sections.isEmpty
  return { next with parameters := [] }

def resolve (input : Input) : Option (List Row) := do
  guard (input.manifest.parser = "fbd8b2676c1aeabdad4ec3fc4df8b0948218584a")
  guard (input.manifest.flags = ["rzk-1", "--rstt-safe=off", "holes=forbidden"])
  guard (!input.modules.isEmpty)
  guard (input.modules.map File.key = input.manifest.order)
  guard (input.manifest.order.map FileKey.mounted).Nodup
  guard (importsOK [] input.modules)
  guard (input.modules.all fun m => m.events.all fun e => !e.hole)
  let result ← input.modules.foldlM scanFile {}
  return result.rows.reverse

/-- Independently read the indicated site in the trusted capture. -/
def lookup (input : Input) (site : Site) : Option Row := do
  let rows ← resolve input
  rows.find? fun r => decide (r.site = site)

structure Request where
  manifest : Manifest
  row : Row
  deriving DecidableEq

def accepts (input : Input) (site : Site) (request : Request) : Bool :=
  decide (request.manifest = input.manifest ∧ lookup input site = some request.row)

structure Bound (input : Input) (site : Site) (request : Request) : Prop where
  manifest : request.manifest = input.manifest
  exactSite : request.row.site = site
  resolved : ∃ rows, resolve input = some rows ∧ request.row ∈ rows
  order : input.modules.map File.key = request.manifest.order
  noHoles : ∀ m ∈ input.modules, ∀ e ∈ m.events, e.hole = false
  imports : ∀ before m after, input.modules = before ++ m :: after →
    m.imports = before.map File.key

theorem accepts_sound {input site request} (h : accepts input site request = true) :
    Bound input site request := by
  obtain ⟨same, found⟩ := of_decide_eq_true h
  cases result : resolve input with
  | none => simp [lookup, result] at found
  | some rows =>
    simp only [lookup, result] at found
    have matchSite := List.find?_some found
    refine ⟨same, of_decide_eq_true matchSite, ⟨rows, result, List.mem_of_find?_eq_some found⟩, ?_, ?_, ?_⟩
    · rw [same]
      simp [resolve, Option.bind_eq_some_iff, guard] at result
      grind
    · simp [resolve, Option.bind_eq_some_iff, guard] at result
      grind
    · intro before m after cut
      have ok : importsOK [] input.modules = true := by
        simp [resolve, Option.bind_eq_some_iff, guard] at result
        grind
      exact importsOK_prefix ok before m after cut

/-- Postfix projection of the parser's variable/application fragment.
Locals (including active section parameters) win over earlier declarations. -/
def readTree (names : List String) (earlier : List Site) (tokens : List String) :
    Option Source.Surface := do
  let stack ← tokens.foldlM (fun (stack : List Source.Surface) x => do
    if x.isEmpty then
      let arg :: fn :: rest := stack | none
      return .app fn arg :: rest
    if names.contains x then return .localName x :: stack
    let site ← findName earlier x
    return .imported site.id :: stack) []
  let [term] := stack | none
  return term

/-- Project an open definition, before any section generalization. Earlier
exports have to be drawn from this prefix, newest first. Types of the
entries and of the telescope remain the caller's verified elaboration inputs. -/
def project (row : Row) (env : Source.Environment) : Option Source.Claim := do
  guard (row.command.tag = "definition" ∧ row.slot = 0)
  guard (env.names = row.command.locals ++ row.parameters.map (·.id.name))
  guard ((env.prior.map Source.Entry.id).Sublist (row.earlier.map Site.id))
  let A ← readTree env.names row.earlier row.command.header
  let t ← readTree env.names row.earlier row.command.body
  return ⟨row.site.id, A, t⟩

/-- Validate the source environment before invoking the judgment checker. -/
def verify {env : Source.Environment} {Cert : Type} (input : Input) (site : Site)
    (request : Request) (ok : env.Valid) (sub : Source.Submission)
    (checker : CertifyingChecker env.limits Cert) (cert : Cert) : Bool :=
  accepts input site request &&
  decide (project request.row env = some sub.source) &&
  Source.verify ok sub.source sub checker cert

theorem verify_sound {env : Source.Environment} {Cert : Type} {input site request}
    {ok : env.Valid} {sub : Source.Submission}
    {checker : CertifyingChecker env.limits Cert} {cert : Cert}
    (h : verify input site request ok sub checker cert = true) :
    Bound input site request ∧ project request.row env = some sub.source ∧
      Source.Corresponds env sub.source sub := by
  obtain ⟨left, verified⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨bound, projected⟩ := Bool.and_eq_true_iff.mp left
  exact ⟨accepts_sound bound, of_decide_eq_true projected, Source.verify_sound verified⟩

end RzkCore.SourceFiles
