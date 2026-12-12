import RzkCore.SourceFiles

/-!
# A finite source input for constant finality

The caller obtains the pinned files independently (#698) and the finite
elaboration plan from the audited extractor. The latter is a trusted input,
including the decoration of universes, closure of sections, annotation of
lambdas and the record of reduction lookups. No submitted judgment or
certificate supplies these premises. The trace checker constructs all raw
judgments and checks the structural input to BR-1. It does not check typing.
-/

namespace RzkCore.SourceReplay

open SourceFiles

structure Origin where
  file : FileKey
  command : Event
  deriving DecidableEq

/-- Open terms use free slots for earlier ordinary declarations, newest
first. The shape abbreviation Δ¹ is expanded by the adapter. -/
structure Template where
  origin : Origin
  generalized : List String
  signature : Expr
  term : Expr
  references : List String
  consultations : List String
  usesInterval : Bool
  deriving DecidableEq

structure Plan where
  manifest : Manifest
  interval : Origin
  entries : List Template
  deriving DecidableEq

/-- Bind all source and conversion occurrences to exact instances. -/
structure Entry where
  site : Site
  key : DeclarationKey
  ty : Expr
  value : Expr
  proofUses : List DeclarationUse
  conversionUses : List DeclarationUse
  deriving DecidableEq

def Entry.goal (e : Entry) : Judgment := .hasType ⟨[], [], []⟩ e.value e.ty

def Entry.use (e : Entry) : DeclarationUse := ⟨e.key, e.goal⟩

def Entry.footprint (e : Entry) : DeclarationFootprint :=
  ⟨⟨e.proofUses, []⟩, ⟨e.conversionUses, []⟩⟩

/-- U is U₀. FunExt and WeakFunExt have result sort U₁. Include the
successor needed to classify the signatures, even when absent in a term. -/
def signature : SchemaSignature :=
  ⟨1, [.eq (.var 0) .zero], [.var 0, .succ (.var 0), .succ (.succ (.var 0))], []⟩

def Entry.instanceData (e : Entry) : SchemaInstance :=
  ⟨e.key.levelValues, e.key.height, [], e.goal⟩

def Entry.declaration (e : Entry) : DeclarationInstance :=
  ⟨e.site.id, [], signature, e.instanceData⟩

private def locate (rows : List Row) (o : Origin) : Option Row :=
  rows.find? fun r => decide (r.site.id.repository = o.file.owner ∧
    r.site.id.revision = o.file.revision ∧ r.site.id.modulePath = o.file.path ∧
    r.slot = 0 ∧ r.command = o.command ∧ r.command.tag = "definition")

private def lookupName (earlier : List Entry) (name : String) : Option Entry :=
  earlier.find? fun e => e.site.id.name == name

/-- Collect all globals that survive in a template, including inferred
annotations. Reduction can consult additional globals absent from this list. -/
private def slots (depth : Nat) : Expr → List Nat
  | .var i => if depth ≤ i then [i - depth] else []
  | .univ _ | .unitType | .unit | .recBot => []
  | .pi A B | .sigma A B | .lam A B => slots depth A ++ slots (depth + 1) B
  | .recOr _ a _ b | .app a b | .pair a b | .restrict a _ b => slots depth a ++ slots depth b
  | .fst a | .snd a | .refl a | .modal _ a | .modIntro _ a | .shapeApp a _
  | .shapePi _ _ a | .shapeLam _ _ a => slots depth a
  | .id a b c | .coerce a b c => slots depth a ++ slots depth b ++ slots depth c
  | .idElim A a B d y p =>
    slots depth A ++ slots depth a ++ slots (depth + 2) B ++ slots depth d ++
      slots depth y ++ slots depth p

private def instantiate (input : Input) (rows : List Row) (interval : Site)
    (earlier : List Entry) (t : Template) : Option (List Entry) := do
  guard (t.origin.file ∈ input.manifest.order)
  let row ← locate rows t.origin
  guard (t.usesInterval = (row.site.id.name == "hom"))
  if t.usesInterval then guard (interval ∈ row.earlier)
  let resolveRef := fun name => do
    let e ← lookupName earlier name
    guard (e.site ∈ row.earlier)
    return e.use
  let proofUses ← t.references.mapM resolveRef
  let conversionUses ← t.consultations.mapM resolveRef
  guard (t.signature.checkScope [] earlier.length && t.term.checkScope [] earlier.length)
  for i in slots 0 t.signature ++ slots 0 t.term do
    let e ← earlier[i]?
    guard (e.site.id.name ∈ t.references ∨ e.site.id.name ∈ t.consultations)
  let subst : TermSubst := fun i => (earlier[i]?.map Entry.value).getD (.var 0)
  let key : DeclarationKey := ⟨row.site.id, [0], 3, []⟩
  let entry : Entry := ⟨row.site, key, t.signature.substTerm [] subst,
    t.term.substTerm [] subst, proofUses, conversionUses⟩
  return entry :: earlier

def rootName := "is-final-constant-is-final"

/-- The request names the exact source plan and the complete newest-first
environment. Its head is the closed BR-1 goal. -/
structure Request where
  plan : Plan
  root : Entry
  earlier : List Entry
  deriving DecidableEq

def prepare (input : Input) (plan : Plan) : Option Request := do
  guard (plan.manifest = input.manifest)
  guard (plan.manifest.owner = "higher-category-formalization/rzk-formalizations")
  guard (plan.manifest.revision = "d171b847b3e968dcc04bd3b42903b78b03f4ca1d")
  guard (plan.interval.file ∈ input.manifest.order)
  guard (plan.interval.file.revision = "f3176d918c293faa42efbdda729963aba05bbf7e")
  let rows ← SourceFiles.resolve input
  let shape ← locate rows plan.interval
  guard (shape.site.id.name = "Δ¹" ∧ plan.entries.length = 37)
  let root :: earlier ← plan.entries.foldlM (instantiate input rows shape.site) [] | none
  guard (root.site.id.name = rootName ∧ root.site.id.revision = input.manifest.revision ∧
    root.site.id.modulePath = "src/categories/01-final-objects.rzk.md")
  let funextEntry ← lookupName earlier "FunExt"
  let .pi domain _ := root.ty | none
  let .lam annotation _ := root.value | none
  guard (domain = funextEntry.value ∧ annotation = domain)
  return ⟨plan, root, earlier⟩

/-- This checker authenticates a source footprint only. Typed certificate
verification must still establish derivability of each advertised judgment. -/
def Recorded (entries : List Entry) (_ : List CheckedDeclaration)
    (d : DeclarationInstance) (f : DeclarationFootprint) : Prop :=
  ∃ e ∈ entries, d.key = e.key ∧ d.instanceData.judgment = e.goal ∧ f = e.footprint

def recording (entries : List Entry) : DeclarationVerifier Entry (Recorded entries) where
  verify _ d e :=
    if e ∈ entries ∧ d.key = e.key ∧ d.instanceData.judgment = e.goal then
      some e.footprint else none
  sound {earlier d e f} h := by
    split at h
    next ok => exact ⟨e, ok.1, ok.2.1, ok.2.2, (Option.some.inj h).symm⟩
    next => contradiction

def Request.entries (r : Request) := r.root :: r.earlier

def Request.submissions (r : Request) : List (DeclarationSubmission Entry) :=
  r.entries.reverse.map fun e => ⟨e.declaration, some e⟩

def audit (r : Request) : Option (List CheckedDeclaration) :=
  checkDeclarations (recording r.entries) [] r.submissions

/-- Compare actual #556 results, including the conversion ledger, with the
submitted entries in their original newest-first order. -/
abbrev Report := DeclarationUse × List DeclarationUse × List DeclarationUse

def report (d : CheckedDeclaration) : Report :=
  (⟨d.key, d.declaration.instanceData.judgment⟩, d.footprint.proofDeps.declarations,
    d.footprint.conversionDeps.declarations)

def Entry.report (e : Entry) : Report := (e.use, e.proofUses, e.conversionUses)

def matchesReports (r : Request) (d : CheckedDeclaration) (prior : List CheckedDeclaration) : Bool :=
  decide (report d = r.root.report ∧ prior.map report = r.earlier.map Entry.report ∧
    d.reportedAssumptions = []) &&
  prior.all fun x => decide (x.key ∈ d.dependencyClosure)

def accepts (input : Input) (expected : Plan) (proposal : Request) : Bool :=
  decide (prepare input expected = some proposal) &&
  match audit proposal with
  | some (d :: prior) => matchesReports proposal d prior
  | _ => false

/-- Every accepted input yields the exact checked root judgment and prefix,
with actual instances, both support lists and no external assumptions.
The root transitively uses every earlier entry. -/
theorem accepts_sound {input expected proposal} (ok : accepts input expected proposal = true) :
    prepare input expected = some proposal ∧
    ∃ d prior, audit proposal = some (d :: prior) ∧
      CheckedHistory (Recorded proposal.entries) [] (d :: prior) ∧
      d.key = proposal.root.key ∧ d.declaration.instanceData.judgment = proposal.root.goal ∧
      report d = proposal.root.report ∧ prior.map report = proposal.earlier.map Entry.report ∧
      d.reportedAssumptions = [] ∧ ∀ x ∈ prior, x.key ∈ d.dependencyClosure := by
  obtain ⟨eq, success⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true eq, ?_⟩
  cases h : audit proposal with
  | none => simp [h] at success
  | some history =>
    cases history with
    | nil => simp [h] at success
    | cons d prior =>
      simp only [h, matchesReports, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at success
      have exactHead : DeclarationUse.mk d.key d.declaration.instanceData.judgment =
          proposal.root.use := congrArg Prod.fst success.1.1
      obtain ⟨key, goal⟩ := DeclarationUse.mk.inj exactHead
      exact ⟨d, prior, rfl, checkDeclarations_sound (recording proposal.entries) h, key, goal,
        success.1.1, success.1.2.1, success.1.2.2, success.2⟩

theorem exact_replay {input expected a b}
    (ha : accepts input expected a = true) (hb : accepts input expected b = true) :
    a.root.goal = b.root.goal ∧ a.earlier = b.earlier ∧ a.plan = b.plan := by
  have eq := Option.some.inj ((accepts_sound ha).1.symm.trans (accepts_sound hb).1)
  subst b
  exact ⟨rfl, rfl, rfl⟩

end RzkCore.SourceReplay
