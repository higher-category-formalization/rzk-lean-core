import RzkCore.Declarations

/-!
# Binding a parsed claim to an exact core judgment

The caller fixes the parsed declaration, local names (newest first), qualified
identities and verified transparent prefix at one level assignment. Byte
parsing, qualification and the provenance of this input are outside the theorem.
A submission cannot provide its own replacement for these inputs.

Only ordinary variables, same-context nullary term imports and explicit Π
application are supported. We choose the first matching local, unfold imports,
and allow literal type agreement or upward universe membership. No section
closing, implicit arguments, general conversion or schema applications.
-/

namespace RzkCore.Source

inductive Surface where
  | localName (name : String)
  | imported (id : DeclarationId)
  | app (fn arg : Surface)
  deriving DecidableEq

structure Claim where
  id : DeclarationId
  header : Surface
  body : Surface
  deriving DecidableEq

/-- Every prefix row exports a term. A consumer cannot assign it a higher schema kind. -/
structure Entry where
  id : DeclarationId
  term : Expr
  ty : Expr
  deriving DecidableEq

structure Environment where
  ctx : Context
  names : List String
  prior : List Entry
  values : List Nat
  height : Nat
  deriving DecidableEq

def Environment.limits (env : Environment) : UniverseLimits :=
  ⟨env.values.length, fun i => env.values[i]?.getD 0, env.height⟩

def Environment.key (env : Environment) (id : DeclarationId) : DeclarationKey :=
  ⟨id, env.values, env.height, []⟩

def Environment.lookup (env : Environment) (id : DeclarationId) : Option Entry :=
  env.prior.find? fun row => decide (row.id = id)

/-- Input evidence for the fixed prefix, independent of the proposed trace. -/
structure Environment.Valid (env : Environment) : Prop where
  context : Derivable env.limits (.isContext env.ctx)
  aligned : env.names.length = env.ctx.types.length
  unique : (env.prior.map Entry.id).Nodup
  checked : ∀ row ∈ env.prior, Derivable env.limits (.hasType env.ctx row.term row.ty)

/-- Ordered import occurrences, with kind determined by the prefix language. -/
structure Reference where
  kind : SchemaKind
  decl : DeclarationUse
  deriving DecidableEq

def Environment.reference (env : Environment) (row : Entry) : Reference :=
  ⟨.term, env.key row.id, .hasType env.ctx row.term row.ty⟩

theorem lookup_sound {env : Environment} (ok : env.Valid) {id row}
    (h : env.lookup id = some row) :
    row ∈ env.prior ∧ (env.reference row).kind = .term ∧
    (env.reference row).decl.key = env.key id ∧
    Derivable env.limits (env.reference row).decl.expected := by
  have mem := List.mem_of_find?_eq_some h
  have matchId := List.find?_some h
  have same : row.id = id := of_decide_eq_true matchId
  exact ⟨mem, rfl, congrArg env.key same, ok.checked row mem⟩

/-- Name resolution and exact ordered dependencies, independent of typing. -/
inductive Reads (env : Environment) : Surface → Expr → List Reference → Prop where
  | localName {n i} (idx : env.names.idxOf n = i) (inBounds : i < env.names.length) :
      Reads env (.localName n) (.var i) []
  | imported {id row} (present : env.lookup id = some row) :
      Reads env (.imported id) row.term [env.reference row]
  | app {s t f a ds dt} :
      Reads env s f ds → Reads env t a dt →
      Reads env (.app s t) (.app f a) (ds ++ dt)

theorem Reads.unique {env s a ds b es}
    (h : Reads env s a ds) (k : Reads env s b es) :
    a = b ∧ ds = es := by
  induction h generalizing b es with
  | localName hx _ =>
    cases k with
    | localName hy _ => exact ⟨congrArg Expr.var (hx.symm.trans hy), rfl⟩
  | imported hx =>
    cases k with
    | imported hy =>
      have h := Option.some.inj (hx.symm.trans hy)
      cases h
      exact ⟨rfl, rfl⟩
  | app _ _ ihf iha =>
    cases k with
    | app hf ha =>
      obtain ⟨rfl, rfl⟩ := ihf hf
      obtain ⟨rfl, rfl⟩ := iha ha
      exact ⟨rfl, rfl⟩

structure Result (env : Environment) (s : Surface) where
  term : Expr
  ty : Expr
  uses : List Reference
  reads : Reads env s term uses
  typing : Derivable env.limits (.hasType env.ctx term ty)

private def asType {l : UniverseLimits} {ctx : Context} {t : Expr} (actual expected : Expr)
    (typed : Derivable l (.hasType ctx t actual)) :
    Option (PLift (Derivable l (.hasType ctx t expected))) :=
  if same : actual = expected then some ⟨same ▸ typed⟩ else
  match actual, expected, typed with
  | .univ i, .univ j, h =>
    if ok : j.checkScope l.arity = true ∧ j.eval l.valuation < l.height ∧
        i.eval l.valuation ≤ j.eval l.valuation then
      some ⟨.memberLift h ⟨Level.checkScope_iff.mp ok.1, ok.2.1⟩ ok.2.2⟩
    else none
  | _, _, _ => none

def synth {env : Environment} (ok : env.Valid) : (s : Surface) → Option (Result env s)
  | .localName n =>
    let i := env.names.idxOf n
    if hi : i < env.names.length then
      match h : env.ctx.types[i]? with
      | some (.id, A) => some ⟨.var i, A.renameTerm (fun j => j + (i+1)), [],
          .localName rfl hi, .var ok.context h⟩
      | _ => none
    else none
  | .imported id =>
    match h : env.lookup id with
    | some row => some ⟨row.term, row.ty, [env.reference row], .imported h,
        (lookup_sound ok h).2.2.2⟩
    | none => none
  | .app s t => do
    let f ← synth ok s
    let a ← synth ok t
    match hf : f.ty with
    | .pi A B =>
      let h ← asType a.ty A a.typing
      return ⟨.app f.term a.term, B.substTerm env.ctx.cubes (TermSubst.single a.term),
        f.uses ++ a.uses, .app f.reads a.reads, .piApp (hf ▸ f.typing) h.down⟩
    | _ => none

structure Elaboration (env : Environment) (src : Claim) where
  header : Result env src.header
  body : Result env src.body
  classifier : Level
  formed : Derivable env.limits (.isType env.ctx header.term classifier)

def elaborate {env : Environment} (ok : env.Valid) (src : Claim) :
    Option (Elaboration env src) := do
  guard (env.lookup src.id).isNone
  let A ← synth ok src.header
  let t ← synth ok src.body
  match hA : A.ty with
  | .univ j =>
    if bound : j.checkScope env.limits.arity = true ∧ j.eval env.limits.valuation < env.height then
      return ⟨A, t, j, .typeOfMember (hA ▸ A.typing) ⟨Level.checkScope_iff.mp bound.1, bound.2⟩⟩
    else none
  | _ => none

/-- Retain both syntax trees even when different names unfold to identical terms. -/
structure Submission where
  environment : Environment
  source : Claim
  key : DeclarationKey
  headerUses : List Reference
  bodyUses : List Reference
  goal : Judgment
  deriving DecidableEq

def Elaboration.submission {env src} (e : Elaboration env src) : Submission :=
  ⟨env, src, env.key src.id, e.header.uses, e.body.uses,
    .hasType env.ctx e.body.term e.header.term⟩

def binds {env : Environment} (ok : env.Valid) (src : Claim) (sub : Submission) : Bool :=
  match elaborate ok src with
  | some e => decide (sub = e.submission)
  | none => false

/-- The source relation says what was read and what is derivable, without referring
to acceptance or to the checker that produced the derivation. -/
structure Corresponds (env : Environment) (src : Claim) (sub : Submission) : Prop where
  fixed : sub.environment = env ∧ sub.source = src ∧ sub.key = env.key src.id
  resolved : ∃ A t l, Reads env src.header A sub.headerUses ∧ Reads env src.body t sub.bodyUses ∧
    Derivable env.limits (.isType env.ctx A l) ∧ sub.goal = .hasType env.ctx t A ∧
    Derivable env.limits (.hasType env.ctx t A)

theorem binds_sound {env : Environment} {ok : env.Valid} {src sub}
    (h : binds ok src sub = true) (typed : Derivable env.limits sub.goal) :
    Corresponds env src sub := by
  unfold binds at h
  split at h
  next e _ =>
    obtain rfl := of_decide_eq_true h
    exact ⟨⟨rfl, rfl, rfl⟩, e.header.term, e.body.term, e.classifier, e.header.reads,
      e.body.reads, e.formed, rfl, typed⟩
  next => contradiction

/-- BR-1 can supply any sound verifier at these same limits and this exact goal. -/
def verify {env : Environment} {Cert : Type} (ok : env.Valid) (src : Claim)
    (sub : Submission) (checker : CertifyingChecker env.limits Cert) (cert : Cert) : Bool :=
  binds ok src sub && checker.verify sub.goal cert

theorem verify_sound {env : Environment} {Cert : Type} {ok : env.Valid} {src sub}
    {checker : CertifyingChecker env.limits Cert} {cert : Cert}
    (h : verify ok src sub checker cert = true) : Corresponds env src sub := by
  obtain ⟨bound, accepted⟩ := Bool.and_eq_true_iff.mp h
  exact binds_sound bound (checker.sound accepted)

end RzkCore.Source
