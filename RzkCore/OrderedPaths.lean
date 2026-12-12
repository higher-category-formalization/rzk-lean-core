import RzkCore.LockedReplay

/-!
# Ordered use of a specialized path computation

Rzk fbd8b267 and 575d5954, TypeCheck/Decl.hs (bindElims) and
Decl/Data.hs (computeTy). With a path constructor only the ordinary
eliminators are generated. A computation is propositional. In this
fragment its specialized witness must be supplied and checked.

Each use has a local interpretation of the resolved heads. Its proof
trees are closed with respect to named declarations and assumptions,
but can use the indicated ordinary context. No law is added to the
ordinary history as an axiom or a reduction.
-/

namespace RzkCore.FullVerify.Paths

open PathData

variable {L : UniverseLimits}

structure Block where
  signature : Signature
  ascriptions : List Request := []

abbrev Prefix := List Signature

def names (prior : Prefix) := prior.flatMap Signature.names

def separate (prior : Prefix) (xs : List String) : Bool :=
  xs.all fun n => !(names prior).contains n

def install (p : Locked.Prefix L) (prior : Prefix) (b : Block) : Option Prefix :=
  if PathData.verify p.env b.signature b.ascriptions ∧ separate prior b.signature.names then
    some (b.signature :: prior)
  else none

theorem installed {p : Locked.Prefix L} {prior next : Prefix} {b : Block}
    (ok : install p prior b = some next) :
    next = b.signature :: prior ∧ separate prior b.signature.names ∧
    Checked p.env b.signature ∧ (b.ascriptions.map Request.key).Nodup ∧
      ∀ r ∈ b.ascriptions, r.Typed b.signature := by
  unfold install at ok
  split at ok
  · rename_i h
    exact ⟨(Option.some.inj ok).symm, h.2, verify_sound h.1⟩
  · contradiction

structure Use where
  index : Nat
  entry : DeclarationId
  step : PathStep
  ctx : Context
  children : List Proof
  term : Expr
  evidence : Proof

def Use.key (u : Use) : DeclarationId :=
  {u.step.signature.data.source with name := computeName u.step.signature u.step.mode}

def Use.target (u : Use) := u.step.inputs.law u.ctx.cubes

def Use.formation (u : Use) := Proof.node (.pathLaw u.step) u.children

inductive Error where
  | missing | signature | entry | equation | formation | witness
  deriving DecidableEq, Repr

structure Applied (L : UniverseLimits) (prior : Prefix) (u : Use) : Prop where
  resolved : prior[u.index]? = some u.step.signature
  named : u.entry = u.key
  exactEquation : u.step.proposed = equation (generic u.step.signature) u.step.mode
  formed : (checker L).verify (u.step.goal u.ctx) u.formation = true
  inhabited : (checker L).verify (.hasType u.ctx u.term u.target) u.evidence = true

def applyAt (L : UniverseLimits) (prior : Prefix) (u : Use) :
    Except Error (PLift (Applied L prior u)) := do
  match found : prior[u.index]? with
  | none => throw .missing
  | some s =>
    if agree : s = u.step.signature then
      if named : u.entry = u.key then
        if eq : u.step.proposed = equation (generic u.step.signature) u.step.mode then
          if f : (checker L).verify (u.step.goal u.ctx) u.formation then
            if h : (checker L).verify (.hasType u.ctx u.term u.target) u.evidence then
              return ⟨⟨by rw [found, agree], named, eq, f, h⟩⟩
            else throw .witness
          else throw .formation
        else throw .equation
      else throw .entry
    else throw .signature

variable {prior : Prefix} {u : Use}

theorem Applied.reserved (a : Applied L prior u) : u.entry.name ∈ names prior := by
  rw [a.named]
  apply List.mem_flatMap.mpr
  refine ⟨u.step.signature, List.mem_of_getElem? a.resolved, ?_⟩
  unfold Use.key
  cases u.step.mode <;> simp [Signature.names, computeName]

theorem Applied.derivable (a : Applied L prior u) :
    Derivable L (.isType u.ctx u.target .zero) ∧ Derivable L (.hasType u.ctx u.term u.target) :=
  ⟨(checker L).sound a.formed, (checker L).sound a.inhabited⟩

end RzkCore.FullVerify.Paths
