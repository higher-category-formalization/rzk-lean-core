import RzkCore.SourceCorrespondence
import RzkCore.Certificate

/-!
A checked prefix and an independently constructed application derivation.
Adapted from the source witness on Hub #557 (Astra, comment 7630044290).
-/

namespace RzkCore.Source.Examples

def exLimits : UniverseLimits := ⟨1, fun i => [0][i]?.getD 0, 3⟩
def exOne := Level.succ .zero
def exCtx : Context := ⟨[], [], [(.id,.var 0),(.id,.univ .zero),
    (.id,.pi (.univ exOne) (.pi (.var 0) (.var 1)))]⟩
def exNames := ["p","P","F"]
def exGoal := Judgment.hasType exCtx (.app (.app (.var 2) (.var 1)) (.var 0)) (.var 1)

private def baseCtx : Context := ⟨[], [], []⟩
private def fTy : Expr := .pi (.univ exOne) (.pi (.var 0) (.var 1))
private theorem sampleContext : Derivable exLimits (.isContext exCtx) := by
  have empty : Derivable exLimits (.isContext baseCtx) := .boundedContext rfl .nil
  have two : exLimits.Allows (.succ exOne) := ⟨by trivial, by decide⟩
  have one : exLimits.Allows exOne := ⟨by trivial, by decide⟩
  have z : exLimits.Allows .zero := ⟨by trivial, by decide⟩
  have dom := empty.univForm two
  let X := baseCtx.withTerm (.univ exOne)
  have cx : Derivable exLimits (.isContext X) := .extendContext empty dom rfl
  have xt : Derivable exLimits (.isType X (.var 0) exOne) :=
    .typeOfMember (.var (A := .univ exOne) cx rfl) one
  have cxx := Derivable.extendContext cx xt rfl
  have yt : Derivable exLimits (.isType (X.withTerm (.var 0)) (.var 1) exOne) :=
    .typeOfMember (.var (A := .univ exOne) cxx rfl) one
  have inner := Derivable.piForm xt yt ⟨⟨one.1, one.1⟩, by decide⟩
  have cf := Derivable.extendContext empty
    (Derivable.piForm dom inner ⟨⟨two.1, one.1, one.1⟩, by decide⟩) rfl
  have cp := Derivable.extendContext cf (cf.univForm (l := .zero) one) rfl
  exact .extendContext cp (.typeOfMember (.var (A := .univ .zero) (i := 0) cp rfl) z) rfl

private def aliasId : DeclarationId := ⟨"example", "verified-prefix", "exports", [], "alias"⟩

private def aliasRow : Entry := ⟨aliasId, .var 2, fTy⟩
private def typeRow : Entry := ⟨{ aliasId with name := "Ty" }, .var 1, .univ .zero⟩
private def env : Environment := ⟨exCtx, exNames, [aliasRow, typeRow], [0], 3⟩

private theorem ok : env.Valid where
  context := sampleContext
  aligned := rfl
  unique := by decide
  checked row mem := by
    simp only [env, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .var (A := fTy) (i := 2) sampleContext rfl
    · exact .var (A := .univ .zero) (i := 1) sampleContext rfl

private def root : DeclarationId := ⟨"example", "verified-prefix", "client", [], "apply"⟩
private def src : Claim := ⟨root, .imported typeRow.id,
  .app (.app (.imported aliasId) (.localName "P")) (.localName "p")⟩
private def sub : Submission := ⟨env, src, env.key root,
  [env.reference typeRow], [env.reference aliasRow], exGoal⟩

-- F : (X : U₁) → X → X, P : U₀, p : P ⊢ F P p : P
private theorem checked : Derivable env.limits exGoal := by
  have f : Derivable exLimits (.hasType exCtx (.var 2) fTy) :=
    .var (A := fTy) sampleContext rfl
  have P : Derivable exLimits (.hasType exCtx (.var 1) (.univ .zero)) :=
    .var (A := .univ .zero) sampleContext rfl
  have p : Derivable exLimits (.hasType exCtx (.var 0) (.var 1)) :=
    .var (A := .var 0) sampleContext rfl
  have lifted := Derivable.memberLift (j := exOne) P ⟨by trivial, by decide⟩ (by decide)
  have fp : Derivable exLimits (.hasType exCtx (.app (.var 2) (.var 1)) (.pi (.var 1) (.var 2))) :=
    .piApp f lifted
  exact Derivable.piApp fp p

/-- A single certified goal for testing binding, independent of elaboration. -/
private def checker : CertifyingChecker env.limits Unit where
  verify j _ := decide (j = exGoal)
  sound h := (of_decide_eq_true h).symm ▸ checked

private def replay (s : Claim) (proposal : Submission) := verify ok s proposal checker ()

example : checker.verify sub.goal () = true := by rfl
example : replay src sub = true := by rfl
theorem applicationCorresponds : Corresponds env src sub :=
  verify_sound (checker := checker) (cert := ()) (ok := ok) (by rfl)

-- All mutations retain the same valid core certificate.
example : replay { src with header := .localName "p" } sub = false := by rfl
example : replay { src with header := .localName "P" } sub = false := by rfl
example : replay { src with id := { root with revision := "other" } } sub = false := by rfl
example : replay src { sub with key := { sub.key with levelValues := [1] } } = false := by rfl
example : replay src { sub with key := { sub.key with height := 4 } } = false := by rfl
example : replay src { sub with headerUses := [] } = false := by rfl
example : replay src { sub with bodyUses := [env.reference typeRow] } = false := by rfl
example : replay src { sub with bodyUses := [{ env.reference aliasRow with
    kind := .function .cube .term }] } = false := by rfl
example : replay src { sub with environment := { env with prior :=
    [{ aliasRow with id := { aliasId with revision := "other" } }, typeRow] } } = false := by rfl
example : replay src { sub with goal := .hasType exCtx (.var 0) (.var 1) } = false := by rfl

-- An executable bounded certificate, including the genuine plain : U₁ import.
private def plain : Entry := ⟨{ aliasId with name := "plain" }, .univ .zero, .univ exOne⟩
private def small : Environment :=
  ⟨baseCtx.withTerm (.univ .zero), ["P"], [plain], [0], 3⟩

private theorem smallOK : small.Valid := by
  have empty : Derivable exLimits (.isContext baseCtx) := .boundedContext rfl .nil
  have one : exLimits.Allows exOne := ⟨by trivial, by decide⟩
  have ctx := Derivable.extendContext empty (empty.univForm (l := .zero) one) rfl
  refine ⟨ctx, rfl, by decide, ?_⟩
  intro row h
  have eq : row = plain := List.mem_singleton.mp h
  subst row
  exact .memberOfType (ctx.univForm (l := .zero) one)

private def decl : Claim := ⟨root, .imported plain.id, .localName "P"⟩
private def submitted : Submission := ⟨small, decl, small.key root, [small.reference plain], [],
  .hasType small.ctx (.var 0) (.univ .zero)⟩
private def cert := BoundedCertificate.variable small.ctx 0 (.univ .zero)
private def run (s : Submission) :=
  verify smallOK decl s (boundedCertifyingChecker small.limits) cert

example : (boundedCertifyingChecker small.limits).verify submitted.goal cert = true := by rfl
example : run submitted = true := by rfl
example : run { submitted with headerUses := [{ small.reference plain with
    kind := .function .cube .term }] } = false := by rfl
example : run { submitted with key := { submitted.key with levelValues := [1] } } = false := by rfl
example : run { submitted with key := small.key aliasId } = false := by rfl
example : run { submitted with headerUses := [] } = false := by rfl
example : run { submitted with source := { decl with header := .localName "P" } } = false := by rfl

#print axioms lookup_sound
#print axioms Reads.unique
#print axioms binds_sound
#print axioms verify_sound
#print axioms applicationCorresponds

end RzkCore.Source.Examples
