import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace BinderHistoryTests

private def Γ : Context := ⟨[], [], []⟩
private def T := Expr.unitType
private def t := Expr.unit
private def F := Expr.pi T T
private def f := Expr.lam T (.var 0)
private def base := Proof.node (.core .base)
private def form := Proof.node .unitType [base]
private def ext := Proof.node (.core (.extend T .zero)) [base, form]
private def fn := Proof.node (.core (.lam T T (.var 0) .zero .zero))
  [form, .node .unitType [ext], .node (.core (.var 0 T)) [ext]]
private def site : Patterns.Span := ⟨0, 1⟩
private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"local", "binder", "tests/patterns/positive.rzk", [], n⟩, [],
   ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩

-- f (g (f x)) uses the same bound function twice. The scrutinee is
-- checked once. The two separate resolved body inputs each count once.
private def subject := decl "f" (.hasType Γ f F)
private def outer := decl "g" (.hasType Γ f F)
private def arg := decl "x" (.hasType Γ t T)
private def body := BinderBody.app (.bound "local")
  (.app (.given f F) (.app (.bound "local") (.given t T)))
private def request := BinderStep.mk f F (.bind site "local") body
private def image := Expr.app f (.app f (.app f t))
private def tree (cs : List Proof) := Proof.node (.binder request) cs
private def kids := [ref subject, ref outer, ref arg]
private def earlier := [submit subject fn, submit outer fn, submit arg (.node .unit [base])]
private def used := [useOf subject, useOf outer, useOf arg]
private def reports (j : Judgment) (p : Proof) :=
  (run [] (earlier ++ [submit (decl "consumer" j) p])).bind fun ds =>
    ds.head?.map fun d => (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)
private def result := Judgment.hasType Γ image T

#guard reports result (tree kids) = some (used, [])
#guard reports (.convTerm Γ image image T) (.node (.convTerm image T) [tree kids]) =
  some ([], used)
#guard (reports result (tree [ref subject, ref arg, ref outer])).isNone
#guard (reports result (tree [ref subject, ref outer, ref subject, ref arg])).isNone
#guard (reports result (tree [ref subject, ref outer])).isNone

-- Ignoring the whole scrutinee must still charge it to the ledger.
private def unused := Rule.binder ⟨f, F, .bind site "_", .given t T⟩
#guard reports (.hasType Γ t T) (.node unused [ref subject, ref arg]) =
  some ([useOf subject, useOf arg], [])
#guard (reports (.hasType Γ t T) (.node unused [ref arg])).isNone

end BinderHistoryTests
