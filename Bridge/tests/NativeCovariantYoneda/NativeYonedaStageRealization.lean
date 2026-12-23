import NativeYonedaStages
/-! Every staged presheaf on the pair of simplex ordinals gives a genuine
bisimplicial set. Conversion back (on the same tests) is an isomorphism
with identity functions in both directions, not an assumption of density. -/
open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.SourceTriangle
open scoped Simplicial
namespace NativeYoneda.Staged
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (A : Pre.{u})
def realize : BisimplicialSet.{u} where
  obj n := {
    obj d := A.obj (test n d)
    map r := ↾fun x => A.pull (onlyV (n:=n) r) x
    map_id := by
      intro d; apply ConcreteCategory.hom_ext; intro x; exact A.rid x
    map_comp := by
      intro d e k p q; apply ConcreteCategory.hom_ext; intro x
      exact (A.rcomp (onlyV q) (onlyV p) x).symm }
  map {n m} p := {
    app d := ↾fun x => A.pull (onlyH (d:=d) p) x
    naturality := by
      intro d e q; apply ConcreteCategory.hom_ext; intro x
      change A.pull (onlyH p) (A.pull (onlyV q) x) = A.pull (onlyV q) (A.pull (onlyH p) x)
      rw [A.rcomp,A.rcomp]; rfl }
  map_id := by
    intro n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact A.rid x
  map_comp := by
    intro n m l p q; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact (A.rcomp (onlyH q) (onlyH p) x).symm
theorem recover_pull {i j : Test} (r : Map i j) (x : A.obj j) :
    pull (realize A) r x = A.pull r x := by
  change A.pull (onlyV (n:=op ⦋i.h⦌) (toSimplex r.v).op)
      (A.pull (onlyH (d:=op ⦋j.v⦌) (toSimplex r.h).op) x) = _
  rw [A.rcomp]; rfl

def recover : Hom (pre (realize A)) A := ⟨fun x => x, fun r x => (recover_pull A r x).symm⟩
def embed : Hom A (pre (realize A)) := ⟨fun x => x, fun r x => recover_pull A r x⟩

def homId (A : Pre.{u}) : Hom A A := ⟨fun x => x, fun _ _ => rfl⟩
def homComp {A B C : Pre.{u}} (f : Hom A B) (g : Hom B C) : Hom A C :=
  ⟨fun x => g.val (f.val x),fun r x => by rw [g.natural,f.natural]⟩
theorem rec_embed : homComp (recover A) (embed A) = homId _ := rfl
theorem embed_rec : homComp (embed A) (recover A) = homId _ := rfl
def realizeHom {A B : Pre.{u}} (f : Hom A B) : realize A ⟶ realize B :=
  nativeMap (homComp (recover A) (homComp f (embed B)))
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.recover_pull
#print axioms NativeYoneda.Staged.realizeHom
