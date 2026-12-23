import NativeYonedaFamilies
import YonedaStaged
/-! Adapter from native mathlib bisimplicial sets to the two-ordinal stage
category used by the independently written nested-Π test. Both directions
on natural maps are explicit. The staged Std module is the exact public
#706 witness (sha256 014e59f6c074e01a2ea19eceaf151e02084920c9f80149b5771bace68025c3f9).
This is a mathematical semantic adapter, not a new rule in a language kernel. -/
open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.SourceTriangle
open scoped Simplicial
namespace NativeYoneda.Staged
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
def toSimplex {n m} (x : Ord n m) : ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom ⟨x.val,fun _ _ h => x.mono _ _ h⟩
def toOrd {n m : SimplexCategory} (x : n ⟶ m) : Ord n.len m.len := ⟨x.toOrderHom,fun _ _ h => x.toOrderHom.monotone h⟩
theorem to_comp {n m k} (g : Ord n m) (f : Ord m k) : toSimplex (comp g f) = toSimplex g ≫ toSimplex f := rfl
abbrev Obj (X : BisimplicialSet.{u}) (t : Test) := (X.obj (op ⦋t.h⦌)).obj (op ⦋t.v⦌)
def pull {i j : Test} (X : BisimplicialSet.{u}) (r : Map i j) (x : Obj X j) : Obj X i :=
  (X.obj (op ⦋i.h⦌)).map (toSimplex r.v).op ((X.map (toSimplex r.h).op).app (op ⦋j.v⦌) x)
theorem pull_id {j} (X : BisimplicialSet.{u}) (x : Obj X j) : pull X (ident j) x = x := by
  change ((X.obj _).map (𝟙 _)) ((X.map (𝟙 _)).app _ x) = _
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]; rfl

theorem pull_comp {i j k} (X : BisimplicialSet.{u}) (q : Map i j) (p : Map j k) (x : Obj X k) :
    pull X q (pull X p x) = pull X (q ≫ᵀ p) x := by
  simp only [pull,seq,to_comp,op_comp,CategoryTheory.Functor.map_comp,NatTrans.comp_app,ConcreteCategory.comp_apply]
  let h := X.map (toSimplex q.h).op
  have e := h.naturality_apply (toSimplex p.v).op ((X.map (toSimplex p.h).op).app _ x)
  change (X.obj _).map _ (h.app _ ((X.obj _).map _ _)) = (X.obj _).map _ ((X.obj _).map _ (h.app _ _))
  rw [e]
abbrev pre (X : BisimplicialSet.{u}) : Pre.{u} where
  obj := Obj X
  pull := pull X
  rid := pull_id X
  rcomp := pull_comp X

def map {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) : Hom (pre X) (pre Y) where
  val := fun {t} x => (f.app (op ⦋t.h⦌)).app (op ⦋t.v⦌) x
  natural := by
    intro i j r x
    change (Y.obj _).map _ ((Y.map _).app _ ((f.app _).app _ x)) =
      (f.app _).app _ ((X.obj _).map _ ((X.map _).app _ x))
    rw [(f.app (op ⦋i.h⦌)).naturality_apply]
    exact congrArg ((Y.obj _).map _ ·) ((ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality _) _) x).symm)

def test (n d : SimplexCategoryᵒᵖ) : Test := ⟨n.unop.len,d.unop.len⟩
def onlyV {n d e : SimplexCategoryᵒᵖ} (r : d ⟶ e) : Map (test n e) (test n d) :=
  ⟨idOrd _,toOrd r.unop⟩
def onlyH {n m d : SimplexCategoryᵒᵖ} (r : n ⟶ m) : Map (test m d) (test n d) :=
  ⟨toOrd r.unop,idOrd _⟩
theorem from_to {n m : SimplexCategory} (g : n ⟶ m) : toSimplex (toOrd g) = g := by
  unfold toSimplex toOrd SimplexCategory.mkHom
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext; funext i
  rw [SimplexCategory.Hom.toOrderHom_mk]; rfl
theorem to_id (n : ℕ) : toSimplex (idOrd n) = 𝟙 ⦋n⦌ := rfl
theorem pull_V {n d e : SimplexCategoryᵒᵖ} (X : BisimplicialSet.{u}) (r : d ⟶ e)
    (x : (X.obj n).obj d) : pull X (onlyV (n:=n) r) x = (X.obj n).map r x := by
  simp only [pull,onlyV,from_to,to_id,op_id]
  change (X.obj n).map r ((X.map (𝟙 n)).app d x) = _
  rw [X.map_id]; rfl
theorem pull_H {n m d : SimplexCategoryᵒᵖ} (X : BisimplicialSet.{u}) (r : n ⟶ m)
    (x : (X.obj n).obj d) : pull X (onlyH (d:=d) r) x = (X.map r).app d x := by
  simp only [pull,onlyH,from_to,to_id,op_id]
  change (X.obj m).map (𝟙 d) ((X.map r).app d x) = _
  rw [(X.obj m).map_id]; rfl
def nativeMap {X Y : BisimplicialSet.{u}} (g : Hom (pre X) (pre Y)) : X ⟶ Y where
  app n := {
    app d := ↾fun x => g.val (J:=test n d) x
    naturality := by
      intro d e θ
      apply ConcreteCategory.hom_ext; intro x
      have h := g.natural (onlyV (n:=n) θ) x
      change pull Y _ _ = g.val (pull X _ _) at h
      change g.val (J:=test n e) ((X.obj n).map θ x) = (Y.obj n).map θ (g.val (J:=test n d) x)
      simpa only [pull_V] using h.symm }
  naturality := by
    intro n m θ
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    have h := g.natural (onlyH (d:=d) θ) x
    change pull Y _ _ = g.val (pull X _ _) at h
    change g.val (J:=test m d) ((X.map θ).app d x) = (Y.map θ).app d (g.val (J:=test n d) x)
    simpa only [pull_H] using h.symm
def homEquiv (X Y : BisimplicialSet.{u}) : (X ⟶ Y) ≃ Hom (pre X) (pre Y) where
  toFun := map
  invFun := nativeMap
  left_inv _ := rfl
  right_inv _ := rfl
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.pull_comp
#print axioms NativeYoneda.Staged.homEquiv
