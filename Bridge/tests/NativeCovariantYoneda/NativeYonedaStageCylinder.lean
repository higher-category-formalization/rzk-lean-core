import NativeYonedaStageRealization
open CategoryTheory Opposite MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.SourceTriangle HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X T : BisimplicialSet.{u}}
def unit (j : Test) : Obj vertexObject.{u} j :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
theorem unit_unique {j} (x : Obj vertexObject.{u} j) : x = unit j := by
  apply SSet.stdSimplex.objEquiv.injective
  exact by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact @Subsingleton.elim (Fin 1) inferInstance _ _
def point (f : vertexObject ⟶ X) : Point (pre X) where
  val j := (map f).val (J:=j) (unit j)
  natural r := ((map f).natural r _).trans (congrArg (fun x => (map f).val x) (unit_unique _))
abbrev vert (X : BisimplicialSet.{u}) (a : Vertex X) := point ((vertexMapEquiv X).symm a)
theorem const_read (a : Vertex X) (j : Test) (t : Obj T j) :
    (map (constantMap X a T)).val t = (vert X a).val j := by
  rw [as_vertex]
  apply congrArg (fun x => (map ((vertexMapEquiv X).symm a)).val (J:=j) x)
  apply unit_unique

def decode {j : Test} (w : Obj Pointed.Ambient.J.{u} j) : HCF.Components.I.obj j :=
  toOrd (SSet.stdSimplex.objEquiv w)
def encode {j : Test} (w : HCF.Components.I.obj j) : Obj Pointed.Ambient.J.{u} j :=
  SSet.stdSimplex.objEquiv.symm (toSimplex w)
theorem dec_enc {j : Test} (w : HCF.Components.I.obj j) : decode (j:=j) (encode w : Obj Pointed.Ambient.J.{u} j) = w := by
  change toOrd (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (toSimplex w))) = w
  rw [Equiv.apply_symm_apply]; cases w; rfl
theorem enc_dec {j : Test} (w : Obj Pointed.Ambient.J.{u} j) : encode (j:=j) (decode w) = w := by
  apply SSet.stdSimplex.objEquiv.injective
  change SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm _) = _
  rw [Equiv.apply_symm_apply,decode,from_to]
theorem dec_pull {i j : Test} (r : Map i j) (w : Obj Pointed.Ambient.J.{u} j) :
    decode (j:=i) (pull _ r w) = HCF.Components.I.pull r (decode w) := by
  apply HCF.SourceTriangle.Ord.ext; rfl
theorem enc_pull {i j : Test} (r : Map i j) (w : HCF.Components.I.obj j) :
    pull (Pointed.Ambient.J.{u}) r (encode w) = encode (HCF.Components.I.pull r w) := by
  rw [← enc_dec (pull _ r (encode w)),dec_pull,dec_enc]
theorem enc_entry (b : Bool) (j : Test) (t : Obj T j) :
    (map (entry T (if b then 1 else 0))).val t = (encode (endpt b j),t) := by cases b <;> rfl

variable (a : Vertex X)
abbrev StageArr := HCF.YonPi.family (vert X a)
abbrev RawCyl (T : BisimplicialSet.{u}) :=
  {g : Pointed.Ambient.J ⊗ T ⟶ X // entry T 0 ≫ g = constantMap X a T}

def rawRead {T : BisimplicialSet.{u}} (g : RawCyl a T) : Hom (pre T) (StageArr a) where
  val {j} t := {
    run r i := (map g.val).val (encode i,pull T r t)
    reindex q r i := by
      change pull X q ((map g.val).val (encode i,pull T r t)) = _
      rw [← show (pre X).pull q ((map g.val).val (encode i,pull T r t)) =
        pull X q ((map g.val).val (encode i,pull T r t)) from rfl,(map g.val).natural]
      change (map g.val).val (pull _ q (encode i),pull T q (pull T r t)) = _
      rw [enc_pull,pull_comp]
    start r := by
      rw [← enc_entry false _ (pull T r t)]
      have h := congrArg (fun f => (map f).val (pull T r t)) g.property
      exact h.trans (const_read a _ _) }
  natural r t := by
    apply HCF.YonPi.Arrow.ext; funext m p i
    change (map g.val).val (_,pull T (p ≫ᵀ r) t) = (map g.val).val (_,pull T p (pull T r t))
    rw [pull_comp]

def rawWrite (s : Hom (pre T) (StageArr a)) : RawCyl a T := by
  let z : Hom (pre (Pointed.Ambient.J ⊗ T)) (pre X) := {
    val := fun {j} it => (s.val (J:=j) it.2).run (ident j) (decode it.1)
    natural := by
      intro k j r it
      change pull X r ((s.val it.2).run (ident j) (decode it.1)) = _
      rw [← show (pre X).pull r ((s.val it.2).run (ident j) (decode it.1)) =
        pull X r ((s.val it.2).run (ident j) (decode it.1)) from rfl,(s.val it.2).reindex]
      change (s.val it.2).run r (HCF.Components.I.pull r (decode it.1)) =
        (s.val (pull T r it.2)).run (ident k) (decode (pull _ r it.1))
      rw [dec_pull]
      exact congrArg (fun w : (StageArr a).obj k => w.run (ident k) _) (s.natural r it.2) }
  refine ⟨nativeMap z,?_⟩
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  let j := test n d
  change (s.val (J:=j) x).run (ident j) (decode (encode (endpt false j))) = (map (constantMap X a T)).val (J:=j) x
  rw [dec_enc,const_read]; exact (s.val x).start (ident j)

theorem write_read (g : RawCyl a T) : rawWrite a (rawRead a g) = g := by
  apply Subtype.ext; apply NatTrans.ext; funext n; apply NatTrans.ext; funext d
  apply ConcreteCategory.hom_ext; rintro ⟨i,t⟩
  let j := test n d
  change (map g.val).val (J:=j) (encode (decode i),pull T (ident j) t) = (map g.val).val (J:=j) (i,t)
  rw [enc_dec,pull_id]

theorem hom_ext {A B : Pre.{u}} {f g : Hom A B} (h : ∀ (j : Test) (x : A.obj j), f.val x = g.val x) : f = g := by
  cases f with | mk f fn =>
    cases g with | mk g gn =>
      have e : @f = @g := by funext j x; exact h j x
      cases e; rfl

theorem read_write (s : Hom (pre T) (StageArr a)) : rawRead a (rawWrite a s) = s := by
  apply hom_ext; intro j t; apply HCF.YonPi.Arrow.ext; funext k r i
  change (s.val (J:=k) (pull T r t)).run (ident k) (decode (encode i)) = (s.val (J:=j) t).run r i
  rw [dec_enc]
  exact congrArg (fun w : (StageArr a).obj k => w.run (ident k) i) (s.natural r t).symm

def cylinderEquiv : Hom (pre T) (StageArr a) ≃ RawCyl a T :=
  ⟨rawWrite a,rawRead a,read_write a,write_read a⟩
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.cylinderEquiv
