import Std
namespace HCF.SourceTriangle
/-- Simplices of the standard n-simplex in degree m: weakly increasing ordinal maps. -/
@[ext] structure Ord (m n : Nat) where
  val : Fin (m+1) → Fin (n+1)
  mono : ∀ i j, i.val ≤ j.val → (val i).val ≤ (val j).val
def idOrd (n : Nat) : Ord n n := ⟨id,fun _ _ h => h⟩
def comp (a : Ord m n) (b : Ord n k) : Ord m k := ⟨b.val ∘ a.val,fun i j h => b.mono _ _ (a.mono i j h)⟩
def const (p : Fin (n+1)) : Ord m n := ⟨fun _ => p,fun _ _ _ => Nat.le_refl _⟩
end HCF.SourceTriangle
namespace HCF.Components
open HCF.SourceTriangle
structure Test where
  h : Nat
  v : Nat
structure Map (K J : Test) where
  h : Ord K.h J.h
  v : Ord K.v J.v
def ident (J : Test) : Map J J := ⟨idOrd _,idOrd _⟩
def seq (q : Map L K) (p : Map K J) : Map L J := ⟨comp q.h p.h,comp q.v p.v⟩
infixl:80 " ≫ᵀ " => seq
@[simp] theorem i_seq (p : Map K J) : ident _ ≫ᵀ p = p := rfl
@[simp] theorem seq_i (p : Map K J) : p ≫ᵀ ident _ = p := rfl
universe u v w
structure Pre where
  obj : Test → Type u
  pull {K J : Test} : Map K J → obj J → obj K
  rid (z : obj J) : pull (ident J) z = z
  rcomp (q : Map L K) (p : Map K J) (z : obj J) : pull q (pull p z) = pull (q ≫ᵀ p) z
def I : Pre where
  obj J := Ord J.h 1
  pull p i := comp p.h i
  rid _ := rfl
  rcomp _ _ _ := rfl
def endpt (b : Bool) (J : Test) : I.obj J := const (if b then 1 else 0)
universe l
def product (T : Pre.{u}) (V : Pre.{l}) : Pre where
  obj J := T.obj J × V.obj J
  pull p tv := (T.pull p tv.1,V.pull p tv.2)
  rid tv := Prod.ext (T.rid tv.1) (V.rid tv.2)
  rcomp q p tv := Prod.ext (T.rcomp q p tv.1) (V.rcomp q p tv.2)
structure Point (V : Pre.{l}) where
  val (J : Test) : V.obj J
  natural (p : Map K J) : V.pull p (val J) = val K
end HCF.Components
namespace HCF.Components.Slice
open HCF.Components
universe u
structure Hom (A B : Pre.{u}) where
  val {J} : A.obj J → B.obj J
  natural (p : Map K J) (a : A.obj J) : B.pull p (val a) = val (A.pull p a)
end HCF.Components.Slice

namespace HCF.YonPi
open HCF.Components HCF.Components.Slice
universe u
variable {T B U E : Pre.{u}} (d : Hom U B) (e : Hom E B)
/-- Sections of (z:B) → (w:U_z) → E_z at a generalized parameter.
The domain of the second application can be smaller than that of the first. -/
@[ext] structure Nested where
  app {J K L} (t:T.obj J) (p:Map K J) (z:B.obj K) (q:Map L K) (w:U.obj L)
    (h:d.val w = B.pull q z) : E.obj L
  over (t:T.obj J) (p:Map K J) (z:B.obj K) (q:Map L K) (w:U.obj L) (h:d.val w = B.pull q z) : e.val (app t p z q w h) = d.val w
  inside (s:Map M L) (t:T.obj J) (p:Map K J) (z:B.obj K) (q:Map L K) (w:U.obj L) (h)
    (h' : d.val (U.pull s w) = B.pull (s ≫ᵀ q) z) :
    E.pull s (app t p z q w h) = app t p z (s ≫ᵀ q) (U.pull s w) h'
  middle (t:T.obj J) (p:Map K J) (z:B.obj K) (r:Map L K) (q:Map M L) (w:U.obj M)
    (h : d.val w = B.pull q (B.pull r z)) (h' : d.val w = B.pull (q ≫ᵀ r) z) :
    app t (r ≫ᵀ p) (B.pull r z) q w h = app t p z (q ≫ᵀ r) w h'
  outside (r:Map J' J) (t:T.obj J) (p:Map K J') (z:B.obj K) (q:Map L K) (w:U.obj L) (h) :
    app (T.pull r t) p z q w h = app t (p ≫ᵀ r) z q w h
@[ext] structure Sect where
  val {J} (t:T.obj J) (w:U.obj J) : E.obj J
  over (t:T.obj J) (w:U.obj J) : e.val (val t w) = d.val w
  natural (q:Map K J) (t:T.obj J) (w:U.obj J) : E.pull q (val t w) = val (T.pull q t) (U.pull q w)
variable {d e}
def pack (s : Sect (T:=T) d e) : Nested (T:=T) d e where
  app t p _ q w _ := s.val (T.pull (q ≫ᵀ p) t) w
  over _ _ _ _ w _ := s.over _ w
  inside r t p z q w _ _ := by rw [s.natural,T.rcomp]; rfl
  middle _ _ _ _ _ _ _ _ := rfl
  outside r t p _ q w _ := congrArg (fun v => s.val v w) (T.rcomp (q ≫ᵀ p) r t)
def value (P : Nested (T:=T) d e) (t:T.obj J) (w:U.obj J) :=
  P.app t (ident _) (d.val w) (ident _) w (B.rid _).symm
theorem at_fresh (P : Nested (T:=T) d e) (t:T.obj J) (p:Map K J) (z:B.obj K) (q:Map L K)
    (w:U.obj L) (h:d.val w = B.pull q z) :
    value P (T.pull (q ≫ᵀ p) t) w = P.app t p z q w h := by
  unfold value
  rw [P.outside]
  have n := P.middle t p z q (ident _) w (h.trans (B.rid _).symm) h
  simpa only [i_seq,h] using n
def unpack (P : Nested (T:=T) d e) : Sect (T:=T) d e where
  val := value P
  over t w := P.over _ _ _ _ _ _
  natural q t w := by
    have hw : d.val (U.pull q w) = B.pull q (d.val w) := (d.natural q w).symm
    have hh := P.inside q t (ident _) (d.val w) (ident _) w (B.rid _).symm hw
    exact hh.trans (at_fresh P t (ident _) (d.val w) q (U.pull q w) hw).symm
theorem unpack_pack (s : Sect (T:=T) d e) : unpack (pack s) = s := by
  apply Sect.ext; funext J t w; exact congrArg (fun v => s.val v w) (T.rid t)
theorem pack_unpack (P : Nested (T:=T) d e) : pack (unpack P) = P := by
  apply Nested.ext; funext J K L t p z q w h; exact at_fresh P t p z q w h
#print axioms pack_unpack
end HCF.YonPi

namespace HCF.YonPi
open HCF.Components HCF.Components.Slice HCF.SourceTriangle
universe u
variable {B T E : Pre.{u}} (a : Point B)
/-- A generalized directed interval with fixed *initial* face. -/
@[ext] structure Arrow (J : Test) where
  run {K} (p:Map K J) (i:I.obj K) : B.obj K
  reindex (q:Map L K) (p:Map K J) (i:I.obj K) :
    B.pull q (run p i) = run (q ≫ᵀ p) (I.pull q i)
  start (p:Map K J) : run p (endpt false _) = a.val K
def family : Pre.{u} where
  obj := Arrow a
  pull p v := ⟨fun q => v.run (q ≫ᵀ p),fun q r i => v.reindex q (r ≫ᵀ p) i,fun q => v.start (q ≫ᵀ p)⟩
  rid _ := rfl
  rcomp _ _ _ := rfl
def target : Hom (family a) B where
  val v := v.run (ident _) (endpt true _)
  natural p v := by
    exact v.reindex p (ident _) (endpt true _)
def mark : Point (family a) where
  val _ := ⟨fun {K} _ _ => a.val K,fun q _ _ => a.natural q,fun _ => rfl⟩
  natural _ := rfl
/-- The two original boundary equations in the interpretation of hom(a,z). -/
@[ext] structure Ordered (J : Test) (z : B.obj J) where
  run {K} (p:Map K J) (i:I.obj K) : B.obj K
  reindex (q:Map L K) (p:Map K J) (i:I.obj K) :
    B.pull q (run p i) = run (q ≫ᵀ p) (I.pull q i)
  start (p:Map K J) : run p (endpt false _) = a.val K
  finish (p:Map K J) : run p (endpt true _) = B.pull p z
def extend {z:B.obj J} (q:Ordered a J z) : Arrow a J := ⟨q.run,q.reindex,q.start⟩
theorem extend_target {z:B.obj J} (q:Ordered a J z) : (target a).val (extend a q) = z :=
  (q.finish (ident J)).trans (B.rid z)
def restrict {z:B.obj J} (v:Arrow a J) (h:(target a).val v=z) : Ordered a J z where
  run := v.run
  reindex := v.reindex
  start := v.start
  finish p := ((target a).natural p v).symm.trans (congrArg (B.pull p) h)
theorem restrict_extend {z:B.obj J} (q:Ordered a J z) :
    restrict a (extend a q) (extend_target a q) = q := rfl
theorem extend_restrict {z:B.obj J} (q:Arrow a J) (h:(target a).val q=z) :
    extend a (restrict a q h) = q := rfl
def reflHom (J : Test) : Ordered a J (a.val J) :=
  restrict a ((mark a).val J) rfl
variable (e : Hom E B)
/-- Evaluate the actual two-stage dependent function on the source ordered interval. -/
def apply2 (P:Nested (T:=T) (target a) e) (t:T.obj J) (p:Map K J) (z:B.obj K) (q:Map L K)
    (f:Ordered a L (B.pull q z)) : E.obj L :=
  P.app t p z q (extend a f) (extend_target a f)
theorem apply2_over (P:Nested (T:=T) (target a) e) (t:T.obj J) (p:Map K J) (z:B.obj K) (q:Map L K)
    (f:Ordered a L (B.pull q z)) : e.val (apply2 a e P t p z q f) = B.pull q z :=
  (P.over t p z q (extend a f) (extend_target a f)).trans (extend_target a f)
theorem slice_on_original (P:Nested (T:=T) (target a) e) (t:T.obj J) (p:Map K J) (z:B.obj K) (q:Map L K)
    (f:Ordered a L (B.pull q z)) :
    apply2 a e P t p z q f = (unpack P).val (T.pull (q ≫ᵀ p) t) (extend a f) :=
  (at_fresh P t p z q (extend a f) (extend_target a f)).symm
def evalId (P:Nested (T:=T) (target a) e) (t:T.obj J) : E.obj J :=
  P.app t (ident _) (a.val J) (ident _) ((mark a).val J) (B.rid _).symm
theorem eval_original_id (P:Nested (T:=T) (target a) e) (t:T.obj J) :
    evalId a e P t = (unpack P).val t (extend a (reflHom a J)) := rfl
theorem eval_param (P:Nested (T:=T) (target a) e) (t:T.obj J) (p:Map K J) :
    E.pull p (evalId a e P t) = evalId a e P (T.pull p t) := (unpack P).natural p t ((mark a).val J)
/-- The literal second argument, with both source faces after the identity substitution. -/
def sourceId (J : Test) : Ordered a J (B.pull (ident J) (a.val J)) :=
  restrict a ((mark a).val J) (B.rid _).symm
theorem original_expression (P : Nested (T:=T) (target a) e) (t : T.obj J) :
    apply2 a e P t (ident J) (a.val J) (ident J) (sourceId a J) = evalId a e P t := rfl
#print axioms slice_on_original
#print axioms eval_param
end HCF.YonPi

namespace HCF.YonPi
open HCF.Components HCF.Components.Slice
universe u
variable {T B U E : Pre.{u}} (d : Hom U B) (e : Hom E B)
abbrev SliceMaps := {m : Hom (product T U) E // ∀ J (t:T.obj J) (w:U.obj J),
  e.val (m.val (t,w)) = d.val w}
variable {d e}
def sectToMap (s : Sect (T:=T) d e) : SliceMaps (T:=T) d e :=
  ⟨⟨fun x => s.val x.1 x.2,fun q x => s.natural q x.1 x.2⟩,fun _ => s.over⟩
def mapToSect (m : SliceMaps (T:=T) d e) : Sect (T:=T) d e :=
  ⟨fun t w => m.val.val (t,w),fun t w => m.property _ t w,fun q t w => m.val.natural q (t,w)⟩
theorem map_sect (m : SliceMaps (T:=T) d e) : sectToMap (mapToSect m) = m := rfl
theorem sect_map (s : Sect (T:=T) d e) : mapToSect (sectToMap s) = s := rfl
theorem roundtrip_source (P : Nested (T:=T) d e) :
    pack (mapToSect (sectToMap (unpack P)))=P := pack_unpack P
theorem roundtrip_slice (m : SliceMaps (T:=T) d e) :
    sectToMap (unpack (pack (mapToSect m)))=m := by rw [unpack_pack,map_sect]
def deeper (a : Point B) (z : B.obj K) (q : Map L K) (f : Ordered a L (B.pull q z)) (r : Map M L) :
    Ordered a M (B.pull (r ≫ᵀ q) z) where
  run p := f.run (p ≫ᵀ r)
  reindex t p i := f.reindex t (p ≫ᵀ r) i
  start p := f.start (p ≫ᵀ r)
  finish p := (f.finish (p ≫ᵀ r)).trans ((B.rcomp (p ≫ᵀ r) q z).trans (B.rcomp p (r ≫ᵀ q) z).symm)
/-- The mathematical value of the *partially* applied term φ z.
Its domain is the ordered extension type at each new restriction q. -/
@[ext] structure Tail (a : Point B) (e : Hom E B) (z : B.obj K) where
  call {L} (q:Map L K) (f:Ordered a L (B.pull q z)) : E.obj L
  base {L} (q:Map L K) (f:Ordered a L (B.pull q z)) : e.val (call q f)=B.pull q z
  natural (q:Map L K) (f:Ordered a L (B.pull q z)) (r:Map M L) :
    E.pull r (call q f) = call (r ≫ᵀ q) (deeper a z q f r)
def firstApply (a : Point B) (P:Nested (T:=T) (target a) e) (t:T.obj J) (p:Map K J)
    (z:B.obj K) : Tail a e z :=
  ⟨fun q f => apply2 a e P t p z q f,fun q f => apply2_over a e P t p z q f,
    fun q f r => P.inside r t p z q (extend a f) (extend_target a f) (extend_target a (deeper a z q f r))⟩
def evid (a : Point B) (P:Nested (T:=T) (target a) e) (t:T.obj J) : E.obj J :=
  (firstApply a P t (ident J) (a.val J)).call (ident J) (sourceId a J)
theorem source_to_restrict (a : Point B) (P:Nested (T:=T) (target a) e) (t:T.obj J) :
    evid a P t = (sectToMap (unpack P)).val.val (t,(mark a).val J) := rfl
theorem eval_generalized (a : Point B) (P:Nested (T:=T) (target a) e) (t:T.obj J) (p:Map K J) :
   E.pull p (evid a P t) = evid a P (T.pull p t) := eval_param a e P t p
#print axioms roundtrip_source
#print axioms roundtrip_slice
#print axioms source_to_restrict
end HCF.YonPi

namespace HCF.YonPi.Nondescending
open HCF.SourceTriangle HCF.Components HCF.Components.Slice HCF.YonPi
def J : Test := ⟨1,0⟩
def V : Test := ⟨0,0⟩
def a : Point I := ⟨fun _ => const 1,fun _ => rfl⟩
def z : I.obj J := idOrd 1
def vertex (i : Fin 2) : Map V J := ⟨const i,idOrd _⟩
def collapse : Map J J := ⟨const 0,idOrd _⟩
def fresh : Ordered a V (I.pull (vertex 1) z) := reflHom a V
/-- There is an input after changing the *second* argument's stage but none before. -/
theorem no_old : ¬ Nonempty (Ordered a J z) := by
  rintro ⟨w⟩
  let q : I.obj J := w.run collapse (idOrd 1)
  have left : q.val 0 = (1:Fin 2) := by
    have h := w.reindex (vertex 0) collapse (idOrd 1)
    have hf := w.start (vertex 0 ≫ᵀ collapse)
    exact congrArg (fun a : Ord 0 1 => a.val 0) (h.trans hf)
  have right : q.val 1 = (0:Fin 2) := by
    have h := w.reindex (vertex 1) collapse (idOrd 1)
    have hf := w.finish (vertex 1 ≫ᵀ collapse)
    exact congrArg (fun a : Ord 0 1 => a.val 0) (h.trans hf)
  have hv := q.mono 0 1 (by decide)
  rw [left,right] at hv
  exact (by decide : ¬ (1:Fin 2).val ≤ (0:Fin 2).val) hv
/-- The coefficient is the fixed-source family itself. At a newly available
arrow, the section returns that very arrow, not a postulated extension of it. -/
def original : Sect (T:=I) (target a) (target a) := ⟨fun _ w => w,fun _ _ => rfl,fun _ _ _ => rfl⟩
theorem new_input_is_used :
    apply2 a (target a) (pack original) z (ident J) z (vertex 1) fresh = (mark a).val V := rfl
#print axioms no_old
#print axioms new_input_is_used
end HCF.YonPi.Nondescending
