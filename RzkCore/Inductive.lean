import RzkCore.Declarations

/-!
# Ordinary point signatures

A small, first-order interface for elaborated #data. Uniform parameters
are a vector of small types. The optional index ranges over a fixed
natural-number sort. A recursive occurrence names the current family
and must supply the exact uniform spine. Other family calls, nested
recursion and function fields are outside this fragment.

Source counterpart: Rzk 0.11.4, fbd8b2676c1aeabdad4ec3fc4df8b0948218584a,
docs/docs/en/reference/commands/data.rzk.md, ordinary point constructors.
-/

namespace RzkCore.PointData

/-- Ordinary de Bruijn variables count all previous fields. The self
case records a proposed use of the current family inside an index, even
if hidden under an external operation. It is never a valid index. -/
inductive Index where
  | var (i : Nat)
  | zero
  | succ (t : Index)
  | self
  deriving DecidableEq, Repr

/-- A true slot is an available natural number. -/
def Index.check (Γ : List Bool) : Index → Bool
  | .var i => Γ[i]? == some true
  | .zero => true
  | .succ t => t.check Γ
  | .self => false

inductive Index.Sorted (Γ : List Bool) : Index → Prop where
  | var {i} : Γ[i]? = some true → Sorted Γ (.var i)
  | zero : Sorted Γ .zero
  | succ {t} : Sorted Γ t → Sorted Γ (.succ t)

theorem Index.sound {Γ : List Bool} {t : Index} (h : t.check Γ = true) : Sorted Γ t := by
  induction t with
  | var i => exact .var (beq_iff_eq.mp h)
  | zero => exact .zero
  | succ _ ih => exact .succ (ih h)
  | self => contradiction

structure Target where
  params : List Nat
  index : Option Index
  deriving DecidableEq, Repr

inductive Field where
  | nat
  | element (param : Nat)
  | equal (x y : Index)
  | child (atIndex : Target)
  | arrow (domain codomain : Field)
  deriving DecidableEq, Repr

structure Point where
  name : String
  fields : List Field
  result : Target
  deriving DecidableEq, Repr

structure Signature where
  source : DeclarationId
  parameters : Nat
  indexed : Bool
  points : List Point
  deriving DecidableEq

def Field.isNat : Field → Bool
  | .nat => true
  | _ => false

def Target.check (s : Signature) (Γ : List Bool) (t : Target) : Bool :=
  t.params == List.range s.parameters &&
    match t.index with
    | none => !s.indexed
    | some i => s.indexed && i.check Γ

def Target.Sorted (s : Signature) (Γ : List Bool) (t : Target) : Prop :=
  t.params = List.range s.parameters ∧
    match t.index with
    | none => s.indexed = false
    | some i => s.indexed = true ∧ i.Sorted Γ

theorem Target.sound {s Γ t} (h : Target.check s Γ t = true) : Sorted s Γ t := by
  rcases t with ⟨p, _ | i⟩ <;> simp [Sorted, check] at h ⊢
  · exact h
  · exact ⟨h.1, h.2.1, Index.sound h.2.2⟩

def Field.check (s : Signature) (Γ : List Bool) : Field → Bool
  | .nat => true
  | .element i => decide (i < s.parameters)
  | .equal x y => x.check Γ && y.check Γ
  | .child t => t.check s Γ
  | .arrow .. => false

/-- No premise of a nonrecursive field can mention the family. A recursive
field is the whole family application at sorted, self-free indices. -/
inductive Field.Positive (s : Signature) (Γ : List Bool) : Field → Prop where
  | nat : Positive s Γ .nat
  | element {i} : i < s.parameters → Positive s Γ (.element i)
  | equal {x y} : x.Sorted Γ → y.Sorted Γ → Positive s Γ (.equal x y)
  | child {t} : t.Sorted s Γ → Positive s Γ (.child t)

theorem Field.sound {s Γ f} (h : Field.check s Γ f = true) : Positive s Γ f := by
  cases f with
  | nat => exact .nat
  | element i => exact .element (of_decide_eq_true h)
  | equal x y =>
    have hh := Bool.and_eq_true_iff.mp h
    exact .equal (Index.sound hh.1) (Index.sound hh.2)
  | child t => exact .child (Target.sound h)
  | arrow => contradiction

def checkFields (s : Signature) (result : Target) (Γ : List Bool) : List Field → Bool
  | [] => result.check s Γ
  | f :: fs => f.check s Γ && checkFields s result (f.isNat :: Γ) fs

inductive Telescope (s : Signature) (result : Target) : List Bool → List Field → Prop where
  | nil {Γ} : result.Sorted s Γ → Telescope s result Γ []
  | cons {Γ f fs} : f.Positive s Γ → Telescope s result (f.isNat :: Γ) fs →
    Telescope s result Γ (f :: fs)

theorem checkFields_sound {s r Γ fs} (h : checkFields s r Γ fs = true) :
    Telescope s r Γ fs := by
  induction fs generalizing Γ with
  | nil => exact .nil (Target.sound h)
  | cons f fs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    exact .cons (Field.sound hh.1) (ih hh.2)

/-! ## Inserting the motive witnesses -/

def Index.rename (δ : Nat → Nat) : Index → Index
  | .var i => .var (δ i)
  | .succ t => .succ (t.rename δ)
  | .zero => .zero
  | .self => .self

def Target.rename (δ : Nat → Nat) (t : Target) : Target :=
  { t with index := t.index.map (Index.rename δ) }

def Field.rename (δ : Nat → Nat) : Field → Field
  | .equal x y => .equal (x.rename δ) (y.rename δ)
  | .child t => .child (t.rename δ)
  | f => f

/-- The projection from an augmented method prefix to the field prefix. -/
def advance (δ : Nat → Nat) (f : Field) : Nat → Nat :=
  let n := match f with | .child _ => 1 | _ => 0
  fun i => match i with
    | 0 => n
    | j + 1 => δ j + 1 + n

inductive Binder where
  | field (f : Field)
  /-- Apply the motive to this target and the immediately preceding child. -/
  | hypothesis (t : Target)
  deriving DecidableEq, Repr

def block (δ : Nat → Nat) (f : Field) : List Binder :=
  match f with
  | .child t => [.field (.child (t.rename δ)), .hypothesis (t.rename (fun i => δ i + 1))]
  | _ => [.field (f.rename δ)]

def method (δ : Nat → Nat) (r : Target) : List Field → List Binder × Target
  | [] => ([], r.rename δ)
  | f :: fs =>
    let rest := method (advance δ f) r fs
    (block δ f ++ rest.1, rest.2)

def Index.eval (ρ : Nat → Nat) : Index → Nat
  | .var i => ρ i
  | .zero => 0
  | .succ t => t.eval ρ + 1
  | .self => 0

def push (ρ : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i + 1 => ρ i

def Projects (δ ρ σ : Nat → Nat) : Prop := ∀ i, σ (δ i) = ρ i

theorem Index.project {δ ρ σ} (h : Projects δ ρ σ) (x : Index) :
    (x.rename δ).eval σ = x.eval ρ := by
  induction x with
  | var i => exact h i
  | succ _ ih => exact congrArg Nat.succ ih
  | zero | self => rfl

/-- The inserted slot and all non-index values are opaque to indices.
The projection commutes even with arbitrary choices for their placeholders. -/
theorem Projects.advance {δ ρ σ} (h : Projects δ ρ σ) (f : Field) (x ih : Nat) :
    Projects (PointData.advance δ f) (push ρ x)
      (match f with
       | .child _ => push (push σ x) ih
       | _ => push σ x) := by
  intro i
  cases f <;> cases i <;> first | rfl | exact h _

theorem Projects.hypothesis {δ ρ σ} (h : Projects δ ρ σ) (x : Nat) (i : Index) :
    (i.rename (fun j => δ j + 1)).eval (push σ x) = i.eval ρ :=
  Index.project (δ := fun j => δ j + 1) (fun j => h j) i


def Embeds (δ : Nat → Nat) (Γ Δ : List Bool) : Prop :=
  ∀ i, Γ[i]? = some true → Δ[δ i]? = some true

theorem Index.Sorted.rename {Γ t δ Δ} (h : Sorted Γ t) (e : Embeds δ Γ Δ) :
    Sorted Δ (t.rename δ) := by
  induction h with
  | var hi => exact .var (e _ hi)
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem Target.Sorted.rename {s Γ t δ Δ} (h : Sorted s Γ t) (e : Embeds δ Γ Δ) :
    Sorted s Δ (t.rename δ) := by
  rcases t with ⟨p, _ | i⟩
  · exact h
  · exact ⟨h.1, h.2.1, Index.Sorted.rename h.2.2 e⟩

/-- The grouped step checks each recursive field followed immediately
by a motive application at its weakened index and newest variable. -/
inductive MethodSorted (s : Signature) (r : Target) : List Bool → List Binder → Prop where
  | done {Γ} : r.Sorted s Γ → MethodSorted s r Γ []
  | field {Γ f fs} : f.Positive s Γ → (∀ t, f ≠ .child t) →
      MethodSorted s r (f.isNat :: Γ) fs → MethodSorted s r Γ (.field f :: fs)
  | recursive {Γ t fs} : t.Sorted s Γ → (t.rename Nat.succ).Sorted s (false :: Γ) →
      MethodSorted s r (false :: false :: Γ) fs →
      MethodSorted s r Γ (.field (.child t) :: .hypothesis (t.rename Nat.succ) :: fs)

private theorem Index.rename_succ (δ : Nat → Nat) (t : Index) :
    (t.rename δ).rename Nat.succ = t.rename (fun i => δ i + 1) := by
  induction t <;> simp_all [Index.rename]

private theorem Target.rename_succ (δ : Nat → Nat) (t : Target) :
    (t.rename δ).rename Nat.succ = t.rename (fun i => δ i + 1) := by
  rcases t with ⟨p, _ | i⟩ <;> simp [Target.rename, Index.rename_succ]

theorem Telescope.methodSorted {s r Γ fs} (h : Telescope s r Γ fs) {Δ δ}
    (e : Embeds δ Γ Δ) :
    MethodSorted s (method δ r fs).2 Δ (method δ r fs).1 := by
  induction h generalizing δ Δ with
  | nil h => exact .done (h.rename e)
  | @cons Γ f fs hf _ ih =>
    have next : Embeds (advance δ f) (f.isNat :: Γ)
        (match f with | .child _ => false :: false :: Δ | _ => f.isNat :: Δ) := by
      intro i h
      cases f <;> cases i <;> first | exact h | exact e _ h | contradiction
    have rest := ih next
    cases hf with
    | nat => exact .field .nat (by intro t h; cases h) rest
    | element h => exact .field (.element h) (by intro t h; cases h) rest
    | equal x y => exact .field (.equal (x.rename e) (y.rename e)) (by intro t h; cases h) rest
    | @child t ht =>
      have field := ht.rename e
      have step := MethodSorted.recursive field
        (field.rename (δ := Nat.succ) (Δ := false :: Δ) (fun _ h => h)) rest
      rw [Target.rename_succ] at step
      exact step

/-! ## Checked environment and canonical entries

Object types and the natural index have rank zero. A universe parameter
and the motive sort require the successor level. Elimination targets the
small universe only. Path computation clauses are outside this fragment.
-/

inductive Mode where
  | induction
  | recursion
  deriving DecidableEq, Repr

/-- A fully expanded method spine. Point β applies the named method in
declaration order with the field arguments and recursive calls in that
same spine. No exporter-supplied body is installed. -/
structure Equation where
  constructor : String
  binders : List Binder
  result : Target
  deriving DecidableEq, Repr

def Point.equation (p : Point) : Equation :=
  let gen := method id p.result p.fields
  ⟨p.name, gen.1, gen.2⟩

structure Elimination where
  source : DeclarationId
  mode : Mode
  parameters : Nat
  indexed : Bool
  methods : List Equation
  level : Level
  deriving DecidableEq

def Signature.eliminator (s : Signature) (mode : Mode) : Elimination :=
  ⟨s.source, mode, s.parameters, s.indexed, s.points.map Point.equation, .zero⟩

inductive Ascription where
  | eliminate (which : Mode) (proposed : Elimination)
  | compute (which : Mode) (name : String) (proposed : Equation)

def Ascription.mode : Ascription → Mode
  | .eliminate m _ | .compute m _ _ => m

def Ascription.matches (s : Signature) : Ascription → Bool
  | .eliminate m e => decide (e = s.eliminator m)
  | .compute .. => false

/-- Rzk 575d5954, Decl.hs (modalities) and Decl/Data.hs (elimIdent).
Only nonrecursive point signatures generate modal eliminators. Sharp
requires exactly one constructor. Path signatures use their own list. -/
def generatedNames (family : String) (points : List String) (recursive := false) : List String :=
  let modes := if recursive then [""] else
    if points.length = 1 then ["", "op-", "b-", "sharp-"] else ["", "op-", "b-"]
  family :: (modes.flatMap (fun m => ["ind-" ++ m ++ family, "rec-" ++ m ++ family])) ++ points

def Signature.recursive (s : Signature) : Bool :=
  s.points.any fun p => p.fields.any fun f => match f with
    | .child _ => true
    | _ => false

def Signature.names (s : Signature) : List String :=
  generatedNames s.source.name (s.points.map Point.name) s.recursive

structure Checked (L : UniverseLimits) where
  data : Signature
  small : L.Allows .zero
  classifier : L.Allows (.succ .zero)
  points : ∀ p ∈ data.points, Telescope data p.result [] p.fields

def check (L : UniverseLimits) (s : Signature) (ascriptions : List Ascription) :
    Option (Checked L) :=
  if levels : 1 < L.height then
    if ok : ∀ p ∈ s.points, checkFields s p.result [] p.fields = true then
      if (ascriptions.map Ascription.mode).Nodup ∧ ascriptions.all (Ascription.matches s) then
        some ⟨s, ⟨trivial, Nat.lt_trans (by decide : 0 < 1) levels⟩, ⟨trivial, levels⟩,
          fun p h => checkFields_sound (ok p h)⟩
      else none
    else none
  else none

theorem check_exact {L s ascriptions c} (h : check L s ascriptions = some c) :
    c.data = s ∧ (ascriptions.map Ascription.mode).Nodup ∧
      ∀ a ∈ ascriptions, ∃ m, a = .eliminate m (s.eliminator m) := by
  unfold check at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  next ok =>
    cases h
    refine ⟨rfl, ok.1, ?_⟩
    intro a ha
    have good := List.all_eq_true.mp ok.2 a ha
    cases a with
    | eliminate m e =>
      have he : e = s.eliminator m := of_decide_eq_true good
      exact ⟨m, congrArg (Ascription.eliminate m) he⟩
    | compute => contradiction

/-- Add an isolated namespace of generated entries to the ordered
declaration prefix. No new assumption or bare declaration is inserted
into the existing kernel replay history. -/
structure Environment (L : UniverseLimits) where
  earlier : List CheckedDeclaration
  families : List (Checked L)

def Environment.names {L} (env : Environment L) :=
  env.earlier.map (fun d => d.declaration.source.name) ++ env.families.flatMap (fun c => c.data.names)

def Environment.install {L} (env : Environment L) (s : Signature) (ascriptions : List Ascription) :
    Option (Environment L) := do
  let c ← check L s ascriptions
  guard (s.names.all fun d => !d.isEmpty)
  guard (decide s.names.Nodup && s.names.all fun n => !(env.names.contains n))
  return {env with families := c :: env.families}


/-! ## Intrinsic typing of the point and elimination entries

The packed constructor arguments are nonrecursive data and a dependent
tuple of children. The method also receives a tuple of induction
hypotheses indexed by exactly the same slots. This avoids a negative
occurrence in the definition of the family. -/

def Address : Bool → Type
  | false => Unit
  | true => Nat

def Target.eval (t : Target) (indexed : Bool) (ρ : Nat → Nat) : Address indexed :=
  match indexed with
  | false => ()
  | true => (t.index.getD .zero).eval ρ

theorem Target.project {δ ρ σ} (h : Projects δ ρ σ) (t : Target) (b : Bool) :
    (t.rename δ).eval b σ = t.eval b ρ := by
  cases b with
  | false => rfl
  | true =>
    rcases t with ⟨p, _ | i⟩
    · rfl
    · exact i.project h

variable {L : UniverseLimits} (d : Checked L)

abbrev Parameters := Fin d.data.parameters → Type
abbrev Tag := Fin d.data.points.length
abbrev At := Address d.data.indexed

def point (k : Tag d) := d.data.points[k]

theorem point_ok (k : Tag d) : Telescope d.data (point d k).result [] (point d k).fields :=
  d.points _ (List.get_mem _ k)

theorem method_ok (k : Tag d) :
    MethodSorted d.data (point d k).equation.result [] (point d k).equation.binders :=
  (point_ok d k).methodSorted (δ := id) (fun _ h => h)

variable {d} (P : Parameters d)

def Datum (ρ : Nat → Nat) : Field → Type
  | .nat => Nat
  | .element i => if h : i < d.data.parameters then P ⟨i, h⟩ else Empty
  | .equal x y => PLift (x.eval ρ = y.eval ρ)
  | .child _ => Unit
  | .arrow .. => Empty

def coordinate (ρ : Nat → Nat) : (f : Field) → Datum P ρ f → Nat
  | .nat, n => n
  | _, _ => 0

def Payload (ρ : Nat → Nat) : List Field → Type
  | [] => Unit
  | f :: fs => Σ x : Datum P ρ f, Payload (push ρ (coordinate P ρ f x)) fs

def finish (ρ : Nat → Nat) : (fs : List Field) → Payload P ρ fs → Nat → Nat
  | [], _ => ρ
  | f :: fs, x => finish (push ρ (coordinate P ρ f x.1)) fs x.2

def Slot : List Field → Type
  | [] => Empty
  | .child _ :: fs => Option (Slot fs)
  | _ :: fs => Slot fs

def childAt (ρ : Nat → Nat) : (fs : List Field) → Payload P ρ fs → Slot fs → At d
  | [], _, i => nomatch i
  | .child t :: _, _, none => t.eval d.data.indexed ρ
  | .child _ :: fs, x, some i => childAt (push ρ 0) fs x.2 i
  | .nat :: fs, x, i => childAt (push ρ x.1) fs x.2 i
  | .element _ :: fs, x, i => childAt (push ρ 0) fs x.2 i
  | .equal .. :: fs, x, i => childAt (push ρ 0) fs x.2 i
  | .arrow .. :: fs, x, i => childAt (push ρ 0) fs x.2 i

abbrev Args (k : Tag d) := Payload P (fun _ => 0) (point d k).fields

def output (k : Tag d) (x : Args P k) : At d :=
  (point d k).result.eval d.data.indexed (finish P (fun _ => 0) _ x)

def input (k : Tag d) (x : Args P k) : Slot (point d k).fields → At d :=
  childAt P (fun _ => 0) _ x

/-- The generated family. Every branch is strictly positive. -/
inductive Tree : At d → Type where
  | node (k : Tag d) (x : Args P k)
      (children : ∀ i, Tree (input P k x i)) : Tree (output P k x)

abbrev Motive := ∀ i, Tree P i → Type
abbrev Children (k : Tag d) (x : Args P k) := ∀ i, Tree P (input P k x i)

def Methods (C : Motive P) :=
  ∀ (k : Tag d) (x : Args P k) (ts : Children P k x),
    (∀ i, C (input P k x i) (ts i)) → C (output P k x) (.node k x ts)

def eliminate (C : Motive P) (m : Methods P C) : ∀ i (t : Tree P i), C i t
  | _, .node k x ts => m k x ts (fun i => eliminate C m _ (ts i))
termination_by structural _ t => t

theorem compute (C : Motive P) (m : Methods P C) (k : Tag d)
    (x : Args P k) (ts : Children P k x) :
    eliminate P C m _ (.node k x ts) =
      m k x ts (fun i => eliminate P C m (input P k x i) (ts i)) := rfl

def recurse (C : At d → Type) (m : Methods P (fun i _ => C i)) : ∀ i, Tree P i → C i :=
  eliminate P (fun i _ => C i) m

theorem compute_rec (C : At d → Type) (m : Methods P (fun i _ => C i)) (k : Tag d)
    (x : Args P k) (ts : Children P k x) :
    recurse P C m _ (.node k x ts) = m k x ts (fun i => recurse P C m _ (ts i)) := rfl


/-! ## Substitution and packing

The augmented and original prefixes need only agree at projected
coordinates. The following relation compares the entire generated spine
on every assignment, including later equality fields and the result. -/
inductive Aligned (b : Bool) (r q : Target) :
    (Nat → Nat) → (Nat → Nat) → List Field → List Binder → Prop where
  | done {ρ σ} : r.eval b ρ = q.eval b σ → Aligned b r q ρ σ [] []
  | nat {ρ σ fs bs} :
      (∀ n, Aligned b r q (push ρ n) (push σ n) fs bs) →
      Aligned b r q ρ σ (.nat :: fs) (.field .nat :: bs)
  | element {ρ σ fs bs i} :
      Aligned b r q (push ρ 0) (push σ 0) fs bs →
      Aligned b r q ρ σ (.element i :: fs) (.field (.element i) :: bs)
  | equal {ρ σ fs bs} {x y u v : Index} :
      x.eval ρ = u.eval σ → y.eval ρ = v.eval σ →
      Aligned b r q (push ρ 0) (push σ 0) fs bs →
      Aligned b r q ρ σ (.equal x y :: fs) (.field (.equal u v) :: bs)
  | child {ρ σ fs bs} {t u v : Target} :
      t.eval b ρ = u.eval b σ → t.eval b ρ = v.eval b (push σ 0) →
      Aligned b r q (push ρ 0) (push (push σ 0) 0) fs bs →
      Aligned b r q ρ σ (.child t :: fs) (.field (.child u) :: .hypothesis v :: bs)

theorem Telescope.aligned {s r Γ fs} (h : Telescope s r Γ fs) {δ ρ σ}
    (e : Projects δ ρ σ) :
    Aligned s.indexed r (method δ r fs).2 ρ σ fs (method δ r fs).1 := by
  induction h generalizing δ ρ σ with
  | nil => exact .done (Target.project e _ _).symm
  | cons hf _ ih =>
    cases hf with
    | nat => exact .nat fun n => ih (e.advance .nat n 0)
    | element h => exact .element (ih (e.advance (.element _) 0 0))
    | equal x y =>
      exact .equal (Index.project e _).symm (Index.project e _).symm (ih (e.advance (.equal _ _) 0 0))
    | @child t ht =>
      have under : Projects (fun i => δ i + 1) ρ (push σ 0) := fun i => e i
      exact .child (Target.project e t _).symm (Target.project under t _).symm
        (ih (e.advance (.child t) 0 0))

theorem aligned_entry (k : Tag d) (ρ : Nat → Nat) :
    Aligned d.data.indexed (point d k).result (point d k).equation.result
      ρ ρ (point d k).fields (point d k).equation.binders :=
  (point_ok d k).aligned (δ := id) (fun _ => rfl)

/-- An ordinary context may vary all parameter types and all field
arguments. A substitution precomposes the whole assignment. -/
structure Application (d : Checked L) (Γ : Type) where
  params : Γ → Parameters d
  tag : Tag d
  args : ∀ γ, Args (params γ) tag
  children : ∀ γ, Children (params γ) tag (args γ)

/-- Arbitrary scrutinees can use different constructors in each fiber.
Reindexing elimination does not require a uniform constructor section. -/
theorem eliminate_subst {Γ Δ : Type} (params : Γ → Parameters d) (σ : Δ → Γ)
    (C : ∀ γ, Motive (params γ)) (m : ∀ γ, Methods (params γ) (C γ))
    (i : Γ → At d) (t : ∀ γ, Tree (params γ) (i γ)) (x : Δ) :
    eliminate ((params ∘ σ) x) (C (σ x)) (m (σ x)) (i (σ x)) (t (σ x)) =
      (fun γ => eliminate (params γ) (C γ) (m γ) (i γ) (t γ)) (σ x) := rfl

theorem recurse_subst {Γ Δ : Type} (params : Γ → Parameters d) (σ : Δ → Γ)
    (C : Γ → At d → Type) (m : ∀ γ, Methods (params γ) (fun i _ => C γ i))
    (i : Γ → At d) (t : ∀ γ, Tree (params γ) (i γ)) (x : Δ) :
    recurse ((params ∘ σ) x) (C (σ x)) (m (σ x)) (i (σ x)) (t (σ x)) =
      (fun γ => recurse (params γ) (C γ) (m γ) (i γ) (t γ)) (σ x) :=
  eliminate_subst params σ (fun γ i _ => C γ i) m i t x

namespace Application

variable {Γ Δ : Type} (a : Application d Γ) (σ : Δ → Γ)

def subst : Application d Δ :=
  ⟨a.params ∘ σ, a.tag, fun x => a.args (σ x), fun x => a.children (σ x)⟩

def construct (γ : Γ) : Tree (a.params γ) (output (a.params γ) a.tag (a.args γ)) :=
  .node a.tag (a.args γ) (a.children γ)

theorem construct_subst : (a.subst σ).construct = fun x => a.construct (σ x) := rfl

variable (C : ∀ γ, Motive (a.params γ)) (m : ∀ γ, Methods (a.params γ) (C γ))

def applyMethod (γ : Γ) :=
  m γ a.tag (a.args γ) (a.children γ)
    (fun i => eliminate (a.params γ) (C γ) (m γ) _ (a.children γ i))

theorem compute_subst (x : Δ) :
    eliminate ((a.subst σ).params x) (C (σ x)) (m (σ x)) _ ((a.subst σ).construct x) =
      a.applyMethod C m (σ x) :=
  compute _ _ _ _ _ _

theorem compute_rec_subst (D : ∀ _ : Γ, At d → Type)
    (r : ∀ γ, Methods (a.params γ) (fun i _ => D γ i)) (x : Δ) :
    recurse ((a.subst σ).params x) (D (σ x)) (r (σ x)) _ ((a.subst σ).construct x) =
      a.applyMethod (fun γ i _ => D γ i) r (σ x) :=
  compute_rec _ _ _ _ _ _

end Application

theorem Environment.installed {env next : Environment L} {s ascriptions}
    (h : env.install s ascriptions = some next) :
    ∃ c, check L s ascriptions = some c ∧ c.data = s ∧
      next.earlier = env.earlier ∧ next.families = c :: env.families ∧
      s.names.Nodup ∧ ∀ n ∈ s.names, n ≠ "" ∧ n ∉ env.names := by
  unfold install at h
  cases hc : check L s ascriptions with
  | none => simp [hc] at h
  | some c =>
    simp [hc, guard] at h
    split at h <;> try contradiction
    next good =>
      split at h <;> try contradiction
      next fresh =>
        cases h
        exact ⟨c, rfl, (check_exact hc).1, rfl, rfl, fresh.1, fun n hn => ⟨good n hn, fresh.2 n hn⟩⟩

/-- Indexing by the recursive slots keeps each induction hypothesis
paired with precisely the argument to which the motive was applied. -/
abbrev WithHypotheses (C : Motive P) (k : Tag d) (x : Args P k) :=
  ∀ i, Σ t : Tree P (input P k x i), C (input P k x i) t

def pack (C : Motive P) (k : Tag d) (x : Args P k) (ts : Children P k x)
    (hs : ∀ i, C (input P k x i) (ts i)) : WithHypotheses P C k x :=
  fun i => ⟨ts i, hs i⟩

theorem unpack_pack (C : Motive P) (k : Tag d) (x : Args P k) (ts : Children P k x)
    (hs : ∀ i, C (input P k x i) (ts i)) :
    (fun i => (pack P C k x ts hs i).1) = ts ∧ (fun i => (pack P C k x ts hs i).2) = hs :=
  ⟨rfl, rfl⟩

theorem pack_unpack (C : Motive P) (k : Tag d) (x : Args P k) (w : WithHypotheses P C k x) :
    pack P C k x (fun i => (w i).1) (fun i => (w i).2) = w := rfl

def Branches (C : Motive P) :=
  ∀ (k : Tag d) (x : Args P k) (w : WithHypotheses P C k x),
    C (output P k x) (.node k x (fun i => (w i).1))

def fromBranches (C : Motive P) (m : Branches P C) : Methods P C :=
  fun k x ts hs => m k x (pack P C k x ts hs)

theorem compute_branches (C : Motive P) (m : Branches P C) (k : Tag d) (x : Args P k)
    (ts : Children P k x) :
    eliminate P C (fromBranches P C m) _ (.node k x ts) =
      m k x (fun i => ⟨ts i, eliminate P C (fromBranches P C m) _ (ts i)⟩) := rfl

end RzkCore.PointData
