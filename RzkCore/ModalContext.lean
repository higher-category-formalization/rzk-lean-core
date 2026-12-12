import RzkCore.Tope

/-!
# Lock-aware contexts

Rzk fbd8b2676c1aeabdad4ec3fc4df8b0948218584a,
TypeCheck/Context.hs (ModeTheory, applyModality), and
docs/docs/en/reference/modalities.rzk.md. Entries are local.
The same lock operation applies separately to all three layers.

Identity uses TypeCheck/Judgements.hs (TypeId, Refl, IdJ, motiveType)
and TypeCheck/Eval.hs (IdJT) at that revision and
575d5954fec92e539f05511b2c7c1c9c3bc1ddf1. Carriers are explicit.
The checked motive is the body of the two ordinary abstractions.

For ordinary dependent pairs, see Judgements.hs (First, Second) and
Eval.hs (FirstT, SecondT) at both revisions. We require the identity
binder mode here. Projecting through another mode needs a separate
argument that the field and its type are accessible (#694).
-/

namespace RzkCore.Modal

inductive Mode where
  | id | flat | sharp | op
  deriving DecidableEq, Repr

namespace Mode

def comp : Mode → Mode → Mode
  | .id, m => m
  | .flat, _ => .flat
  | .sharp, _ => .sharp
  | .op, .op => .id
  | .op, .id => .op
  | .op, m => m

def access (m n : Mode) : Bool := m == .flat || n == .sharp || m == n

@[simp] theorem right (m : Mode) : m.comp .id = m := by cases m <;> rfl

theorem assoc (m n p : Mode) : (m.comp n).comp p = m.comp (n.comp p) := by
  cases m <;> cases n <;> cases p <;> rfl

theorem mono {m n} (h : access m n) (p : Mode) : access (m.comp p) (n.comp p) := by
  cases m <;> cases n <;> cases p <;> first | rfl | contradiction

theorem outer (p : Mode) {m n} (h : access m n) : access (p.comp m) (p.comp n) := by
  cases m <;> cases n <;> cases p <;> first | rfl | contradiction

theorem trans {m n p} (h : access m n) (k : access n p) : access m p := by
  cases m <;> cases n <;> cases p <;> first | rfl | contradiction

end Mode

/-- Newest variable first. The motive B of letM is a type in the
context extended by the *boxed* value. The branch binds the content.
Pair carries its dependent codomain as an explicit annotation. -/
inductive Tm where
  | var (i : Nat)
  | univ (l : Nat)
  | unitType
  | unit
  | identity (A a x : Tm)
  | refl (A a : Tm)
  /-- Based path induction. The motive C binds z : A then q : a = z.
  The base case d, endpoint x and path p all live in the original context. -/
  | idJ (A a C d x p : Tm)
  | box (m : Mode) (A : Tm)
  | intro (m : Mode) (t : Tm)
  | pi (m : Mode) (A B : Tm)
  | sigma (m : Mode) (A B : Tm)
  | lam (m : Mode) (A b : Tm)
  | app (m : Mode) (f a : Tm)
  | pair (m : Mode) (A B a b : Tm)
  | fst (p : Tm)
  | snd (p : Tm)
  | letM (outer inner : Mode) (A B value body : Tm)
  deriving DecidableEq, Repr

namespace Tm

abbrev Ren := Nat → Nat
abbrev Sub := Nat → Tm

def lift (r : Ren) : Ren
  | 0 => 0
  | i+1 => r i + 1

def ren (r : Ren) : Tm → Tm
  | .var i => .var (r i)
  | .univ l => .univ l
  | .unitType => .unitType
  | .unit => .unit
  | .identity A a x => .identity (A.ren r) (a.ren r) (x.ren r)
  | .refl A a => .refl (A.ren r) (a.ren r)
  | .idJ A a C d x p =>
      .idJ (A.ren r) (a.ren r) (C.ren (lift (lift r))) (d.ren r) (x.ren r) (p.ren r)
  | .box m A => .box m (A.ren r)
  | .intro m x => .intro m (x.ren r)
  | .pi m A B => .pi m (A.ren r) (B.ren (lift r))
  | .sigma m A B => .sigma m (A.ren r) (B.ren (lift r))
  | .lam m A b => .lam m (A.ren r) (b.ren (lift r))
  | .app m f a => .app m (f.ren r) (a.ren r)
  | .pair m A B a b => .pair m (A.ren r) (B.ren (lift r)) (a.ren r) (b.ren r)
  | .fst p => .fst (p.ren r)
  | .snd p => .snd (p.ren r)
  | .letM e m A B v b => .letM e m (A.ren r) (B.ren (lift r)) (v.ren r) (b.ren (lift r))

def up (s : Sub) : Sub
  | 0 => .var 0
  | i+1 => (s i).ren Nat.succ

def sub (s : Sub) : Tm → Tm
  | .var i => s i
  | .univ l => .univ l
  | .unitType => .unitType
  | .unit => .unit
  | .identity A a x => .identity (A.sub s) (a.sub s) (x.sub s)
  | .refl A a => .refl (A.sub s) (a.sub s)
  | .idJ A a C d x p =>
      .idJ (A.sub s) (a.sub s) (C.sub (up (up s))) (d.sub s) (x.sub s) (p.sub s)
  | .box m A => .box m (A.sub s)
  | .intro m x => .intro m (x.sub s)
  | .pi m A B => .pi m (A.sub s) (B.sub (up s))
  | .sigma m A B => .sigma m (A.sub s) (B.sub (up s))
  | .lam m A b => .lam m (A.sub s) (b.sub (up s))
  | .app m f a => .app m (f.sub s) (a.sub s)
  | .pair m A B a b => .pair m (A.sub s) (B.sub (up s)) (a.sub s) (b.sub s)
  | .fst p => .fst (p.sub s)
  | .snd p => .snd (p.sub s)
  | .letM e m A B v b => .letM e m (A.sub s) (B.sub (up s)) (v.sub s) (b.sub (up s))

def single (a : Tm) : Sub
  | 0 => a
  | i+1 => .var i

/-- The second motive binder in the context extended by the endpoint. -/
def pathBinder (A a : Tm) : Tm :=
  .identity (A.ren Nat.succ) (a.ren Nat.succ) (.var 0)

/-- Instantiate both motive binders at once. The path is newest. -/
def instPath (x p : Tm) : Sub
  | 0 => p
  | 1 => x
  | i+2 => .var i

def openBox (m : Mode) : Sub
  | 0 => .intro m (.var 0)
  | i+1 => .var (i+1)

theorem ren_comp (t : Tm) (r s : Ren) : (t.ren r).ren s = t.ren (s ∘ r) := by
  have step (r s : Ren) : lift s ∘ lift r = lift (s ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing r s <;> simp_all [ren]

theorem sub_ren (t : Tm) (r : Ren) (s : Sub) : (t.ren r).sub s = t.sub (s ∘ r) := by
  have step (r : Ren) (s : Sub) : up s ∘ lift r = up (s ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing r s <;> simp_all [ren, sub]

theorem ren_sub (t : Tm) (s : Sub) (r : Ren) :
    (t.sub s).ren r = t.sub (fun i => (s i).ren r) := by
  have step (s : Sub) (r : Ren) :
      (fun i => (up s i).ren (lift r)) = up (fun i => (s i).ren r) := by
    funext i; cases i <;> simp [up, ren, lift, ren_comp] <;> rfl
  induction t generalizing r s <;> simp_all [ren, sub]

theorem sub_comp (t : Tm) (s r : Sub) :
    (t.sub s).sub r = t.sub (fun i => (s i).sub r) := by
  have step (s r : Sub) :
      (fun i => (up s i).sub (up r)) = up (fun i => (s i).sub r) := by
    funext i; cases i <;> simp [up, sub, sub_ren, ren_sub] <;> rfl
  induction t generalizing r s <;> simp_all [sub]

theorem sub_as_ren (t : Tm) (r : Ren) : t.sub (var ∘ r) = t.ren r := by
  have step (r : Ren) : up (var ∘ r) = var ∘ lift r := by funext i; cases i <;> rfl
  induction t generalizing r <;> simp_all [ren, sub]

@[simp] theorem sub_id (t : Tm) : t.sub var = t := by
  have step : up var = var := by funext i; cases i <;> rfl
  induction t <;> simp_all [sub]

theorem shift_up (t : Tm) (s : Sub) :
    (t.ren Nat.succ).sub (up s) = (t.sub s).ren Nat.succ := by
  rw [sub_ren, ren_sub]
  rfl

theorem pathBinder_sub (A a : Tm) (s : Sub) :
    (pathBinder A a).sub (up s) = pathBinder (A.sub s) (a.sub s) := by
  simp only [pathBinder, sub, shift_up, up]

theorem instPath_sub (C x p : Tm) (s : Sub) :
    (C.sub (instPath x p)).sub s =
      (C.sub (up (up s))).sub (instPath (x.sub s) (p.sub s)) := by
  rw [sub_comp, sub_comp]
  congr 1
  funext i
  match i with
  | 0 | 1 => rfl
  | i+2 =>
    change s i = (((s i).ren Nat.succ).ren Nat.succ).sub _
    rw [sub_ren, sub_ren]
    exact (sub_id _).symm

theorem single_sub (B a : Tm) (s : Sub) :
    (B.sub (single a)).sub s = (B.sub (up s)).sub (single (a.sub s)) := by
  rw [sub_comp, sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change s i = ((s i).ren Nat.succ).sub _
    rw [sub_ren]
    exact (sub_id _).symm

theorem open_sub (B : Tm) (m : Mode) (s : Sub) :
    (B.sub (openBox m)).sub (up s) = (B.sub (up s)).sub (openBox m) := by
  rw [sub_comp, sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change (s i).ren Nat.succ = ((s i).ren Nat.succ).sub _
    rw [sub_ren]
    exact (sub_as_ren _ Nat.succ).symm

theorem open_single (B a : Tm) (m : Mode) :
    (B.sub (openBox m)).sub (single a) = B.sub (single (.intro m a)) := by
  rw [sub_comp]
  congr 1
  funext i; cases i <;> rfl

end Tm
/-- A lock acts on existing entries only. The next local binder starts
with the identity accumulator regardless of the preceding locks. -/
structure Slot (α : Type) where
  binder : Mode
  locks : Mode
  payload : α

abbrev Layer (α : Type) := Nat → Option (Slot α)

namespace Layer
variable {α : Type}

def lock (Γ : Layer α) (m : Mode) : Layer α :=
  fun i => (Γ i).map fun b => {b with locks := b.locks.comp m}

def read (Γ : Layer α) (i : Nat) : Option α := do
  let b ← Γ i
  guard (b.binder.access b.locks)
  return b.payload

@[simp] theorem lock_id (Γ : Layer α) : lock Γ .id = Γ := by
  funext i
  unfold lock
  cases Γ i <;> simp

theorem lock_comp (Γ : Layer α) (m n : Mode) :
    lock (lock Γ m) n = lock Γ (m.comp n) := by
  funext i
  simp only [lock, Option.map_map]
  cases Γ i <;> simp [Mode.assoc]

theorem relax {Γ : Layer α} {m n i a} (le : Mode.access m n)
    (h : read (lock Γ m) i = some a) : read (lock Γ n) i = some a := by
  cases e : Γ i with
  | none => simp [read, lock, e] at h
  | some b =>
    simp [read, lock, e, guard] at h ⊢
    split at h <;> try contradiction
    next ok =>
      rw [ite_eq_left (Mode.trans ok (Mode.outer b.locks le))]
      exact h
end Layer

abbrev Ctx := Layer Tm

open Tm

def extend (Γ : Ctx) (m : Mode) (A : Tm) : Ctx
  | 0 => some ⟨m, .id, A.ren Nat.succ⟩
  | i+1 => (Γ i).map fun b => {b with payload := b.payload.ren Nat.succ}

theorem read_zero (Γ : Ctx) (m n : Mode) (A : Tm) :
    Layer.read (Layer.lock (extend Γ m A) n) 0 =
    if m.access n then some (A.ren Nat.succ) else none := by
  simp [Layer.read, Layer.lock, extend, guard, Mode.comp]
  split <;> rfl

theorem read_succ (Γ : Ctx) (m n : Mode) (A : Tm) (i : Nat) :
    Layer.read (Layer.lock (extend Γ m A) n) (i+1) =
    (Layer.read (Layer.lock Γ n) i).map (Tm.ren Nat.succ) := by
  cases e : Γ i with
  | none => simp [Layer.read, Layer.lock, extend, e]
  | some b =>
    simp [Layer.read, Layer.lock, extend, e, guard]
    split <;> rfl

structure Context where
  cubes : Layer Cube
  topes : Layer Tope
  terms : Ctx

def Context.lock (G : Context) (m : Mode) : Context :=
  ⟨Layer.lock G.cubes m, Layer.lock G.topes m, Layer.lock G.terms m⟩

theorem Context.lock_comp (G : Context) (m n : Mode) :
    (G.lock m).lock n = G.lock (m.comp n) := by
  simp [lock, Layer.lock_comp]

open Layer

/-- Non-cumulative hierarchy. The value of a modal let is checked
under the outer lock. Its motive is formed under a binder at precisely
that mode, and the content is bound at the composite. -/
inductive Has : Ctx → Tm → Tm → Prop where
  | var {Γ i A} : read Γ i = some A → Has Γ (.var i) A
  | univ {Γ l} : Has Γ (.univ l) (.univ (l + 1))
  | unitType {Γ} : Has Γ .unitType (.univ 0)
  | unit {Γ} : Has Γ .unit .unitType
  | identity {Γ A a x i} : Has Γ A (.univ i) → Has Γ a A → Has Γ x A →
      Has Γ (.identity A a x) (.univ i)
  | refl {Γ A a i} : Has Γ A (.univ i) → Has Γ a A → Has Γ (.refl A a) (.identity A a a)
  | idJ {Γ A a C d x p i j} : Has Γ A (.univ i) → Has Γ a A →
      Has (extend (extend Γ .id A) .id (pathBinder A a)) C (.univ j) →
      Has Γ d (C.sub (instPath a (.refl A a))) →
      Has Γ x A → Has Γ p (.identity A a x) →
      Has Γ (.idJ A a C d x p) (C.sub (instPath x p))
  | box {Γ m A i} : Has (lock Γ m) A (.univ i) → Has Γ (.box m A) (.univ i)
  | intro {Γ m a A} : Has (lock Γ m) a A → Has Γ (.intro m a) (.box m A)
  | pi {Γ m A B i j} : Has (lock Γ m) A (.univ i) → Has (extend Γ m A) B (.univ j) →
      Has Γ (.pi m A B) (.univ (max i j))
  | sigma {Γ m A B i j} : Has (lock Γ m) A (.univ i) → Has (extend Γ m A) B (.univ j) →
      Has Γ (.sigma m A B) (.univ (max i j))
  | lam {Γ m A b B i} : Has (lock Γ m) A (.univ i) → Has (extend Γ m A) b B →
      Has Γ (.lam m A b) (.pi m A B)
  | app {Γ m f A B a} : Has Γ f (.pi m A B) → Has (lock Γ m) a A →
      Has Γ (.app m f a) (B.sub (single a))
  | pair {Γ m A B a b i j} : Has (lock Γ m) A (.univ i) → Has (extend Γ m A) B (.univ j) →
      Has (lock Γ m) a A → Has Γ b (B.sub (single a)) →
      Has Γ (.pair m A B a b) (.sigma m A B)
  | fst {Γ p A B} : Has Γ p (.sigma .id A B) → Has Γ (.fst p) A
  | snd {Γ p A B} : Has Γ p (.sigma .id A B) → Has Γ (.snd p) (B.sub (single (.fst p)))
  | letM {Γ e m A B v b i j} : Has (lock Γ (e.comp m)) A (.univ i) →
      Has (extend Γ e (.box m A)) B (.univ j) →
      Has (lock Γ e) v (.box m A) →
      Has (extend Γ (e.comp m) A) b (B.sub (openBox m)) →
      Has Γ (.letM e m A B v b) (B.sub (single v))

variable {Γ Δ : Ctx} {t A B : Tm} {s : Sub}

/-- Track accessibility at *every* future lock, even when a variable
cannot yet be read. This is the condition needed under introduction. -/
def Admissible (Γ Δ : Ctx) (s : Sub) :=
  ∀ n i A, read (lock Γ n) i = some A → Has (lock Δ n) (s i) (A.sub s)

theorem Admissible.under (h : Admissible Γ Δ s) (m : Mode) :
    Admissible (lock Γ m) (lock Δ m) s := by
  intro n i A e
  rw [lock_comp] at e ⊢
  exact h _ i A e

/-- First instantiate with renamings to get weakening, then with all
admissible substitutions. -/
theorem Has.map (P : Ctx → Ctx → Sub → Prop)
    (valid : ∀ {G D u}, P G D u → Admissible G D u)
    (under : ∀ {G D u}, P G D u → ∀ m, P (lock G m) (lock D m) u)
    (bind : ∀ {G D u}, P G D u → ∀ m A, P (extend G m A) (extend D m (A.sub u)) (up u))
    (h : Has Γ t A) (p : P Γ Δ s) : Has Δ (t.sub s) (A.sub s) := by
  induction h generalizing Δ s with
  | var e =>
    simpa only [Layer.lock_id, Tm.sub] using valid p .id _ _ (by simpa using e)
  | univ => exact .univ
  | unitType => exact .unitType
  | unit => exact .unit
  | identity _ _ _ ty a x => exact .identity (ty p) (a p) (x p)
  | refl _ _ ty a => exact .refl (ty p) (a p)
  | idJ _ _ _ _ _ _ ty a motive base x path =>
    have C := motive (bind (bind p _ _) _ _)
    have d := base p
    rw [pathBinder_sub] at C
    rw [instPath_sub] at d ⊢
    exact .idJ (ty p) (a p) C d (x p) (path p)
  | box _ a => exact .box (a (under p _))
  | intro _ a => exact .intro (a (under p _))
  | pi _ _ a b => exact .pi (a (under p _)) (b (bind p _ _))
  | sigma _ _ a b => exact .sigma (a (under p _)) (b (bind p _ _))
  | lam _ _ a b => exact .lam (a (under p _)) (b (bind p _ _))
  | app _ _ f a =>
    rw [single_sub]
    exact .app (f p) (a (under p _))
  | pair _ _ _ _ a b x y =>
    have hb := y p
    rw [single_sub] at hb
    exact .pair (a (under p _)) (b (bind p _ _)) (x (under p _)) hb
  | fst _ pair => exact .fst (pair p)
  | snd _ pair =>
    rw [single_sub]
    exact .snd (pair p)
  | letM _ _ _ _ a b v body =>
    have hb := body (bind p _ _)
    rw [open_sub] at hb
    rw [single_sub]
    exact .letM (a (under p _)) (b (bind p _ _)) (v (under p _)) hb

def Renames (Γ Δ : Ctx) (s : Sub) :=
  ∀ n i A, read (lock Γ n) i = some A →
    ∃ j, s i = .var j ∧ read (lock Δ n) j = some (A.sub s)

theorem Renames.valid (h : Renames Γ Δ s) : Admissible Γ Δ s := by
  intro n i A e
  obtain ⟨j, eq, ok⟩ := h _ _ _ e
  rw [eq]
  exact .var ok

theorem Renames.under (h : Renames Γ Δ s) (m : Mode) : Renames (lock Γ m) (lock Δ m) s := by
  intro n i A e
  rw [lock_comp] at e ⊢
  exact h _ i A e

theorem Renames.bind (h : Renames Γ Δ s) (m : Mode) (A : Tm) :
    Renames (extend Γ m A) (extend Δ m (A.sub s)) (up s) := by
  intro n i B e
  cases i with
  | zero =>
    rw [read_zero] at e
    split at e <;> try contradiction
    next ok =>
      cases e
      exact ⟨0, rfl, by simp only [read_zero, ok, ↓reduceIte, shift_up]⟩
  | succ i =>
    rw [read_succ, Option.map_eq_some_iff] at e
    obtain ⟨B, eq, rfl⟩ := e
    obtain ⟨j, v, r⟩ := h _ _ _ eq
    exact ⟨j+1, by simp [up, v, ren], by rw [read_succ, r, shift_up]; rfl⟩

theorem Has.weaken (h : Has Γ t A) (m : Mode) (B : Tm) :
    Has (extend Γ m B) (t.ren Nat.succ) (A.ren Nat.succ) := by
  have p : Renames Γ (extend Γ m B) (Tm.var ∘ Nat.succ) := by
    intro n i C e
    exact ⟨i+1, rfl, by rw [read_succ, e, sub_as_ren]; rfl⟩
  simpa only [sub_as_ren] using Has.map Renames Renames.valid Renames.under Renames.bind h p

theorem Admissible.bind (h : Admissible Γ Δ s) (m : Mode) (A : Tm) :
    Admissible (extend Γ m A) (extend Δ m (A.sub s)) (up s) := by
  intro n i B e
  cases i with
  | zero =>
    rw [read_zero] at e
    split at e <;> try contradiction
    next ok =>
      cases e
      exact .var (i := 0) (by simp only [read_zero, ok, ↓reduceIte, shift_up])
  | succ i =>
    rw [read_succ, Option.map_eq_some_iff] at e
    obtain ⟨B, eq, rfl⟩ := e
    rw [shift_up]
    have p : Renames (lock Δ n) (lock (extend Δ m (A.sub s)) n) (Tm.var ∘ Nat.succ) := by
      intro k j C r
      rw [lock_comp] at r ⊢
      exact ⟨j+1, rfl, by rw [read_succ, r, sub_as_ren]; rfl⟩
    simpa only [sub_as_ren, up] using
      Has.map Renames Renames.valid Renames.under Renames.bind (h _ i B eq) p

theorem Has.subst (h : Has Γ t A) (p : Admissible Γ Δ s) : Has Δ (t.sub s) (A.sub s) :=
  Has.map Admissible (fun e => e) Admissible.under Admissible.bind h p

theorem Has.relax {m n : Mode} (h : Has (lock Γ m) t A) (le : Mode.access m n) :
    Has (lock Γ n) t A := by
  have p : Renames (lock Γ m) (lock Γ n) Tm.var := by
    intro k i B e
    rw [lock_comp] at e ⊢
    exact ⟨i, rfl, by rw [sub_id]; exact Layer.relax (Mode.mono le k) e⟩
  simpa only [sub_id] using Has.map Renames Renames.valid Renames.under Renames.bind h p

theorem Admissible.one {m : Mode} (h : Has (lock Γ m) t A) :
    Admissible (extend Γ m A) Γ (single t) := by
  intro n i B e
  have cancel (C : Tm) : (C.ren Nat.succ).sub (single t) = C := by
    rw [sub_ren]
    exact sub_id C
  cases i with
  | zero =>
    rw [read_zero] at e
    split at e <;> try contradiction
    next ok =>
      cases e
      rw [cancel]
      exact h.relax ok
  | succ i =>
    rw [read_succ, Option.map_eq_some_iff] at e
    obtain ⟨C, r, rfl⟩ := e
    rw [cancel]
    exact .var r

theorem Has.pathBinder {a i} (ty : Has Γ A (.univ i)) (base : Has Γ a A) :
    Has (extend Γ .id A) (Tm.pathBinder A a) (.univ i) :=
  .identity (ty.weaken .id A) (base.weaken .id A) (.var rfl)

/-- Instantiation of the motive respects every further lock. -/
theorem Admissible.instPath {a x p} (endpoint : Has Γ x A) (path : Has Γ p (.identity A a x)) :
    Admissible (extend (extend Γ .id A) .id (pathBinder A a)) Γ (Tm.instPath x p) := by
  have tail : Tm.instPath x p ∘ Nat.succ = single x := by funext i; cases i <;> rfl
  have endpoint' : Admissible (extend Γ .id A) Γ (single x) := .one (by simpa using endpoint)
  intro n i B e
  cases i with
  | zero =>
    rw [read_zero] at e
    split at e <;> try contradiction
    next ok =>
      cases e
      rw [sub_ren, tail]
      change Has (lock Γ n) p ((pathBinder A a).sub (single x))
      have cancel (t : Tm) : (t.ren Nat.succ).sub (single x) = t := by
        rw [sub_ren]
        exact sub_id _
      simp only [pathBinder, sub, cancel, single]
      exact Has.relax (by simpa using path) ok
  | succ i =>
    rw [read_succ, Option.map_eq_some_iff] at e
    obtain ⟨C, r, rfl⟩ := e
    change Has _ ((Tm.instPath x p ∘ Nat.succ) i) _
    rw [sub_ren, tail]
    exact endpoint' n i C r

theorem Has.idMotiveInstance {a C x p j}
    (motive : Has (extend (extend Γ .id A) .id (Tm.pathBinder A a)) C (.univ j))
    (endpoint : Has Γ x A) (path : Has Γ p (.identity A a x)) :
    Has Γ (C.sub (instPath x p)) (.univ j) :=
  motive.subst (.instPath endpoint path)

/-- Head computation keeps all annotations, including both modes of let. -/
inductive Step : Tm → Tm → Prop where
  | idJ {A a C d} : Step (.idJ A a C d a (.refl A a)) d
  | app {m A b a} : Step (.app m (.lam m A b) a) (b.sub (single a))
  | fst {A B a b} : Step (.fst (.pair .id A B a b)) a
  /-- Raw steps preserve the exact synthesized type. The dependent case
  where these types differ requires conversion along first projection β. -/
  | snd {A B a b : Tm} : B.sub (single (.fst (.pair .id A B a b))) = B.sub (single a) →
      Step (.snd (.pair .id A B a b)) b
  | letM {e m A B a b} :
      Step (.letM e m A B (.intro m a) b) (b.sub (single a))

theorem Step.preserve {r} (p : Step t r) (h : Has Γ t A) : Has Γ r A := by
  cases p with
  | idJ =>
    cases h with
    | idJ _ _ _ base _ _ => exact base
  | app =>
    cases h with
    | app f arg =>
      cases f with
      | lam _ body => exact body.subst (.one arg)
  | fst =>
    cases h with
    | fst pair =>
      cases pair with
      | pair _ _ a _ => simpa only [lock_id] using a
  | snd eq =>
    cases h with
    | snd pair =>
      cases pair with
      | pair _ _ _ b => rw [eq]; exact b
  | letM =>
    cases h with
    | letM _ _ v body =>
      cases v with
      | intro a =>
        rw [lock_comp] at a
        have hb := body.subst (.one a)
        rw [open_single] at hb
        exact hb

theorem Step.subst {r} (p : Step t r) (s : Sub) : Step (t.sub s) (r.sub s) := by
  cases p with
  | idJ => exact .idJ
  | app => rw [single_sub]; exact .app
  | fst => exact .fst
  | snd eq =>
    apply Step.snd
    simpa only [single_sub, sub] using congrArg (Tm.sub s) eq
  | letM => rw [single_sub]; exact .letM

def level : Option Tm → Option Nat
  | some (.univ i) => some i
  | _ => none

theorem level_iff {o i} : level o = some i ↔ o = some (.univ i) := by
  cases o with
  | none => simp [level]
  | some t => cases t <;> simp [level]

def application (m : Mode) (x : Tm) : Option Tm → Option Tm → Option Tm
  | some (.pi n A B), some C =>
    if m = n ∧ C = A then some (B.sub (single x)) else none
  | _, _ => none

/-- Resolved terms have explicit binder and application modes and
explicit domains. Equality in this synthesis pass is structural. -/
def infer (Γ : Ctx) : Tm → Option Tm
  | .var i => read Γ i
  | .univ l => some (.univ (l+1))
  | .unitType => some (.univ 0)
  | .unit => some .unitType
  | .identity A a x =>
    (level (infer Γ A)).bind fun i =>
      if infer Γ a = some A ∧ infer Γ x = some A then some (.univ i) else none
  | .refl A a =>
    (level (infer Γ A)).bind fun _ =>
      if infer Γ a = some A then some (.identity A a a) else none
  | .idJ A a C d x p =>
    (level (infer Γ A)).bind fun _ =>
      (level (infer (extend (extend Γ .id A) .id (pathBinder A a)) C)).bind fun _ =>
        if infer Γ a = some A ∧ infer Γ d = some (C.sub (instPath a (.refl A a))) ∧
            infer Γ x = some A ∧ infer Γ p = some (.identity A a x)
        then some (C.sub (instPath x p)) else none
  | .box m A => (level (infer (lock Γ m) A)).map Tm.univ
  | .intro m a => (infer (lock Γ m) a).map (Tm.box m)
  | .pi m A B | .sigma m A B =>
    (level (infer (lock Γ m) A)).bind fun i =>
      (level (infer (extend Γ m A) B)).map fun j => .univ (max i j)
  | .lam m A b =>
    (level (infer (lock Γ m) A)).bind fun _ =>
      (infer (extend Γ m A) b).map (Tm.pi m A)
  | .app m f a => application m a (infer Γ f) (infer (lock Γ m) a)
  | .pair m A B a b =>
    (level (infer (lock Γ m) A)).bind fun _ =>
      (level (infer (extend Γ m A) B)).bind fun _ =>
        if infer (lock Γ m) a = some A ∧ infer Γ b = some (B.sub (single a))
        then some (.sigma m A B) else none
  | .fst p => match infer Γ p with
    | some (.sigma .id A _) => some A
    | _ => none
  | .snd p => match infer Γ p with
    | some (.sigma .id _ B) => some (B.sub (single (.fst p)))
    | _ => none
  | .letM e m A B v b =>
    (level (infer (lock Γ (e.comp m)) A)).bind fun _ =>
      (level (infer (extend Γ e (.box m A)) B)).bind fun _ =>
        if infer (lock Γ e) v = some (.box m A) ∧
            infer (extend Γ (e.comp m) A) b = some (B.sub (openBox m))
        then some (B.sub (single v)) else none

private theorem guarded {p : Prop} [Decidable p] {x y : Tm} :
    (if p then some x else none) = some y ↔ p ∧ x = y := by
  split <;> simp_all

theorem infer_sound (h : infer Γ t = some A) : Has Γ t A := by
  induction t generalizing Γ A <;>
    simp only [infer, Option.bind_eq_some_iff, Option.map_eq_some_iff, level_iff,
      Option.some.injEq, guarded] at h
  case var => exact .var h
  case univ => subst A; exact .univ
  case unitType => subst A; exact .unitType
  case unit => subst A; exact .unit
  case identity ty a x =>
    obtain ⟨_, e, ⟨f, g⟩, rfl⟩ := h
    exact .identity (ty e) (a f) (x g)
  case refl ty a =>
    obtain ⟨_, e, f, rfl⟩ := h
    exact .refl (ty e) (a f)
  case idJ ty a motive base x path =>
    obtain ⟨_, e, _, f, ⟨g, k, l, r⟩, rfl⟩ := h
    exact .idJ (ty e) (a g) (motive f) (base k) (x l) (path r)
  case box ih => obtain ⟨_, e, rfl⟩ := h; exact .box (ih e)
  case intro ih => obtain ⟨_, e, rfl⟩ := h; exact .intro (ih e)
  case pi a b => obtain ⟨_, e, _, f, rfl⟩ := h; exact .pi (a e) (b f)
  case sigma a b => obtain ⟨_, e, _, f, rfl⟩ := h; exact .sigma (a e) (b f)
  case lam a b => obtain ⟨_, e, _, f, rfl⟩ := h; exact .lam (a e) (b f)
  case app f a =>
    unfold application at h
    split at h <;> try contradiction
    next n D B C hf ha =>
      split at h <;> try contradiction
      next eq =>
        obtain ⟨rfl, rfl⟩ := eq
        cases h
        exact .app (f hf) (a ha)
  case pair a b x y =>
    obtain ⟨_, e, _, f, ⟨g, k⟩, rfl⟩ := h
    exact .pair (a e) (b f) (x g) (y k)
  case fst p =>
    split at h <;> try contradiction
    next _ _ e => cases h; exact .fst (p e)
  case snd p =>
    split at h <;> try contradiction
    next _ _ e => cases h; exact .snd (p e)
  case letM a b v body =>
    obtain ⟨_, e, _, f, ⟨g, k⟩, rfl⟩ := h
    exact .letM (a e) (b f) (v g) (body k)

/-- An external telescope is supplied newest first, each annotation
in its own earlier prefix. Only checked contexts reach verification. -/
abbrev Telescope := List (Mode × Tm)

def empty : Ctx := fun _ => none

inductive Formed : Ctx → Prop where
  | empty : Formed empty
  | extend {Γ m A i} : Formed Γ → Has (lock Γ m) A (.univ i) → Formed (extend Γ m A)

def build : Telescope → Option Ctx
  | [] => some empty
  | (m, A) :: tail => (build tail).bind fun Γ =>
    (level (infer (lock Γ m) A)).map fun _ => extend Γ m A

theorem build_sound {tel} (e : build tel = some Γ) : Formed Γ := by
  induction tel generalizing Γ with
  | nil => cases e; exact .empty
  | cons p _ ih =>
    rcases p with ⟨m, A⟩
    simp only [build, Option.bind_eq_some_iff, level_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, r, _, f, rfl⟩ := e
    exact .extend (ih r) (infer_sound f)

/-- A single typed comparison, with no rule for dropping a mode or for
converting a flat value to its reboxing. -/
inductive Comparison : Ctx → Tm → Tm → Tm → Prop where
  | same {Γ : Ctx} {t A : Tm} : Has Γ t A → Comparison Γ t t A
  | beta {Γ : Ctx} {t r A : Tm} : Has Γ t A → Step t r → Comparison Γ t r A

theorem Comparison.typed {r} (h : Comparison Γ t r A) : Has Γ t A ∧ Has Γ r A := by
  cases h with
  | same a => exact ⟨a, a⟩
  | beta a p => exact ⟨a, p.preserve a⟩

theorem Comparison.subst {r} (h : Comparison Γ t r A) (p : Admissible Γ Δ s) :
    Comparison Δ (t.sub s) (r.sub s) (A.sub s) := by
  cases h with
  | same a => exact .same (a.subst p)
  | beta a e => exact .beta (a.subst p) (e.subst _)

def step : Tm → Option Tm
  | .idJ A a _ d x (.refl B b) =>
      if A = B ∧ a = x ∧ a = b then some d else none
  | .app m (.lam n _ b) a =>
      if m = n then some (b.sub (single a)) else none
  | .fst (.pair .id _ _ a _) => some a
  | .snd (.pair .id A B a b) =>
      if B.sub (single (.fst (.pair .id A B a b))) = B.sub (single a) then some b else none
  | .letM _ m _ _ (.intro n a) b =>
      if m = n then some (b.sub (single a)) else none
  | _ => none

theorem step_sound {r} (h : step t = some r) : Step t r := by
  unfold step at h
  split at h
  · obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := guarded.mp h
    exact .idJ
  · obtain ⟨rfl, rfl⟩ := guarded.mp h
    exact .app
  · cases h
    exact .fst
  · obtain ⟨eq, rfl⟩ := guarded.mp h
    exact .snd eq
  · obtain ⟨rfl, rfl⟩ := guarded.mp h
    exact .letM
  · contradiction

def verify (tel : Telescope) (t r A : Tm) : Bool :=
  match build tel with
  | none => false
  | some Γ => decide (infer Γ t = some A) && (decide (t = r) || decide (step t = some r))

theorem verify_sound {tel r} (h : verify tel t r A = true) :
    ∃ Γ, build tel = some Γ ∧ Formed Γ ∧ Comparison Γ t r A := by
  unfold verify at h
  split at h <;> try contradiction
  next Γ e =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨Γ, e, build_sound e, ?_⟩
    rcases h with ⟨a, rfl | s⟩
    · exact .same (infer_sound a)
    · exact .beta (infer_sound a) (step_sound s)

/-! ## Orientation of directed atoms

A negative occurrence denotes the flipped coordinate. It is not a
second variable in the telescope. An opposite comparison exchanges
both operands as it flips the coordinates, including for equality
as in Eval.hs invOf.
-/

inductive Point where
  | zero | one | coord (i : Nat) (negative : Bool)
  deriving DecidableEq, Repr

def Point.flip : Point → Point
  | .zero => .one
  | .one => .zero
  | .coord i b => .coord i (!b)

def Point.check (Ξ : Layer Cube) : Point → Bool
  | .zero | .one => true
  | .coord i _ => decide (read Ξ i = some .interval)

theorem Point.flip_flip (x : Point) : x.flip.flip = x := by
  cases x <;> simp [flip]

theorem Point.flip_check (Ξ : Layer Cube) (x : Point) : x.flip.check Ξ = x.check Ξ := by
  cases x <;> rfl

inductive Atom where
  | le (x y : Point)
  | eq (x y : Point)
  deriving DecidableEq, Repr

def Atom.inv : Atom → Atom
  | .le x y => .le y.flip x.flip
  | .eq x y => .eq y.flip x.flip

def Atom.check (Ξ : Layer Cube) : Atom → Bool
  | .le x y | .eq x y => x.check Ξ && y.check Ξ

theorem Atom.inv_inv (a : Atom) : a.inv.inv = a := by
  cases a <;> simp [inv, Point.flip_flip]

theorem Atom.inv_check (Ξ : Layer Cube) (a : Atom) : a.inv.check Ξ = a.check Ξ := by
  cases a <;> simp [check, inv, Point.flip_check, Bool.and_comm]

theorem Context.double_op (G : Context) : (G.lock .op).lock .op = G := by
  rw [lock_comp]
  cases G
  simp [lock, Mode.comp]

/-- Even a visible face may refer to a trapped coordinate. Recheck
both operands at the requested lock before changing orientation. -/
def pointOf : CubeTerm → Option Point
  | .zero => some .zero
  | .one => some .one
  | .var i => some (.coord i false)
  | _ => none

def atomOf : Tope → Option Atom
  | .le a b => return .le (← pointOf a) (← pointOf b)
  | .eq a b => return .eq (← pointOf a) (← pointOf b)
  | _ => none

def Context.oppositeFace (G : Context) (i : Nat) : Option Atom :=
  let D := G.lock .op
  (read D.topes i).bind fun φ => (atomOf φ).bind fun a =>
    if a.check D.cubes then some a.inv else none

theorem Context.oppositeFace_checked {G : Context} {i a}
    (h : G.oppositeFace i = some a) :
    ∃ φ, read (G.lock .op).topes i = some φ ∧ atomOf φ = some a.inv ∧
      a.check (G.lock .op).cubes = true := by
  simp only [oppositeFace, Option.bind_eq_some_iff] at h
  obtain ⟨φ, r, b, eq, e⟩ := h
  split at e <;> try contradiction
  next ok =>
    cases e
    exact ⟨φ, r, by rw [Atom.inv_inv]; exact eq, by rw [Atom.inv_check]; exact ok⟩

theorem Has.synthesized (h : Has Γ t A) : infer Γ t = some A := by
  induction h <;> simp_all [infer, level, application]

theorem infer_subst (h : infer Γ t = some A) (p : Admissible Γ Δ s) :
    infer Δ (t.sub s) = some (A.sub s) :=
  ((infer_sound h).subst p).synthesized

/-! ## Extraction as an admissible let

For a neutral box of right-adjoint mode m, use the left adjoint of m
as the outer lock *inside* the target locked context. For flat there
is no such operation. Ordinary flat extraction is instead a let in
the original context with an accessible content binder.
-/

def extract (e m : Mode) (A v : Tm) :=
  Tm.letM e m A (A.ren Nat.succ) v (.var 0)

theorem extract_typed {e m : Mode} {i} {v : Tm}
    (ok : (e.comp m).access .id)
    (a : Has (lock Γ (e.comp m)) A (.univ i)) (h : Has (lock Γ e) v (.box m A)) :
    Has Γ (extract e m A v) A := by
  have a' : Has Γ A (.univ i) := by simpa only [lock_id] using a.relax ok
  have body : Has (extend Γ (e.comp m) A) (.var 0) ((A.ren Nat.succ).sub (openBox m)) := by
    apply Has.var
    have shift : (A.ren Nat.succ).sub (openBox m) = A.ren Nat.succ := by
      rw [sub_ren]
      exact sub_as_ren _ Nat.succ
    rw [shift]
    simpa only [Layer.lock_id, ok, ↓reduceIte] using read_zero Γ (e.comp m) .id A
  have term := Has.letM a (a'.weaken e (.box m A)) h body
  have cancel : (A.ren Nat.succ).sub (single v) = A := by rw [sub_ren]; exact sub_id _
  rw [cancel] at term
  exact term

def leftAdjoint : Mode → Option Mode
  | .op => some .op
  | .id => some .id
  | .sharp => some .flat
  | .flat => none

theorem extract_locked {e m r : Mode} {i} {v : Tm}
    (adj : leftAdjoint m = some r)
    (a : Has (lock Γ (e.comp m)) A (.univ i)) (h : Has (lock Γ e) v (.box m A)) :
    Has (lock Γ (e.comp m)) (extract r m A v) A := by
  have laws : (r.comp m).access .id ∧ e.access ((e.comp m).comp r) ∧
      (e.comp m).comp (r.comp m) = e.comp m := by
    cases m <;> cases r <;> cases e <;> first | contradiction | exact ⟨rfl, rfl, rfl⟩
  apply extract_typed laws.1
  · rw [Layer.lock_comp, laws.2.2]
    exact a
  · rw [Layer.lock_comp]
    exact h.relax laws.2.1

theorem extract_beta (e m : Mode) (A a : Tm) :
    Step (extract e m A (.intro m a)) a :=
  Step.letM (b := .var 0)

end RzkCore.Modal
