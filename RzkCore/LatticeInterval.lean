import RzkCore.Tope

/-!
# Two interval sorts

Rzk fbd8b2676c1aeabdad4ec3fc4df8b0948218584a,
docs/docs/en/reference/cube-layer.rzk.md, lines 11–28.
This extends the interval fragment of the directed checker. The two
sorts share bounded distributive lattice operations. Inclusion into the
auxiliary sort must be explicit in the resolved syntax. Only directed
points have a totality rule.
-/

namespace RzkCore.MixedInterval

inductive Kind where
  | two
  | aux
  deriving DecidableEq, Repr

abbrev Ctx := List Kind

inductive Term where
  | var (i : Nat)
  | bot (k : Kind)
  | top (k : Kind)
  | incl (x : Term)
  | inf (x y : Term)
  | sup (x y : Term)
  deriving DecidableEq, Repr

def check (Γ : Ctx) (k : Kind) : Term → Bool
  | .var i => decide (Γ[i]? = some k)
  | .bot j | .top j => decide (j = k)
  | .incl x => decide (k = .aux) && check Γ .two x
  | .inf x y | .sup x y => check Γ k x && check Γ k y

inductive Typed (Γ : Ctx) : Kind → Term → Prop where
  | var {i k} : Γ[i]? = some k → Typed Γ k (.var i)
  | bot {k} : Typed Γ k (.bot k)
  | top {k} : Typed Γ k (.top k)
  | incl {x} : Typed Γ .two x → Typed Γ .aux (.incl x)
  | inf {k x y} : Typed Γ k x → Typed Γ k y → Typed Γ k (.inf x y)
  | sup {k x y} : Typed Γ k x → Typed Γ k y → Typed Γ k (.sup x y)

variable {Γ Δ : Ctx} {k : Kind} {x y : Term}

theorem check_sound (h : check Γ k x = true) : Typed Γ k x := by
  induction x generalizing k <;> simp [check] at h
  case var => exact .var h
  case bot => subst k; exact .bot
  case top => subst k; exact .top
  case incl ih => exact h.1.symm ▸ Typed.incl (ih h.2)
  case inf a b => exact .inf (a h.1) (b h.2)
  case sup a b => exact .sup (a h.1) (b h.2)

theorem Typed.checked (h : Typed Γ k x) : check Γ k x = true := by
  induction h <;> simp_all [check]

theorem Typed.unique {j} (h : Typed Γ k x) (r : Typed Γ j x) : k = j := by
  induction h generalizing j with
  | var e =>
    cases r with
    | var f => exact Option.some.inj (e.symm.trans f)
  | bot | top | incl => cases r; rfl
  | inf _ _ ih _ | sup _ _ ih _ =>
    cases r
    exact ih (by assumption)

def Term.subst (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .bot j => .bot j
  | .top j => .top j
  | .incl a => .incl (a.subst σ)
  | .inf a b => .inf (a.subst σ) (b.subst σ)
  | .sup a b => .sup (a.subst σ) (b.subst σ)

structure Subst (Δ Γ : Ctx) where
  term : Nat → Term
  typed : ∀ i k, Γ[i]? = some k → Typed Δ k (term i)

theorem Typed.subst (h : Typed Γ k x) (σ : Subst Δ Γ) : Typed Δ k (x.subst σ.term) := by
  induction h with
  | var e => exact σ.typed _ _ e
  | bot => exact .bot
  | top => exact .top
  | incl _ ih => exact .incl ih
  | inf _ _ a b => exact .inf a b
  | sup _ _ a b => exact .sup a b

/-- Present the embedding as a sublattice. The same order and operations
on directed points make inclusion an order embedding preserving both
bounds, meet and join. Totality quantifies only over this sublattice.
These are pointwise hypotheses, with no tininess or modal assumptions. -/
structure Model (α : Type u) where
  le : α → α → Prop
  bot : α
  top : α
  inf : α → α → α
  sup : α → α → α
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  low : ∀ a, le bot a
  high : ∀ a, le a top
  distinct : bot ≠ top
  infL : ∀ a b, le (inf a b) a
  infR : ∀ a b, le (inf a b) b
  glb : ∀ {a b c}, le a b → le a c → le a (inf b c)
  supL : ∀ a b, le a (sup a b)
  supR : ∀ a b, le b (sup a b)
  lub : ∀ {a b c}, le a c → le b c → le (sup a b) c
  dist : ∀ a b c, inf a (sup b c) = sup (inf a b) (inf a c)
  directed : α → Prop
  zero : directed bot
  one : directed top
  meet : ∀ {a b}, directed a → directed b → directed (inf a b)
  join : ∀ {a b}, directed a → directed b → directed (sup a b)
  total : ∀ {a b}, directed a → directed b → le a b ∨ le b a

variable {α : Type u}

/-- Erase inclusions only for algebraic comparisons after sorting. -/
inductive Poly where
  | var (i : Nat)
  | bot
  | top
  | inf (x y : Poly)
  | sup (x y : Poly)
  deriving DecidableEq, Repr

def Term.poly : Term → Poly
  | .var i => .var i
  | .bot _ => .bot
  | .top _ => .top
  | .incl a => a.poly
  | .inf a b => .inf a.poly b.poly
  | .sup a b => .sup a.poly b.poly

def Poly.eval (M : Model α) (ρ : Nat → α) : Poly → α
  | .var i => ρ i
  | .bot => M.bot
  | .top => M.top
  | .inf a b => M.inf (a.eval M ρ) (b.eval M ρ)
  | .sup a b => M.sup (a.eval M ρ) (b.eval M ρ)

def Term.eval (M : Model α) (ρ : Nat → α) (t : Term) := t.poly.eval M ρ

def Model.Sorted (M : Model α) (Γ : Ctx) (ρ : Nat → α) :=
  ∀ i, Γ[i]? = some .two → M.directed (ρ i)

variable {M : Model α} {ρ : Nat → α}

theorem Typed.directed (h : Typed Γ .two x) (r : M.Sorted Γ ρ) :
    M.directed (x.eval M ρ) := by
  generalize e : Kind.two = k at h
  induction h with
  | var a => exact r _ (e.symm ▸ a)
  | bot => exact M.zero
  | top => exact M.one
  | incl => contradiction
  | inf _ _ a b => exact M.meet (a e) (b e)
  | sup _ _ a b => exact M.join (a e) (b e)

def Subst.pull (σ : Subst Δ Γ) (M : Model α) (ρ : Nat → α) := fun i => (σ.term i).eval M ρ

theorem Subst.sorted (σ : Subst Δ Γ) (r : M.Sorted Δ ρ) : M.Sorted Γ (σ.pull M ρ) :=
  fun i hi => (σ.typed i .two hi).directed r

theorem Term.eval_subst (σ : Subst Δ Γ) (x : Term) :
    (x.subst σ.term).eval M ρ = x.eval M (σ.pull M ρ) := by
  induction x <;> simp_all [Term.eval, subst, poly, Poly.eval, Subst.pull]

/-! ## Proof objects for lattice inequalities

A certificate explicitly chooses a premise or an order rule. The only
intermediate objects here are polynomials in the ambient lattice, where
there is no cover rule. No syntactic comparison can turn an ambient
polynomial back into a directed point.
-/

def Poly.scoped (n : Nat) : Poly → Bool
  | .var i => decide (i < n)
  | .bot | .top => true
  | .inf a b | .sup a b => a.scoped n && b.scoped n

abbrev Bounds := List (Poly × Poly)

inductive Rule where
  | hyp (i : Nat)
  | refl
  | low
  | high
  | cut (mid : Poly) (left right : Rule)
  | infL (p : Rule)
  | infR (p : Rule)
  | glb (p q : Rule)
  | supL (p : Rule)
  | supR (p : Rule)
  | lub (p q : Rule)
  | distribute
  deriving Repr

def Rule.scoped (n : Nat) : Rule → Bool
  | .cut m p q => m.scoped n && p.scoped n && q.scoped n
  | .infL p | .infR p | .supL p | .supR p => p.scoped n
  | .glb p q | .lub p q => p.scoped n && q.scoped n
  | _ => true

def Rule.test (B : Bounds) : Rule → Poly → Poly → Bool
  | .hyp i, a, b => decide (B[i]? = some (a, b))
  | .refl, a, b => decide (a = b)
  | .low, a, _ => decide (a = .bot)
  | .high, _, b => decide (b = .top)
  | .cut m p q, a, b => p.test B a m && q.test B m b
  | .infL p, .inf a _, b => p.test B a b
  | .infR p, .inf _ a, b => p.test B a b
  | .glb p q, a, .inf b c => p.test B a b && q.test B a c
  | .supL p, a, .sup b _ => p.test B a b
  | .supR p, a, .sup _ b => p.test B a b
  | .lub p q, .sup a b, c => p.test B a c && q.test B b c
  | .distribute, .inf a (.sup b c), d => decide (d = .sup (.inf a b) (.inf a c))
  | _, _, _ => false

def Holds (M : Model α) (ρ : Nat → α) (B : Bounds) : Prop :=
  ∀ ab ∈ B, M.le (ab.1.eval M ρ) (ab.2.eval M ρ)

theorem Rule.sound {B : Bounds} (r : Holds M ρ B) {p : Rule} {a b : Poly}
    (h : p.test B a b = true) : M.le (a.eval M ρ) (b.eval M ρ) := by
  induction p generalizing a b with
  | hyp i => exact r (a, b) (List.mem_of_getElem? (of_decide_eq_true h))
  | refl =>
    simp [test] at h
    subst b
    exact M.refl _
  | low =>
    simp [test] at h
    subst a
    exact M.low _
  | high =>
    simp [test] at h
    subst b
    exact M.high _
  | cut m p q ih jh =>
    simp [test] at h
    exact M.trans (ih h.1) (jh h.2)
  | infL _ ih =>
    cases a <;> simp [test] at h
    exact M.trans (M.infL _ _) (ih h)
  | infR _ ih =>
    cases a <;> simp [test] at h
    exact M.trans (M.infR _ _) (ih h)
  | glb _ _ ih jh =>
    cases b <;> simp [test] at h
    exact M.glb (ih h.1) (jh h.2)
  | supL _ ih =>
    cases b <;> simp [test] at h
    exact M.trans (ih h) (M.supL _ _)
  | supR _ ih =>
    cases b <;> simp [test] at h
    exact M.trans (ih h) (M.supR _ _)
  | lub _ _ ih jh =>
    cases a <;> simp [test] at h
    exact M.lub (ih h.1) (jh h.2)
  | distribute =>
    cases a <;> try contradiction
    case inf a c =>
      cases c <;> simp [test] at h
      subst b
      simp only [Poly.eval, M.dist]
      exact M.refl _


structure Comparison where
  kind : Kind
  lhs : Term
  rhs : Term
  deriving DecidableEq, Repr

def Comparison.checkBoth (Γ : Ctx) (q : Comparison) :=
  check Γ q.kind q.lhs && check Γ q.kind q.rhs

def Comparison.TypedBoth (Γ : Ctx) (q : Comparison) :=
  Typed Γ q.kind q.lhs ∧ Typed Γ q.kind q.rhs

def Comparison.bound (q : Comparison) := (q.lhs.poly, q.rhs.poly)

def Comparison.subst (σ : Nat → Term) (q : Comparison) :=
  {q with lhs := q.lhs.subst σ, rhs := q.rhs.subst σ}

def Comparison.Le (M : Model α) (ρ : Nat → α) (q : Comparison) :=
  M.le (q.lhs.eval M ρ) (q.rhs.eval M ρ)

inductive Relation where
  | le
  | eq
  | cover
  deriving DecidableEq, Repr

def Relation.TrueAt (M : Model α) (ρ : Nat → α) (q : Comparison) : Relation → Prop
  | .le => q.Le M ρ
  | .eq => q.lhs.eval M ρ = q.rhs.eval M ρ
  | .cover => q.Le M ρ ∨ M.le (q.rhs.eval M ρ) (q.lhs.eval M ρ)

inductive Certificate where
  | le (p : Rule)
  | eq (forward backward : Rule)
  | total
  deriving Repr

abbrev Faces := List Comparison

def replay (Γ : Ctx) (Φ : Faces) (q : Comparison) : Relation → Certificate → Bool
  | .le, .le p => p.scoped Γ.length && p.test (Φ.map Comparison.bound) q.lhs.poly q.rhs.poly
  | .eq, .eq p r => p.scoped Γ.length && r.scoped Γ.length &&
      p.test (Φ.map Comparison.bound) q.lhs.poly q.rhs.poly &&
      r.test (Φ.map Comparison.bound) q.rhs.poly q.lhs.poly
  | .cover, .total => decide (q.kind = .two)
  | _, _ => false

def verify (Γ : Ctx) (Φ : Faces) (q : Comparison) (rel : Relation) (c : Certificate) : Bool :=
  Φ.all (Comparison.checkBoth Γ) && q.checkBoth Γ && replay Γ Φ q rel c

structure Entails (Γ : Ctx) (Φ : Faces) (q : Comparison) (rel : Relation) : Prop where
  faces : ∀ f ∈ Φ, f.TypedBoth Γ
  goal : q.TypedBoth Γ
  valid : ∀ {α : Type u} (M : Model α) (ρ : Nat → α), M.Sorted Γ ρ →
    (∀ f ∈ Φ, f.Le M ρ) → rel.TrueAt M ρ q

variable {Φ : Faces} {q : Comparison} {rel : Relation} {c : Certificate}

theorem Comparison.checked (h : q.checkBoth Γ = true) : q.TypedBoth Γ :=
  ⟨check_sound (Bool.and_eq_true_iff.mp h).1, check_sound (Bool.and_eq_true_iff.mp h).2⟩

theorem verify_sound (ok : verify Γ Φ q rel c = true) : Entails.{u} Γ Φ q rel := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true] at ok
  have typed := Comparison.checked ok.1.2
  refine ⟨fun _ h => Comparison.checked (ok.1.1 _ h), typed, ?_⟩
  intro α A v sorted hs
  have r : Holds A v (Φ.map Comparison.bound) := by
    intro ab h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact hs f hf
  have test := ok.2
  cases rel <;> cases c <;> simp [replay] at test
  · exact Rule.sound r test.2
  · exact A.antisymm (Rule.sound r test.1.2) (Rule.sound r test.2)
  · obtain ⟨a, b⟩ := typed
    rw [test] at a b
    exact A.total (a.directed sorted) (b.directed sorted)

theorem Entails.subst (h : Entails.{u} Γ Φ q rel) (σ : Subst Δ Γ) :
    Entails.{u} Δ (Φ.map (Comparison.subst σ.term)) (q.subst σ.term) rel := by
  refine ⟨?_, ⟨h.goal.1.subst σ, h.goal.2.subst σ⟩, ?_⟩
  · intro f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    exact ⟨(h.faces _ ha).1.subst σ, (h.faces _ ha).2.subst σ⟩
  · intro α A v sorted hs
    have r := h.valid A (σ.pull A v) (σ.sorted sorted) (by
      intro a ha
      have e := hs _ (List.mem_map_of_mem (f := Comparison.subst σ.term) ha)
      simpa only [Comparison.Le, Comparison.subst, Term.eval_subst σ] using e)
    cases rel <;>
      simpa only [Relation.TrueAt, Comparison.Le, Comparison.subst, Term.eval_subst σ] using r

/-! ## A separating valuation

Take the diagonal of the Boolean square as the directed sublattice.
The two off-diagonal points cannot be compared in either direction.
-/

namespace Square

abbrev Point := Bool × Bool

private instance allPoints (p : Point → Prop) [DecidablePred p] :
    Decidable (∀ a, p a) :=
  decidable_of_iff (∀ i j : Bool, p (i, j)) ⟨fun h ⟨i, j⟩ => h i j, fun h i j => h (i, j)⟩

def model : Model Point where
  le p q := (p.1 = true → q.1 = true) ∧ (p.2 = true → q.2 = true)
  bot := (false, false)
  top := (true, true)
  inf p q := (p.1 && q.1, p.2 && q.2)
  sup p q := (p.1 || q.1, p.2 || q.2)
  refl := by decide
  trans := by decide
  antisymm := by decide
  low := by decide
  high := by decide
  distinct := by decide
  infL := by decide
  infR := by decide
  glb := by decide
  supL := by decide
  supR := by decide
  lub := by decide
  dist := by decide
  directed p := p.1 = p.2
  zero := rfl
  one := rfl
  meet := by decide
  join := by decide
  total := by decide

def assignment : Nat → Point
  | 0 => (true, false)
  | _ => (false, true)

def comparison : Comparison := ⟨.aux, .var 0, .var 1⟩

theorem separates : ¬Relation.cover.TrueAt model assignment comparison := by
  simp [Relation.TrueAt, Comparison.Le, comparison, Term.eval, Term.poly, Poly.eval, model, assignment]

theorem no_cover : ¬Entails.{0} [.aux, .aux] [] comparison .cover := by
  intro h
  apply separates
  apply h.valid model assignment
  · intro i hi
    rcases i with _|_|i <;> simp at hi
  · simp

theorem rejected (c : Certificate) :
    verify [.aux, .aux] [] comparison .cover c = false := by
  cases e : verify [.aux, .aux] [] comparison .cover c with
  | false => rfl
  | true => exact False.elim (no_cover (verify_sound e))

end Square

/-! ## Equations of the inclusion

Each equation has a checked certificate for arbitrary directed inputs.
A directed inequality can also be used as a face in the auxiliary sort.
-/

def same : Certificate := .eq .refl .refl

theorem incl_bot (Γ : Ctx) :
    Entails.{u} Γ [] ⟨.aux, .incl (.bot .two), .bot .aux⟩ .eq :=
  verify_sound (c := same) rfl

theorem incl_top (Γ : Ctx) :
    Entails.{u} Γ [] ⟨.aux, .incl (.top .two), .top .aux⟩ .eq :=
  verify_sound (c := same) rfl

theorem incl_inf (hx : Typed Γ .two x) (hy : Typed Γ .two y) :
    Entails.{u} Γ [] ⟨.aux, .incl (.inf x y), .inf (.incl x) (.incl y)⟩ .eq := by
  apply verify_sound (c := same)
  simp [verify, Comparison.checkBoth, check, hx.checked, hy.checked, replay, same, Rule.scoped,
    Rule.test, Term.poly]

theorem incl_sup (hx : Typed Γ .two x) (hy : Typed Γ .two y) :
    Entails.{u} Γ [] ⟨.aux, .incl (.sup x y), .sup (.incl x) (.incl y)⟩ .eq := by
  apply verify_sound (c := same)
  simp [verify, Comparison.checkBoth, check, hx.checked, hy.checked, replay, same, Rule.scoped,
    Rule.test, Term.poly]

theorem incl_le (hx : Typed Γ .two x) (hy : Typed Γ .two y) :
    Entails.{u} Γ [⟨.two, x, y⟩] ⟨.aux, .incl x, .incl y⟩ .le := by
  apply verify_sound (c := .le (.hyp 0))
  simp [verify, Comparison.checkBoth, check, hx.checked, hy.checked, replay, Rule.scoped,
    Rule.test, Term.poly, Comparison.bound]

/-! ## Shared fragment with the directed cube layer

Forget auxiliary slots to unit placeholders to keep variable positions.
A successful projection of a *directed* atom never reads these slots.
This bridge only covers terms in the intersection of the two signatures.
-/

def forgetAux (Γ : Ctx) : CubeCtx :=
  Γ.map fun k => match k with
    | .two => .interval
    | .aux => .unit

def project : Term → Option CubeTerm
  | .var i => some (.var i)
  | .bot .two => some .zero
  | .top .two => some .one
  | _ => none

theorem project_typed {t} (h : Typed Γ .two x) (e : project x = some t) :
    CubeTyping (forgetAux Γ) t .interval := by
  cases h with
  | var hv =>
    simp [project] at e
    subst t
    exact .var (by simp [forgetAux, hv])
  | bot => cases e; exact .zero
  | top => cases e; exact .one
  | inf | sup => contradiction

theorem directed_replay {a b} (ok : verify Γ Φ ⟨.two, x, y⟩ .cover c = true)
    (p : project x = some a) (r : project y = some b) :
    verifyTopeCert (forgetAux Γ) [] .leTotal (.disj (.le a b) (.le b a)) = true := by
  have sorted := (verify_sound.{0} ok).goal
  have ha := checkCubeTyping_complete (project_typed sorted.1 p)
  have hb := checkCubeTyping_complete (project_typed sorted.2 r)
  let ca := checkCubeTyping (forgetAux Γ) a .interval
  let cb := checkCubeTyping (forgetAux Γ) b .interval
  change (true && (((ca && cb) && (cb && ca)) &&
    ((decide (a = a ∧ b = b) && ca) && cb))) = true
  simp [ca, cb, ha, hb]

theorem directed_cover {a b} (ok : verify Γ Φ ⟨.two, x, y⟩ .cover c = true)
    (p : project x = some a) (r : project y = some b) :
    TopeEntails (forgetAux Γ) [] (.disj (.le a b) (.le b a)) :=
  verifyTopeCert_sound (directed_replay ok p r)

end RzkCore.MixedInterval
