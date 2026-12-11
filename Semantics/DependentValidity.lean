import Semantics.DependentTypes

/-!
# Local validity of the ordinary dependent rules

The clauses below use one partial interpretation at the given valuation and
height. `Formed` and `Typed` retain its actual witnesses, including over
extended telescopes. An interpreter supplies its equations for individual
raw constructors and for syntax substitution at the resolved inputs. The
equations fix *which* type or section is computed, without asserting any
judgment valid or presupposing a computation or congruence rule.

This is local to the given instances of the clauses. Producing the equations
uniformly for raw syntax (including overloaded terms and cumulativity) and
inducting over derivations is the separate integration problem in Hub #5.
-/

namespace Semantics

open RzkCore

def InterpretedContext.extend {M : SplitComprehensionCat} (G : InterpretedContext M)
    (A : M.Ty G.1) : InterpretedContext M := ⟨_, G.2.extend A⟩

namespace DecodedUniverses

variable {M : CCTTWithShapes} {P : Comprehension M.toSplitComprehensionCat}
  {n : Nat} (U : DecodedUniverses M P n) {Γ Δ : M.Ctx} {i j : Fin n} {X : M.Ty Γ}

/-- Raising a classifier uses the chosen code inclusion. -/
theorem small_lift (h : i.val ≤ j.val) (s : U.Small i X) : U.Small j X := by
  have t := U.decodeSmall j (U.universes.liftCode P h (U.classify i X s))
  rwa [U.decode_lift, U.decode_classify] at t

/-- The reindexed code classifies the pulled back type. No naturality
of the choice of names made by `classify` is needed. -/
theorem small_reindex (σ : M.Subst Δ Γ) (s : U.Small i X) : U.Small i (M.reindexTy σ X) := by
  have t := U.decodeSmall i (U.universes.reindexCode P σ (U.classify i X s))
  rwa [U.decode_reindex, U.decode_classify] at t

/-- Exactly the common-level closure law of `UniverseClosure.pi_small`
or `UniverseClosure.sigma_small`, on the actual chosen operation. -/
def BinarySmall (form : ∀ {Γ : M.Ctx} (A : M.Ty Γ), M.Ty (M.ext Γ A) → M.Ty Γ) : Prop :=
  ∀ {Γ : M.Ctx} (i : Fin n) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)),
    U.Small i A → U.Small i B → U.Small i (form A B)

/-- Identity uses the carrier's level, as in `UniverseClosure.identity_small`. -/
def IdentitySmall (D : IdentityTypes P) : Prop :=
  ∀ {Γ : M.Ctx} (i : Fin n) {A : M.Ty Γ} (a y : Section M.toSplitComprehensionCat A),
    U.Small i A → U.Small i (D.form a y)

/-- The extra closure needed for the ordinary Unit rule. -/
def UnitSmall (D : UnitFamily M.toSplitComprehensionCat) : Prop :=
  ∀ (Γ : M.Ctx) (i : Fin n), i.val = 0 → U.Small i (D.form Γ)

end DecodedUniverses

namespace PartialInterpretation

variable {M : CCTTWithShapes} {L : UniverseLimits} (I : PartialInterpretation M L)

/-- Formation at the actual evaluated classifier. -/
structure Formed (ctx : Context) (G : InterpretedContext M.toSplitComprehensionCat)
    (A : Expr) (l : Level) (X : M.Ty G.1) : Prop where
  ready : I.ContextReady ctx G
  type : I.interpType ctx G A = some X
  levelScope : l.WellScoped L.arity
  small : ∃ i : Fin L.height, i.val = l.eval L.valuation ∧ I.universes.Small i X

/-- A typed term with its precise interpreted section. -/
structure Typed (ctx : Context) (G : InterpretedContext M.toSplitComprehensionCat)
    (t A : Expr) {X : M.Ty G.1} (x : Section M.toSplitComprehensionCat X) : Prop where
  ready : I.ContextReady ctx G
  type : I.interpType ctx G A = some X
  term : I.TermDenotes ctx G X t x

variable {I} {ctx : Context} {G : InterpretedContext M.toSplitComprehensionCat}
  {A A' B B' a a' b b' f g p d y : Expr} {l k m : Level}
  {X : M.Ty G.1} {Y : M.Ty (M.ext G.1 X)}
  {x x' z z' : Section M.toSplitComprehensionCat X}

theorem Formed.valid (h : I.Formed ctx G A l X) : I.Valid (.isType ctx A l) :=
  ⟨G, h.ready, X, h.type, h.levelScope, h.small⟩

theorem Typed.valid (h : I.Typed ctx G a A x) : I.Valid (.hasType ctx a A) :=
  ⟨G, h.ready, X, h.type, x, h.term⟩

theorem Typed.transport {X' : M.Ty G.1} (h : I.Typed ctx G a A x) (e : X = X')
    (hB : I.interpType ctx G B = some X') : I.Typed ctx G a B (x.transport e) := by
  cases e
  exact ⟨h.ready, hB, h.term⟩

theorem Typed.conversion (ha : I.Typed ctx G a A x) (hb : I.Typed ctx G b A x')
    (e : x = x') : I.Valid (.convTerm ctx a b A) := by
  subst x'
  exact ⟨G, ha.ready, X, ha.type, x, ha.term, hb.term⟩

theorem Typed.equality (ha : I.Typed ctx G a A x) (hb : I.Typed ctx G b A x')
    (e : x = x') : I.Valid (.termEq ctx a b A) := ha.conversion hb e

theorem Typed.same (ha : I.Typed ctx G a A x) (hb : I.Typed ctx G b A x')
    (h : I.Valid (.termEq ctx a b A)) : x = x' :=
  I.term_eq_of_valid h ha.ready.1 ha.type ha.term hb.term

theorem Formed.equality {X' : M.Ty G.1} (h : I.Formed ctx G A l X)
    (hB : I.interpType ctx G B = some X') (e : X = X') : I.Valid (.typeEq ctx A B l) := by
  subst X'
  exact ⟨G, h.ready, X, h.type, hB, h.levelScope, h.small⟩

/-- The input bounds may differ. Lift both names to their evaluated
maximum before applying the common-level closure law. -/
theorem Formed.binaryAt (form : ∀ {Γ : M.Ctx} (T : M.Ty Γ), M.Ty (M.ext Γ T) → M.Ty Γ)
    (hA : I.Formed ctx G A l X) (hB : I.Formed (ctx.withTerm A) (G.extend X) B k Y)
    (hl : L.Allows (.max l k))
    (small : let i : Fin L.height := ⟨_, hl.2⟩
             I.universes.Small i X → I.universes.Small i Y → I.universes.Small i (form X Y))
    (hf : I.interpType ctx G f = some (form X Y)) :
    I.Formed ctx G f (.max l k) (form X Y) := by
  obtain ⟨i, hi, si⟩ := hA.small
  obtain ⟨j, hj, sj⟩ := hB.small
  let r : Fin L.height := ⟨_, hl.2⟩
  refine ⟨hA.ready, hf, hl.1, r, rfl, small (I.universes.small_lift ?_ si)
    (I.universes.small_lift ?_ sj)⟩
  · rw [hi]; exact Nat.le_max_left _ _
  · rw [hj]; exact Nat.le_max_right _ _

theorem piForm (D : DependentProducts I.comprehension) (small : I.universes.BinarySmall D.form)
    (hA : I.Formed ctx G A l X) (hB : I.Formed (ctx.withTerm A) (G.extend X) B k Y)
    (hl : L.Allows (.max l k)) (hf : I.interpType ctx G (.pi A B) = some (D.form X Y)) :
    I.Formed ctx G (.pi A B) (.max l k) (D.form X Y) :=
  hA.binaryAt D.form hB hl (small _ X Y) hf

theorem sigmaForm (D : DependentSums I.comprehension) (small : I.universes.BinarySmall D.form)
    (hA : I.Formed ctx G A l X) (hB : I.Formed (ctx.withTerm A) (G.extend X) B k Y)
    (hl : L.Allows (.max l k)) (hf : I.interpType ctx G (.sigma A B) = some (D.form X Y)) :
    I.Formed ctx G (.sigma A B) (.max l k) (D.form X Y) :=
  hA.binaryAt D.form hB hl (small _ X Y) hf

theorem idForm (D : IdentityTypes I.comprehension) (small : I.universes.IdentitySmall D)
    (hA : I.Formed ctx G A l X) (ha : I.Typed ctx G a A x) (_hb : I.Typed ctx G b A z)
    (hf : I.interpType ctx G (.id A a b) = some (D.form x z)) :
    I.Formed ctx G (.id A a b) l (D.form x z) := by
  obtain ⟨i, hi, si⟩ := hA.small
  exact ⟨ha.ready, hf, hA.levelScope, i, hi, small i x z si⟩

theorem unitForm (D : UnitFamily M.toSplitComprehensionCat) (small : I.universes.UnitSmall D)
    (h : I.ContextReady ctx G) (hl : L.Allows .zero)
    (hf : I.interpType ctx G .unitType = some (D.form G.1)) :
    I.Formed ctx G .unitType .zero (D.form G.1) :=
  ⟨h, hf, hl.1, ⟨_, hl.2⟩, rfl, small _ _ rfl⟩

/-- Pullback along the argument preserves the family's own classifier. -/
theorem familyAt (hB : I.Formed (ctx.withTerm A) (G.extend X) B k Y)
    (ha : I.Typed ctx G a A x)
    (subst : I.interpType ctx G (B.substTerm ctx.cubes (.single a)) = some (M.reindexTy x.val Y)) :
    I.Formed ctx G (B.substTerm ctx.cubes (.single a)) k (M.reindexTy x.val Y) := by
  obtain ⟨i, hi, si⟩ := hB.small
  exact ⟨ha.ready, subst, hB.levelScope, i, hi, I.universes.small_reindex x.val si⟩

section Products

variable (D : DependentProducts I.comprehension)
  {u v : Section M.toSplitComprehensionCat Y}

theorem piLam (hA : I.Formed ctx G A l X) (_hB : I.Formed (ctx.withTerm A) (G.extend X) B k Y)
    (hb : I.Typed (ctx.withTerm A) (G.extend X) b B u)
    (form : I.interpType ctx G (.pi A B) = some (D.form X Y))
    (lam : ∀ w, I.TermDenotes (ctx.withTerm A) (G.extend X) Y b w →
      I.interpOtherTerm ctx G (D.form X Y) (.lam A b) = some (D.intro w)) :
    I.Typed ctx G (.lam A b) (.pi A B) (D.intro u) :=
  ⟨hA.ready, form, lam u hb.term⟩

theorem piApp {s : Section M.toSplitComprehensionCat (D.form X Y)}
    (hf : I.Typed ctx G f (.pi A B) s) (ha : I.Typed ctx G a A x)
    (subst : I.interpType ctx G (B.substTerm ctx.cubes (.single a)) = some (M.reindexTy x.val Y))
    (app : ∀ t w, I.TermDenotes ctx G (D.form X Y) f t → I.TermDenotes ctx G X a w →
      I.interpOtherTerm ctx G (M.reindexTy w.val Y) (.app f a) = some (D.apply t w)) :
    I.Typed ctx G (.app f a) (B.substTerm ctx.cubes (.single a)) (D.apply s x) :=
  ⟨hf.ready, subst, app s x hf.term ha.term⟩

/-- Compare the actual application with the interpreted syntactic
substitution. The equation for the right side is term substitution. -/
theorem piBeta (hb : I.Typed (ctx.withTerm A) (G.extend X) b B u)
    (ha : I.Typed ctx G a A x)
    (lhs : I.Typed ctx G (.app (.lam A b) a) (B.substTerm ctx.cubes (.single a)) (D.apply (D.intro u) x))
    (subst : ∀ t w, I.TermDenotes (ctx.withTerm A) (G.extend X) Y b t → I.TermDenotes ctx G X a w →
      I.TermDenotes ctx G (M.reindexTy w.val Y) (b.substTerm ctx.cubes (.single a)) (I.comprehension.reindex w.val t)) :
    I.Valid (.convTerm ctx (.app (.lam A b) a) (b.substTerm ctx.cubes (.single a))
      (B.substTerm ctx.cubes (.single a))) :=
  lhs.conversion ⟨ha.ready, lhs.type, subst u x hb.term ha.term⟩ (D.beta u x)

theorem lamCongr (hb : I.Typed (ctx.withTerm A) (G.extend X) b B u)
    (hb' : I.Typed (ctx.withTerm A) (G.extend X) b' B v)
    (h : I.Valid (.termEq (ctx.withTerm A) b b' B))
    (left : I.Typed ctx G (.lam A b) (.pi A B) (D.intro u))
    (right : I.Typed ctx G (.lam A b') (.pi A B) (D.intro v)) :
    I.Valid (.termEq ctx (.lam A b) (.lam A b') (.pi A B)) :=
  left.equality right (congrArg D.intro (hb.same hb' h))

theorem appCongr {s t : Section M.toSplitComprehensionCat (D.form X Y)}
    (hf : I.Typed ctx G f (.pi A B) s) (hg : I.Typed ctx G g (.pi A B) t)
    (h : I.Valid (.termEq ctx f g (.pi A B))) (_ha : I.Typed ctx G a A x)
    (left : I.Typed ctx G (.app f a) (B.substTerm ctx.cubes (.single a)) (D.apply s x))
    (right : I.Typed ctx G (.app g a) (B.substTerm ctx.cubes (.single a)) (D.apply t x)) :
    I.Valid (.termEq ctx (.app f a) (.app g a) (B.substTerm ctx.cubes (.single a))) :=
  left.equality right (congrArg (fun t => D.apply t x) (hf.same hg h))

end Products

section Sums

variable (D : DependentSums I.comprehension)
  {u : Section M.toSplitComprehensionCat (M.reindexTy x.val Y)}
  {s : Section M.toSplitComprehensionCat (D.form X Y)}

theorem sigmaPair (hA : I.Formed ctx G A l X) (_hB : I.Formed (ctx.withTerm A) (G.extend X) B k Y)
    (ha : I.Typed ctx G a A x) (hb : I.Typed ctx G b (B.substTerm ctx.cubes (.single a)) u)
    (form : I.interpType ctx G (.sigma A B) = some (D.form X Y))
    (pair : ∀ w t, I.TermDenotes ctx G X a w → I.TermDenotes ctx G (M.reindexTy w.val Y) b t →
      I.interpOtherTerm ctx G (D.form X Y) (.pair a b) = some (D.pair ⟨w, t⟩)) :
    I.Typed ctx G (.pair a b) (.sigma A B) (D.pair (B := Y) ⟨x, u⟩) :=
  ⟨hA.ready, form, pair x u ha.term hb.term⟩

theorem sigmaFst (hp : I.Typed ctx G p (.sigma A B) s) (form : I.interpType ctx G A = some X)
    (fst : ∀ t, I.TermDenotes ctx G (D.form X Y) p t →
      I.interpOtherTerm ctx G X (.fst p) = some (D.fst t)) :
    I.Typed ctx G (.fst p) A (D.fst s) :=
  ⟨hp.ready, form, fst s hp.term⟩

theorem sigmaSnd (hp : I.Typed ctx G p (.sigma A B) s)
    (subst : I.interpType ctx G (B.substTerm ctx.cubes (.single (.fst p))) =
      some (M.reindexTy (D.fst s).val Y))
    (snd : ∀ t, I.TermDenotes ctx G (D.form X Y) p t →
      I.interpOtherTerm ctx G (M.reindexTy (D.fst t).val Y) (.snd p) = some (D.snd t)) :
    I.Typed ctx G (.snd p) (B.substTerm ctx.cubes (.single (.fst p))) (D.snd s) :=
  ⟨hp.ready, subst, snd s hp.term⟩

theorem sigmaFstBeta (ha : I.Typed ctx G a A x)
    (lhs : I.Typed ctx G (.fst (.pair a b)) A (D.fst (D.pair (B := Y) ⟨x, u⟩))) :
    I.Valid (.convTerm ctx (.fst (.pair a b)) a A) :=
  lhs.conversion ha (D.fst_beta _)

/-- The first projection computation provides the transport for the second
component. This keeps the exact raw result annotation of `sigmaSndConvert`. -/
theorem sigmaSndConvert (hb : I.Typed ctx G b (B.substTerm ctx.cubes (.single a)) u)
    (form : I.interpType ctx G (B.substTerm ctx.cubes (.single (.fst (.pair a b)))) =
      some (M.reindexTy (D.fst (D.pair (B := Y) ⟨x, u⟩)).val Y)) :
    I.Typed ctx G b (B.substTerm ctx.cubes (.single (.fst (.pair a b))))
      (u.transport (congrArg (fun w : Section M.toSplitComprehensionCat X => M.reindexTy w.val Y)
        (D.fst_beta (B := Y) ⟨x, u⟩)).symm) :=
  hb.transport _ form

theorem sigmaSndBeta (hb : I.Typed ctx G b (B.substTerm ctx.cubes (.single a)) u)
    (lhs : I.Typed ctx G (.snd (.pair a b)) (B.substTerm ctx.cubes (.single (.fst (.pair a b))))
      (D.snd (D.pair (B := Y) ⟨x, u⟩))) :
    I.Valid (.convTerm ctx (.snd (.pair a b)) b (B.substTerm ctx.cubes (.single (.fst (.pair a b))))) := by
  refine lhs.conversion (sigmaSndConvert D hb lhs.type) ?_
  have h := D.snd_beta (B := Y) ⟨x, u⟩
  let e := congrArg (fun w : Section M.toSplitComprehensionCat X => M.reindexTy w.val Y)
    (D.fst_beta (B := Y) ⟨x, u⟩)
  exact (Section.transport_trans e e.symm _).symm.trans (congrArg (Section.transport e.symm) h)

end Sums

section Identities

variable (D : IdentityTypes I.comprehension)

theorem idRefl (_hA : I.Formed ctx G A l X) (ha : I.Typed ctx G a A x)
    (form : I.interpType ctx G (.id A a a) = some (D.form x x))
    (refl : ∀ w, I.TermDenotes ctx G X a w →
      I.interpOtherTerm ctx G (D.form w w) (.refl a) = some (D.refl w)) :
    I.Typed ctx G (.refl a) (.id A a a) (D.refl x) :=
  ⟨ha.ready, form, refl x ha.term⟩

/-- The second binder is over the extended telescope at the original
carrier's level. The left endpoint is weakened and the right one generic. -/
theorem pathBinderForm (small : I.universes.IdentitySmall D) (hA : I.Formed ctx G A l X)
    (_ha : I.Typed ctx G a A x) (h : I.ContextReady (ctx.withTerm A) (G.extend X))
    (form : I.interpType (ctx.withTerm A) (G.extend X) (A.pathBinder a) = some (D.pathBinder x)) :
    I.Formed (ctx.withTerm A) (G.extend X) (A.pathBinder a) l (D.pathBinder x) := by
  obtain ⟨i, hi, si⟩ := hA.small
  exact ⟨h, form, hA.levelScope, i, hi, small i _ _ (I.universes.small_reindex (M.proj X) si)⟩

variable {D} (J : BasedElimination D) {Z : M.Ty (D.PathContext x)}
  {w : Section M.toSplitComprehensionCat (D.form x z)}
  {v : Section M.toSplitComprehensionCat (M.reindexTy (D.pathTuple x x (D.refl x)) Z)}

/-- The classifier of the result comes from the motive, independently
of the classifier of the path binder. -/
theorem motiveAt (hB : I.Formed (ctx.withPath A a) ((G.extend X).extend (D.pathBinder x)) B k Z)
    (_hy : I.Typed ctx G y A z) (hp : I.Typed ctx G p (.id A a y) w)
    (subst : I.interpType ctx G (B.substTerm ctx.cubes (.forPath y p)) =
      some (M.reindexTy (D.pathTuple x z w) Z)) :
    I.Formed ctx G (B.substTerm ctx.cubes (.forPath y p)) k (M.reindexTy (D.pathTuple x z w) Z) := by
  obtain ⟨i, hi, si⟩ := hB.small
  exact ⟨hp.ready, subst, hB.levelScope, i, hi, I.universes.small_reindex _ si⟩

theorem idElim (_hA : I.Formed ctx G A l X) (ha : I.Typed ctx G a A x)
    (_hpath : I.Formed (ctx.withTerm A) (G.extend X) (A.pathBinder a) l (D.pathBinder x))
    (hB : I.Formed (ctx.withPath A a) ((G.extend X).extend (D.pathBinder x)) B k Z)
    (hd : I.Typed ctx G d (B.substTerm ctx.cubes (.forPath a (.refl a))) v)
    (hy : I.Typed ctx G y A z) (hp : I.Typed ctx G p (.id A a y) w)
    (subst : I.interpType ctx G (B.substTerm ctx.cubes (.forPath y p)) =
      some (M.reindexTy (D.pathTuple x z w) Z))
    (elim : ∀ t r q, I.TermDenotes ctx G X a x →
      I.TermDenotes ctx G (M.reindexTy (D.pathTuple x x (D.refl x)) Z) d t →
      I.TermDenotes ctx G X y r → I.TermDenotes ctx G (D.form x r) p q →
      I.interpOtherTerm ctx G (M.reindexTy (D.pathTuple x r q) Z) (.idElim A a B d y p) =
        some (J.apply x Z t r q)) :
    I.Typed ctx G (.idElim A a B d y p) (B.substTerm ctx.cubes (.forPath y p)) (J.apply x Z v z w) :=
  ⟨ha.ready, (motiveAt hB hy hp subst).type, elim v z w ha.term hd.term hy.term hp.term⟩

theorem idBeta (hd : I.Typed ctx G d (B.substTerm ctx.cubes (.forPath a (.refl a))) v)
    (lhs : I.Typed ctx G (.idElim A a B d a (.refl a)) (B.substTerm ctx.cubes (.forPath a (.refl a)))
      (J.apply x Z v x (D.refl x))) :
    I.Valid (.convTerm ctx (.idElim A a B d a (.refl a)) d (B.substTerm ctx.cubes (.forPath a (.refl a)))) :=
  lhs.conversion hd (J.beta x Z v)

end Identities

theorem unitIntro (D : UnitFamily M.toSplitComprehensionCat)
    (h : I.Formed ctx G .unitType .zero (D.form G.1))
    (element : I.interpOtherTerm ctx G (D.form G.1) .unit = some (D.element G.1)) :
    I.Typed ctx G .unit .unitType (D.element G.1) :=
  ⟨h.ready, h.type, element⟩

/-- Unit's computational rule in the initial kernel is typed uniqueness. -/
theorem unitEta (D : UnitFamily M.toSplitComprehensionCat)
    {t : Section M.toSplitComprehensionCat (D.form G.1)}
    (ht : I.Typed ctx G a .unitType t)
    (element : I.interpOtherTerm ctx G (D.form G.1) .unit = some (D.element G.1)) :
    I.Valid (.convTerm ctx a .unit .unitType) :=
  ht.conversion ⟨ht.ready, ht.type, element⟩ (D.unique t)

section Congruence

variable {X' : M.Ty G.1} {Y' : M.Ty (M.ext G.1 X')}

/-- Recover the primitive comparison included in a classified equality. -/
theorem convType_of_typeEq (h : I.Valid (.typeEq ctx A A' l)) :
    I.Valid (.convType ctx A A') := by
  obtain ⟨G, hG, T, hT, hT', _⟩ := h
  exact ⟨G, hG, T, hT, hT'⟩

/-- The right family is interpreted in its own extension. The raw
comparison is in the left one, so we need the interpreter's change of
annotation equation for the same semantic binder. -/
structure BinderInterpretation (I : PartialInterpretation M L)
    (ctx : Context) (G : InterpretedContext M.toSplitComprehensionCat)
    (A A' B B' : Expr) (l : Level) {X X' : M.Ty G.1}
    (Y : M.Ty (M.ext G.1 X)) (Y' : M.Ty (M.ext G.1 X')) : Prop where
  domain : I.Formed ctx G A l X
  domain' : I.interpType ctx G A' = some X'
  family : I.interpType (ctx.withTerm A) (G.extend X) B = some Y
  family' : I.interpType (ctx.withTerm A') (G.extend X') B' = some Y'
  ext : I.interpCtx (ctx.withTerm A) = some (G.extend X)
  change : I.interpType ctx G A' = some X →
    I.interpType (ctx.withTerm A) (G.extend X) B' =
    I.interpType (ctx.withTerm A') (G.extend X) B'

theorem BinderInterpretation.binaryCongr (h : I.BinderInterpretation ctx G A A' B B' l Y Y')
    (form : ∀ {Γ : M.Ctx} (T : M.Ty Γ), M.Ty (M.ext Γ T) → M.Ty Γ)
    (eA : I.Valid (.convType ctx A A')) (eB : I.Valid (.convType (ctx.withTerm A) B B')) :
    form X Y = form X' Y' := by
  have e := I.type_eq_of_valid eA h.domain.ready.1 h.domain.type h.domain'
  cases e
  exact congrArg (form X) (I.type_eq_of_valid eB h.ext h.family ((h.change h.domain').trans h.family'))

theorem piCongr (D : DependentProducts I.comprehension)
    (h : I.BinderInterpretation ctx G A A' B B' l Y Y')
    (left : I.Formed ctx G (.pi A B) m (D.form X Y))
    (right : I.Formed ctx G (.pi A' B') k (D.form X' Y'))
    (eA : I.Valid (.convType ctx A A')) (eB : I.Valid (.convType (ctx.withTerm A) B B')) :
    I.Valid (.convType ctx (.pi A B) (.pi A' B')) :=
  convType_of_typeEq (left.equality right.type (h.binaryCongr D.form eA eB))

theorem piTypeCongr (D : DependentProducts I.comprehension)
    (h : I.BinderInterpretation ctx G A A' B B' l Y Y')
    (left : I.Formed ctx G (.pi A B) m (D.form X Y))
    (right : I.Formed ctx G (.pi A' B') m (D.form X' Y'))
    (eA : I.Valid (.typeEq ctx A A' l)) (eB : I.Valid (.typeEq (ctx.withTerm A) B B' k)) :
    I.Valid (.typeEq ctx (.pi A B) (.pi A' B') m) :=
  left.equality right.type (h.binaryCongr D.form (convType_of_typeEq eA) (convType_of_typeEq eB))

theorem sigmaCongr (D : DependentSums I.comprehension)
    (h : I.BinderInterpretation ctx G A A' B B' l Y Y')
    (left : I.Formed ctx G (.sigma A B) m (D.form X Y))
    (right : I.Formed ctx G (.sigma A' B') m (D.form X' Y'))
    (eA : I.Valid (.typeEq ctx A A' l)) (eB : I.Valid (.typeEq (ctx.withTerm A) B B' k)) :
    I.Valid (.typeEq ctx (.sigma A B) (.sigma A' B') m) :=
  left.equality right.type (h.binaryCongr D.form (convType_of_typeEq eA) (convType_of_typeEq eB))

theorem familyCongr (hB : I.Formed (ctx.withTerm A) (G.extend X) B k Y)
    (ha : I.Typed ctx G a A x) (hb : I.Typed ctx G b A z)
    (h : I.Valid (.convTerm ctx a b A))
    (left : I.interpType ctx G (B.substTerm ctx.cubes (.single a)) = some (M.reindexTy x.val Y))
    (right : I.interpType ctx G (B.substTerm ctx.cubes (.single b)) = some (M.reindexTy z.val Y)) :
    I.Valid (.convType ctx (B.substTerm ctx.cubes (.single a)) (B.substTerm ctx.cubes (.single b))) :=
  convType_of_typeEq ((familyAt hB ha left).equality right
    (congrArg (fun t : Section M.toSplitComprehensionCat X => M.reindexTy t.val Y)
      (ha.same hb h)))

theorem familyTypeCongr (hB : I.Formed (ctx.withTerm A) (G.extend X) B k Y)
    (ha : I.Typed ctx G a A x) (hb : I.Typed ctx G b A z)
    (h : I.Valid (.termEq ctx a b A))
    (left : I.interpType ctx G (B.substTerm ctx.cubes (.single a)) = some (M.reindexTy x.val Y))
    (right : I.interpType ctx G (B.substTerm ctx.cubes (.single b)) = some (M.reindexTy z.val Y)) :
    I.Valid (.typeEq ctx (B.substTerm ctx.cubes (.single a)) (B.substTerm ctx.cubes (.single b)) k) :=
  (familyAt hB ha left).equality right
    (congrArg (fun t : Section M.toSplitComprehensionCat X => M.reindexTy t.val Y)
      (ha.same hb h))

theorem idCongr (D : IdentityTypes I.comprehension)
    (hA : I.Formed ctx G A l X) (hA' : I.interpType ctx G A' = some X')
    (ha : I.Typed ctx G a A x) (ha' : I.Typed ctx G a' A x')
    (hb : I.Typed ctx G b A z) (hb' : I.Typed ctx G b' A z')
    (eA : I.Valid (.typeEq ctx A A' l))
    (ea : I.Valid (.termEq ctx a a' A)) (eb : I.Valid (.termEq ctx b b' A))
    (left : I.Formed ctx G (.id A a b) l (D.form x z))
    (right : ∀ (t r : Section M.toSplitComprehensionCat X'), I.TermDenotes ctx G X' a' t →
      I.TermDenotes ctx G X' b' r → I.interpType ctx G (.id A' a' b') = some (D.form t r)) :
    I.Valid (.typeEq ctx (.id A a b) (.id A' a' b') l) := by
  have e := I.type_eq_of_valid (convType_of_typeEq eA) hA.ready.1 hA.type hA'
  cases e
  apply left.equality (right x' z' ha'.term hb'.term)
  rw [ha.same ha' ea, hb.same hb' eb]

end Congruence
end PartialInterpretation
end Semantics
