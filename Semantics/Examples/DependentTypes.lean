import Semantics.DependentValidity

/-!
# A local interpretation in ordinary families

The sections really vary with their arguments. We test the polymorphic
identity, a dependent pair over a variable code and based elimination with
a varying motive. The small collection of codes here suffices for these
examples. It does not claim global universe closure or Reedy semantics.
-/

namespace Semantics.Examples.DependentTypes

open RzkCore PartialInterpretation

private def families : SplitComprehensionCat where
  Ctx := Type
  Subst Γ Δ := Γ → Δ
  idSubst _ x := x
  compSubst τ σ x := τ (σ x)
  comp_id _ := rfl
  id_comp _ := rfl
  comp_assoc _ _ _ := rfl
  Ty Γ := Γ → Type
  TyHom A B := ∀ x, A x → B x
  idTyHom _ _ a := a
  compTyHom g f x a := g x (f x a)
  reindexTy σ A x := A (σ x)
  reindexTy_id _ := rfl
  reindexTy_comp _ _ _ := rfl
  ext _ A := Sigma fun x => A x
  proj _ := Sigma.fst

private def model : CCTTWithShapes where
  toSplitComprehensionCat := families
  Shape _ := Unit
  Restrict A _ := A
  restrictForget A _ := families.idTyHom A
  reindexShape _ φ := φ
  reindexRestrict _ _ _ := rfl

private theorem sigma_transport {Δ : Type} {A : Δ → Type} (x : Sigma A) {y : Δ} (h : x.1 = y) :
    (⟨y, Eq.mp (congrArg A h) x.2⟩ : Sigma A) = x := by
  cases h
  rfl

private theorem square_lift_eq {Γ Δ : Type} (A : Δ → Type) (σ : Γ → Δ)
    (g : Sigma (fun x => A (σ x))) (δ : Γ) (f : Sigma A)
    (h : f.1 = σ δ) (hproj : g.1 = δ) (hmap : (⟨σ g.1, g.2⟩ : Sigma A) = f) :
    g = ⟨δ, Eq.mp (congrArg A h) f.2⟩ := by
  subst δ
  subst f
  cases g
  rfl

private def square {Γ Δ : Type} (σ : Γ → Δ) (A : Δ → Type) :
    ComprehensionSquare families σ A where
  map x := ⟨σ x.1, x.2⟩
  commutes := rfl
  lift δ f h := ⟨fun x => ⟨δ x, Eq.mp (congrArg (fun y => A y)
    (show (f x).1 = σ (δ x) from congrFun h x)) (f x).2⟩, rfl, by
    funext x
    exact sigma_transport (f x) (congrFun h x)⟩
  lift_unique δ f h g hproj hmap := by
    funext x
    exact square_lift_eq (fun y => A y) σ (g x) (δ x) (f x) (congrFun h x)
      (congrFun hproj x) (congrFun hmap x)

private def P : Comprehension families where
  square := square
  square_id _ := rfl
  square_comp _ _ _ := rfl
  typeMap f x := ⟨x.1, f x.1 x.2⟩
  typeMap_proj _ := rfl
  typeMap_id _ := rfl
  typeMap_comp _ _ := rfl

private abbrev Sec {Γ : Type} (X : Γ → Type) := Section families (Γ := Γ) X

private def sectionOf {Γ : Type} {X : Γ → Type} (f : ∀ x, X x) : Sec X :=
  ⟨fun x => ⟨x, f x⟩, rfl⟩

private def read {Γ : Type} {X : Γ → Type} (s : Sec X) (x : Γ) : X x :=
  Eq.mp (congrArg X (show (s.val x).1 = x from congrFun s.property x)) (s.val x).2

private theorem section_read {Γ : Type} {X : Γ → Type} (s : Sec X) :
    sectionOf (read s) = s := by
  apply Subtype.ext
  funext x
  exact sigma_transport (s.val x) (congrFun s.property x)

private def products : DependentProducts P where
  form X Y x := ∀ a : X x, Y ⟨x, a⟩
  intro b := sectionOf fun x a => read b ⟨x, a⟩
  body f := sectionOf fun x => read f x.1 x.2
  body_intro b := section_read b
  intro_body f := section_read f
  form_reindex := by intros; rfl
  body_reindex := by intros; rfl

private def pairs {Γ : Type} {X : Γ → Type} {Y : Sigma X → Type}
    (a : Sec X) (b : Sec fun x => Y (a.val x)) :
    Sec (fun x => Σ w : X x, Y ⟨x, w⟩) :=
  sectionOf fun x => ⟨read a x, Eq.mp (congrArg Y (congrFun
    (congrArg Subtype.val (section_read a).symm) x)) (read b x)⟩

private def sums : DependentSums P where
  form X Y x := Σ a : X x, Y ⟨x, a⟩
  pair ab := pairs ab.1 ab.2
  components p := ⟨sectionOf fun x => (read p x).1, sectionOf fun x => (read p x).2⟩
  components_pair ab := by
    obtain ⟨a, b⟩ := ab
    have e := section_read a
    generalize read a = f at e
    subst a
    have e := section_read b
    generalize read b = g at e
    subst b
    rfl
  pair_components p := section_read p
  form_reindex := by intros; rfl
  components_reindex := by intros; rfl

private def unitFamily : UnitFamily families where
  form _ _ := Unit
  element _ := sectionOf fun _ => ()
  unique a := (section_read a).symm
  form_reindex _ := rfl

private def identity : IdentityTypes P where
  form a y x := PLift (read a x = read y x)
  refl a := sectionOf fun _ => ⟨rfl⟩
  form_reindex := by intros; rfl
  refl_reindex := by intros; rfl

private theorem at_refl {Γ : Type} {X : Γ → Type} (a : Sec X) (x : identity.PathContext a) :
    identity.pathTuple a a (identity.refl a) x.1.1 = x := by
  have e := section_read a
  generalize read a = f at e
  subst a
  obtain ⟨⟨x, y⟩, ⟨h⟩⟩ := x
  change f x = y at h
  subst y
  rfl

private def inductionOp : BasedElimination identity where
  extend a B d := sectionOf fun x => Eq.mp (congrArg B (at_refl a x)) (read d x.1.1)
  extend_refl a B d := by
    have e := section_read a
    generalize read a = f at e
    subst a
    exact section_read d
  extension_reindex := by
    intro Γ Δ σ X a B d
    have e := section_read a
    generalize read a = f at e
    subst a
    apply Subtype.ext
    funext x
    obtain ⟨⟨x, y⟩, ⟨h⟩⟩ := x
    change f (σ x) = y at h
    subst y
    rfl

/-- The codes needed for the polymorphic identity, its total space,
and the path binder. -/
private inductive Name where
  | one
  | two
  | endo (n : Name)

private def el : Name → Type
  | .one => Unit
  | .two => Bool
  | .endo n => el n → el n

private def fiber (n : Name) := el n → el n

private inductive High where
  | low (n : Name)
  | univ
  | pi
  | sigma
  | path (a b : Name)

private def elHigh : High → Type
  | .low n => el n
  | .univ => Name
  | .pi => ∀ n : Name, fiber n
  | .sigma => Sigma fiber
  | .path a b => PLift (a = b)

private def Names : Fin 2 → Type
  | 0 => Name
  | 1 => High

private def decode : (i : Fin 2) → Names i → Type
  | 0 => el
  | 1 => elHigh

private def includeName : ∀ {i j : Fin 2}, i.val ≤ j.val → Names i → Names j
  | 0, 0, _ => id
  | 0, 1, _ => High.low
  | 1, 1, _ => id

private def stack : StableUniverseStack model 2 where
  stack :=
    { univCode := fun i _ => Names i
      liftCode := fun h _ => includeName h }
  reindexType _ _ := rfl

private def lower (i j : Fin 2) (h : i.val < j.val) : Names j := by
  have e : j = 1 := by omega
  rw [e]
  exact High.univ

private def decoded (i : Fin 2) {Γ : Type} (a : stack.Code Γ i) (x : Γ) :=
  decode i (a.val x).2

private theorem splitTwo (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private noncomputable def universes : DecodedUniverses model P 2 where
  universes := stack
  Small := fun i X => ∃ c, decoded i c = X
  decode := fun i c => decoded i c
  decodeSmall := fun _ c => ⟨c, rfl⟩
  classify := fun _ _ h => Classical.choose h
  decode_classify := fun _ _ h => Classical.choose_spec h
  lowerCode i j h := sectionOf fun _ => lower i j h
  decode_lowerCode i j h := by
    rcases splitTwo i with rfl | rfl <;> rcases splitTwo j with rfl | rfl <;> first | rfl | contradiction
  reindex_lowerCode _ _ _ _ := rfl
  lift_id i a := by rcases splitTwo i with rfl | rfl <;> rfl
  lift_comp := by
    intro Γ i j k h h' c
    rcases splitTwo i with rfl | rfl <;> rcases splitTwo j with rfl | rfl <;>
      rcases splitTwo k with rfl | rfl <;> first | rfl | contradiction
  decode_lift := by
    intro Γ i j h c
    rcases splitTwo i with rfl | rfl <;> rcases splitTwo j with rfl | rfl <;> first | rfl | contradiction
  decode_reindex _ _ _ := rfl
  reindex_lift := by intros; rfl

/-! In the context of a single code `a`, let `B(n) = n → n`.
The application and the second projection both live in `B(a)`. The
motive for J is `B(y)`, weakened under the path binder. -/

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def A : Expr := .univ .zero
private def a : Expr := .var 0
private def B : Expr := .pi (.var 0) (.var 1)
private def b : Expr := .lam (.var 0) (.var 0)
private def motive : Expr := .pi (.var 1) (.var 2)
private def ctx : Context := ⟨[], [], [(.id, A)]⟩

private def G : InterpretedContext families := ⟨_, .extend (.base Unit) (fun _ => Name)⟩
private def X : families.Ty G.1 := fun _ => Name
private def Y : families.Ty (families.ext G.1 X) := fun t => fiber t.2
private def x : Sec X := sectionOf fun t => t.2
private def u : Sec Y := sectionOf fun _ => id
private def v : Sec (families.reindexTy x.val Y) := P.reindex x.val u
private def Z : families.Ty (identity.PathContext x) := fun t => fiber t.1.2
private def ab : PairSections (M := families) X Y := ⟨x, v⟩
private def G₁ := G.extend X
private def G₂ := G₁.extend (identity.pathBinder x)

private noncomputable def atKey {α : Type _} {β : α → Type _} (key : α) (val : β key)
    (query : α) : Option (β query) := by
  classical
  exact if e : key = query then some (e ▸ val) else none

private theorem atKey_self {α : Type _} {β : α → Type _} (key : α) (val : β key) :
    atKey key val key = some val := by simp [atKey]

private abbrev Key := Σ H : InterpretedContext families, families.Ty H.1

private theorem typeEntry (H : InterpretedContext families) (T : families.Ty H.1) :
    @atKey (InterpretedContext families) (fun K => families.Ty K.1) H T H = some T :=
  @atKey_self (InterpretedContext families) (fun K => families.Ty K.1) H T

private theorem termEntry (H : InterpretedContext families) {T : families.Ty H.1} (t : Sec T) :
    @atKey Key (fun K => Section families K.2) ⟨H, T⟩ t ⟨H, T⟩ = some t :=
  @atKey_self Key (fun K => Section families K.2) ⟨H, T⟩ t

private noncomputable def I : PartialInterpretation model limits where
  comprehension := P
  universes := universes
  interpCtx c :=
    if c = ctx then some G else if c = ctx.withTerm A then some G₁
    else if c = ctx.withPath A a then some G₂ else none
  interpType c H T :=
    let lookup := @atKey (InterpretedContext families) (fun K => families.Ty K.1)
    if T = A then some (fun _ => Name)
    else if T = .unitType then some (fun _ => Unit)
    else if T = B then
      if c = ctx.withTerm A then lookup G₁ Y H else lookup G (families.reindexTy x.val Y) H
    else if T = .pi A B then lookup G (products.form X Y) H
    else if T = .sigma A B then lookup G (sums.form X Y) H
    else if T = B.substTerm ctx.cubes (.single (.fst (.pair a b))) then
      lookup G (families.reindexTy (sums.fst (sums.pair ab)).val Y) H
    else if T = .id A a a then lookup G (identity.form x x) H
    else if T = A.pathBinder a then lookup G₁ (identity.pathBinder x) H
    else if T = motive then lookup G₂ Z H else none
  interpOtherTerm c H T t :=
    let lookup := @atKey Key (fun K => Section families K.2)
    if t = b then
      if c = ctx.withTerm A then lookup ⟨G₁, Y⟩ u ⟨H, T⟩ else lookup ⟨G, _⟩ v ⟨H, T⟩
    else if t = .unit then lookup ⟨G, _⟩ (unitFamily.element G.1) ⟨H, T⟩
    else if t = .lam A b then lookup ⟨G, _⟩ (products.intro u) ⟨H, T⟩
    else if t = .app (.lam A b) a then lookup ⟨G, _⟩ (products.apply (products.intro u) x) ⟨H, T⟩
    else if t = .pair a b then lookup ⟨G, _⟩ (sums.pair ab) ⟨H, T⟩
    else if t = .fst (.pair a b) then lookup ⟨G, _⟩ (sums.fst (sums.pair ab)) ⟨H, T⟩
    else if t = .snd (.pair a b) then lookup ⟨G, _⟩ (sums.snd (sums.pair ab)) ⟨H, T⟩
    else if t = .refl a then lookup ⟨G, _⟩ (identity.refl x) ⟨H, T⟩
    else if t = .idElim A a motive b a (.refl a) then
      lookup ⟨G, _⟩ (inductionOp.apply x Z v x (identity.refl x)) ⟨H, T⟩
    else none
  interpCoercion _ _ _ _ _ := none

private theorem ready : I.ContextReady ctx G := by
  have h : CheckedContext limits ⟨[], [], []⟩ := .boundedContext rfl .nil
  exact ⟨rfl, .extendContext h (.univForm h ⟨trivial, by decide⟩) rfl, rfl⟩

private theorem ready₁ : I.ContextReady (ctx.withTerm A) G₁ :=
  ⟨rfl, .extendContext ready.2.1 (.univForm ready.2.1 ⟨trivial, by decide⟩) rfl, rfl⟩

private theorem carrier : I.Formed ctx G A (.succ .zero) X :=
  ⟨ready, rfl, trivial, (1 : Fin 2), rfl, sectionOf (X := fun _ => High) (fun _ => High.univ), rfl⟩

private theorem arg : I.Typed ctx G a A x := ⟨ready, rfl, rfl⟩

private theorem family : I.Formed (ctx.withTerm A) G₁ B (.max .zero .zero) Y :=
  ⟨ready₁, typeEntry G₁ Y, ⟨trivial, trivial⟩, (0 : Fin 2), rfl,
    sectionOf (X := fun _ => Name) (fun t => Name.endo t.2), rfl⟩

private theorem body : I.Typed (ctx.withTerm A) G₁ b B u :=
  ⟨ready₁, family.type, termEntry G₁ u⟩

private theorem method : I.Typed ctx G b B v :=
  ⟨ready, typeEntry G (families.reindexTy x.val Y), termEntry G v⟩

private def large : Level := .max (.succ .zero) (.max .zero .zero)
private theorem allowed : limits.Allows large := ⟨⟨trivial, trivial, trivial⟩, by decide⟩

-- The carrier is classified at one and the family at zero. These
-- two instances supply the local closure code at the evaluated maximum.
example : I.Valid (.isType ctx (.pi A B) large) := by
  apply Formed.valid (G := G) (X := products.form X Y)
  refine Formed.binaryAt (I := I) (f := .pi A B) products.form carrier family allowed ?_
    (typeEntry G (products.form X Y))
  exact fun _ _ => ⟨sectionOf (X := fun _ => High) (fun _ => High.pi), rfl⟩

example : I.Valid (.isType ctx (.sigma A B) large) := by
  apply Formed.valid (G := G) (X := sums.form X Y)
  refine Formed.binaryAt (I := I) (f := .sigma A B) sums.form carrier family allowed ?_ (typeEntry G (sums.form X Y))
  exact fun _ _ => ⟨sectionOf (X := fun _ => High) (fun _ => High.sigma), rfl⟩

private theorem funTerm : I.Typed ctx G (.lam A b) (.pi A B) (products.intro u) := by
  apply piLam (I := I) products carrier family body (typeEntry G (products.form X Y))
  intro w hw
  cases I.termDenotes_unique body.term hw
  exact termEntry G (products.intro u)

private theorem evalTerm : I.Typed ctx G (.app (.lam A b) a) B (products.apply (products.intro u) x) := by
  refine piApp (I := I) products funTerm arg method.type ?_
  intro t w ht hw
  cases I.termDenotes_unique funTerm.term ht
  cases I.termDenotes_unique arg.term hw
  exact termEntry G (products.apply (products.intro u) x)

example : I.Valid (.hasType ctx (.app (.lam A b) a) B) := evalTerm.valid

example : I.Valid (.convTerm ctx (.app (.lam A b) a) b B) := by
  refine piBeta (I := I) products body arg evalTerm ?_
  intro t w ht hw
  cases I.termDenotes_unique body.term ht
  cases I.termDenotes_unique arg.term hw
  exact method.term

private theorem pairTerm : I.Typed ctx G (.pair a b) (.sigma A B) (sums.pair ab) := by
  refine sigmaPair (I := I) sums carrier family arg method (typeEntry G (sums.form X Y)) ?_
  intro w t hw ht
  cases I.termDenotes_unique arg.term hw
  cases I.termDenotes_unique method.term ht
  exact termEntry G (sums.pair ab)

private def result := B.substTerm ctx.cubes (.single (.fst (.pair a b)))

private theorem first : I.Typed ctx G (.fst (.pair a b)) A (sums.fst (sums.pair ab)) := by
  refine sigmaFst (I := I) sums pairTerm arg.type ?_
  intro t ht
  cases I.termDenotes_unique pairTerm.term ht
  exact termEntry G (sums.fst (sums.pair ab))

private theorem second : I.Typed ctx G (.snd (.pair a b)) result (sums.snd (sums.pair ab)) := by
  refine sigmaSnd (I := I) sums pairTerm (typeEntry G (families.reindexTy (sums.fst (sums.pair ab)).val Y)) ?_
  intro t ht
  cases I.termDenotes_unique pairTerm.term ht
  exact termEntry G (sums.snd (sums.pair ab))

example : I.Valid (.hasType ctx (.snd (.pair a b)) result) := second.valid
example : I.Valid (.convTerm ctx (.fst (.pair a b)) a A) := sigmaFstBeta (I := I) sums arg first
example : I.Valid (.convTerm ctx (.snd (.pair a b)) b result) := sigmaSndBeta (I := I) sums method second

-- After projection the fiber can have one endomorphism or at least two.
private def projected := families.reindexTy (sums.fst (sums.pair ab)).val Y
example (f g : projected ⟨(), Name.one⟩) : f = g := by
  funext t
  rfl
example : ∃ f g : projected ⟨(), Name.two⟩, f ≠ g :=
  ⟨id, Bool.not, fun e => by have := congrFun e true; contradiction⟩

example : read (products.apply (products.intro u) x) ⟨(), Name.two⟩ false = false := rfl
example : read (sums.snd (sums.pair ab)) ⟨(), Name.two⟩ true = true := rfl

private theorem pathType : I.Formed (ctx.withTerm A) G₁ (A.pathBinder a) (.succ .zero)
    (identity.pathBinder x) :=
  ⟨ready₁, typeEntry G₁ (identity.pathBinder x), trivial, (1 : Fin 2), rfl,
    sectionOf (X := fun _ => High) (fun t => High.path t.1.2 t.2), rfl⟩

private theorem hpath : Derivable limits (.isType (ctx.withTerm A) (A.pathBinder a) (.succ .zero)) :=
  .idForm (.univForm ready₁.2.1 ⟨trivial, by decide⟩)
    (.var (A := A) (i := 1) ready₁.2.1 rfl) (.var (A := A) (i := 0) ready₁.2.1 rfl)

private theorem ready₂ : I.ContextReady (ctx.withPath A a) G₂ :=
  ⟨rfl, .extendContext ready₁.2.1 hpath rfl, rfl⟩

private theorem motiveType : I.Formed (ctx.withPath A a) G₂ motive (.max .zero .zero) Z :=
  ⟨ready₂, typeEntry G₂ Z, ⟨trivial, trivial⟩, (0 : Fin 2), rfl,
    sectionOf (X := fun _ => Name) (fun t => Name.endo t.1.2), rfl⟩

private theorem reflexivity : I.Typed ctx G (.refl a) (.id A a a) (identity.refl x) := by
  refine idRefl (I := I) identity carrier arg (typeEntry G (identity.form x x)) ?_
  intro t ht
  cases I.termDenotes_unique arg.term ht
  exact termEntry G (identity.refl x)

private theorem based : I.Typed ctx G (.idElim A a motive b a (.refl a)) B
    (inductionOp.apply x Z v x (identity.refl x)) := by
  refine idElim (I := I) (D := identity) inductionOp carrier arg pathType motiveType method
    arg reflexivity method.type ?_
  intro t r q _ ht hr hq
  cases I.termDenotes_unique method.term ht
  cases I.termDenotes_unique arg.term hr
  cases I.termDenotes_unique reflexivity.term hq
  exact termEntry G (inductionOp.apply x Z v x (identity.refl x))

example : I.Valid (.hasType ctx (.idElim A a motive b a (.refl a)) B) := based.valid
example : I.Valid (.convTerm ctx (.idElim A a motive b a (.refl a)) b B) :=
  idBeta (I := I) (D := identity) (B := motive) (x := x) (Z := Z) inductionOp method based

private theorem unitType : I.Formed ctx G .unitType .zero (unitFamily.form G.1) := by
  refine unitForm (I := I) unitFamily ?_ ready ⟨trivial, by decide⟩ rfl
  intro Γ i hi
  have h : i = (0 : Fin 2) := Fin.ext hi
  subst i
  exact ⟨sectionOf (X := fun _ => Name) (fun _ => Name.one), rfl⟩

example : I.Valid (.convTerm ctx .unit .unit .unitType) :=
  unitEta (I := I) unitFamily
    (unitIntro (I := I) unitFamily unitType (termEntry G (unitFamily.element G.1)))
    (termEntry G (unitFamily.element G.1))

-- The Unit term cannot be read at the varying endomorphism type.
example : ¬I.Valid (.hasType ctx .unit B) := by
  intro h
  obtain ⟨H, hH, T, hT, t, ht⟩ := h
  have e := Option.some.inj (hH.1.symm.trans ready.1)
  subst H
  have e := Option.some.inj (hT.symm.trans method.type)
  subst T
  have ne : (⟨G, unitFamily.form G.1⟩ : Key) ≠ ⟨G, families.reindexTy x.val Y⟩ := by
    intro h
    have e := eq_of_heq (Sigma.mk.inj h).2
    let f : fiber .two := id
    let g : fiber .two := Bool.not
    have singleton : Subsingleton (fiber .two) := by
      have h₁ : Unit = fiber .two := congrFun e ⟨(), Name.two⟩
      exact h₁ ▸ (inferInstance : Subsingleton Unit)
    have eq := congrFun (@Subsingleton.elim _ singleton f g) true
    contradiction
  change @atKey Key (fun K => Section families K.2) ⟨G, unitFamily.form G.1⟩
    (unitFamily.element G.1) ⟨G, families.reindexTy x.val Y⟩ = some t at ht
  simp [atKey, ne] at ht

/-! The three raw inputs used above also replay in the pinned kernel. -/

private theorem identityBody {c : Context} (h : CheckedContext limits c)
    (head : c.types[0]? = some (.id, A)) :
    Derivable limits (.isType c B (.max .zero .zero)) ∧ Derivable limits (.hasType c b B) := by
  have ha : Derivable limits (.isType c a .zero) :=
    .typeOfMember (.var (i := 0) (A := A) h head) ⟨trivial, by decide⟩
  have h' : CheckedContext limits (c.withTerm a) :=
    .extendContext h ha (by
      cases c with
      | mk cubes topes ts =>
        cases ts with
        | nil => contradiction
        | cons => rfl)
  have ht : Derivable limits (.isType (c.withTerm a) (.var 1) .zero) :=
    .typeOfMember (.var (i := 1) (A := A) h' head) ⟨trivial, by decide⟩
  exact ⟨.piForm ha ht ⟨⟨trivial, trivial⟩, by decide⟩,
    .piLam ha ht (.var (A := a) (i := 0) h' rfl)⟩

private theorem hA : Derivable limits (.isType ctx A (.succ .zero)) :=
  .univForm ready.2.1 ⟨trivial, by decide⟩
private theorem ha : Derivable limits (.hasType ctx a A) := .var (A := A) (i := 0) ready.2.1 rfl

example : Derivable limits (.convTerm ctx (.app (.lam A b) a) b B) := by
  obtain ⟨hf, hb⟩ := identityBody ready₁.2.1 rfl
  exact .piBeta hA hf hb ha rfl

example : Derivable limits (.hasType ctx (.snd (.pair a b)) result) :=
  .sigmaSnd (.sigmaPair hA (identityBody ready₁.2.1 rfl).1 ha (identityBody ready.2.1 rfl).2)

example : Derivable limits (.convTerm ctx (.idElim A a motive b a (.refl a)) b B) := by
  have hy : Derivable limits (.isType (ctx.withPath A a) (.var 1) .zero) :=
    .typeOfMember (.var (i := 1) (A := A) ready₂.2.1 rfl) ⟨trivial, by decide⟩
  have h' : CheckedContext limits ((ctx.withPath A a).withTerm (.var 1)) :=
    .extendContext ready₂.2.1 hy rfl
  have ht : Derivable limits (.isType ((ctx.withPath A a).withTerm (.var 1)) (.var 2) .zero) :=
    .typeOfMember (.var (i := 2) (A := A) h' rfl) ⟨trivial, by decide⟩
  exact .idBeta hA ha hpath (.piForm hy ht ⟨⟨trivial, trivial⟩, by decide⟩) (identityBody ready.2.1 rfl).2

end Semantics.Examples.DependentTypes
