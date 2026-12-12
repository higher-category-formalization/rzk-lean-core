import RzkCore.Conversion
import RzkCore.Restriction
import RzkCore.Certificate

/-!
# Certificates for typed conversion

A trace node determines a judgment and its ordered premises. Replaying
these premises checks each at the same level valuation and height. Rule
arguments describe the redex or constructor. The compared expressions
and types are computed by the rule, including type substitutions and
guard refinement.
-/

namespace RzkCore

/-- Arguments whose typed premises will be checked during replay. -/
inductive ConversionRule where
  | typeRefl (A : Expr) (level : Level)
  | termRefl (a A : Expr)
  | transport (a A B : Expr) (level : Level)
  | typeStep (A B : Expr) (level : Level)
  | termStep (a b A : Expr)
  | typeSymm (A B : Expr) (level : Level)
  | termSymm (a b A : Expr)
  | typeTrans (A B C : Expr) (level : Level)
  | termTrans (a b c A : Expr)
  | typeLift (A B : Expr) (level target : Level)
  | codes (A B : Expr) (level : Level)
  | codeCongr (A B : Expr) (level : Level)
  | piCongr (A A' B B' : Expr) (dom cod outer : Level)
  | sigmaCongr (A A' B B' : Expr) (dom cod outer : Level)
  | familyCongr (A B a b : Expr) (dom cod : Level)
  | shapeCongr (J : Cube) (guard : Tope) (A B : Expr) (level : Level)
  | reflCongr (A a b : Expr)
  | idElimCongr (A a B d d' y y' p p' : Expr)
  | idCongr (A B a a' b b' : Expr) (level : Level)
  | restrictCongr (A B a b : Expr) (left right : Tope) (level : Level)
      (forward backward : TopeCert)
  | lamCongr (A B a b : Expr) (dom cod : Level)
  | pairCongr (A B a a' b b' : Expr)
  | fstCongr (A B p q : Expr)
  | sndCongr (A B p q : Expr) (level : Level)
  | appCongrAt (A B f g a b : Expr) (level : Level)
  | appCongr (A B f g arg : Expr)
  | sigmaEta (A B p : Expr) (dom cod : Level)
  | piEta (A B f g : Expr) (dom cod : Level)
  | shapeEta (J : Cube) (guard : Tope) (A f g : Expr) (level : Level)
  | shapeAppCongr (J : Cube) (guard : Tope) (A f g : Expr) (arg : CubeTerm) (onGuard : TopeCert)
  | forgetCongr (A : Expr) (face : Tope) (a t u : Expr) (level : Level)
  | forgetIntro (A : Expr) (face : Tope) (a t : Expr) (level : Level)
  | restrictExt (A : Expr) (face : Tope) (a t u : Expr) (level : Level)
  | castCongr (A B a b : Expr) (level : Level)
  | cover (A a b : Expr) (left right : Tope) (coverage : TopeCert)
  | piBeta (A B body arg : Expr) (dom cod : Level)
  | shapeBeta (J : Cube) (guard : Tope) (A body : Expr) (arg : CubeTerm) (level : Level)
      (onGuard : TopeCert)
  | sigmaFstBeta (A B a b : Expr)
  | sigmaSndBeta (A B a b : Expr)
  | idBeta (A a motive initial : Expr) (domainLevel motiveLevel : Level)
  | unitEta (a : Expr)
  | equalityOnEmpty (A a b : Expr) (empty : TopeCert)
  | boundary (A a t : Expr) (face : Tope) (level : Level) (onFace : TopeCert)
  | recOrBetaLeft (A a b : Expr) (φ ψ : Tope) (onFace : TopeCert)
  | recOrBetaRight (A a b : Expr) (φ ψ : Tope) (onFace : TopeCert)
  | refineType (A B : Expr) (level : Level) (topes : TopeCtx) (assumptions : List TopeCert)
  | refineTerm (a b A : Expr) (topes : TopeCtx) (assumptions : List TopeCert)

/-- Every premise, in order, must be established at the same bounds. -/
def ConversionPlan.Premises (limits : UniverseLimits) : List Judgment → Prop
  | [] => True
  | j :: remaining => Derivable limits j ∧ ConversionPlan.Premises limits remaining

theorem ConversionPlan.Premises.separate {L : UniverseLimits} (js ks : List Judgment)
    (ok : ConversionPlan.Premises L (js ++ ks)) :
    ConversionPlan.Premises L js ∧ ConversionPlan.Premises L ks := by
  induction js with
  | nil => exact ⟨trivial, ok⟩
  | cons _ _ ih =>
    obtain ⟨left, right⟩ := ih ok.2
    exact ⟨⟨ok.1, left⟩, right⟩

/-- One proof-producing step, shared by tree and indexed replay. -/
structure ConversionPlan (limits : UniverseLimits) where
  goal : Judgment
  premises : List Judgment
  derive : ConversionPlan.Premises limits premises → Derivable limits goal

private def assumeEach (Ξ : CubeCtx) (Ψ : TopeCtx) :
    (Φ : TopeCtx) → List TopeCert → Option (PLift (∀ φ ∈ Φ, TopeEntails Ξ Ψ φ))
  | [], [] => some ⟨fun _ h => nomatch h⟩
  | φ :: Φ, cert :: rest =>
      if accepted : verifyTopeCert Ξ Ψ cert φ = true then do
        let tail ← assumeEach Ξ Ψ Φ rest
        return ⟨fun ψ hm => match List.mem_cons.mp hm with
          | Or.inl h => h ▸ verifyTopeCert_sound accepted
          | Or.inr h => tail.down ψ h⟩
      else none
  | _, _ => none

private def refinePlan (limits : UniverseLimits) (original : Judgment)
    (topes : TopeCtx) (certs : List TopeCert) : Option (ConversionPlan limits) := do
  let ctx := original.context
  if sorted : topes.all (Tope.checkScope ctx.cubes) = true then
    let checked ← assumeEach ctx.cubes topes ctx.topes certs
    return ⟨original.withContext { ctx with topes }, [original],
      fun ⟨h, _⟩ => h.refineTopes sorted checked.down⟩
  else none

/-- Compile conversion data to a conclusion and the exact ordered premises.
The plan carries a derivation conditional only on those premises. -/
def ConversionRule.plan (limits : UniverseLimits) (ctx : Context) : ConversionRule → Option (ConversionPlan limits)
  | .typeRefl A l =>
      if h : A.checkScope ctx.cubes ctx.types.length = true then
        some ⟨.typeEq ctx A A l, [.isType ctx A l], fun ⟨hA, _⟩ => .typeEqRefl hA h⟩
      else none
  | .termRefl a A =>
      some ⟨.termEq ctx a a A, [.hasType ctx a A], fun ⟨ha, _⟩ => .termEqRefl ha⟩
  | .transport a A B l =>
      if h : B.transportTarget then
        some ⟨.hasType ctx a B, [.hasType ctx a A, .typeEq ctx A B l],
          fun ⟨ha, eq, _⟩ => .transport ha eq h⟩
      else none
  | .typeStep A B l =>
      some ⟨.typeEq ctx A B l, [.isType ctx A l, .isType ctx B l, .convType ctx A B],
        fun ⟨hA, hB, step, _⟩ => .typeEqStep hA hB step⟩
  | .termStep a b A =>
      some ⟨.termEq ctx a b A, [.hasType ctx a A, .hasType ctx b A, .convTerm ctx a b A],
        fun ⟨ha, hb, step, _⟩ => .termEqStep ha hb step⟩
  | .typeSymm A B l =>
      some ⟨.typeEq ctx B A l, [.typeEq ctx A B l], fun ⟨h, _⟩ => .typeSymm h⟩
  | .termSymm a b A =>
      some ⟨.termEq ctx b a A, [.termEq ctx a b A], fun ⟨h, _⟩ => .termSymm h⟩
  | .typeTrans A B C l =>
      some ⟨.typeEq ctx A C l, [.typeEq ctx A B l, .typeEq ctx B C l],
        fun ⟨first, second, _⟩ => .typeTrans first second⟩
  | .termTrans a b c A =>
      some ⟨.termEq ctx a c A, [.termEq ctx a b A, .termEq ctx b c A],
        fun ⟨first, second, _⟩ => .termTrans first second⟩
  | .typeLift A B l k =>
      if h : limits.checkLevel k = true ∧ l.eval limits.valuation ≤ k.eval limits.valuation then
        some ⟨.typeEq ctx A B k, [.typeEq ctx A B l], fun ⟨e, _⟩ =>
          .typeEqLift e (UniverseLimits.checkLevel_sound h.1) h.2⟩
      else none
  | .codes A B l =>
      some ⟨.termEq ctx A B (.univ l), [.typeEq ctx A B l], fun ⟨h, _⟩ => .typeEqCodes h⟩
  | .codeCongr A B l =>
      if h : A.checkScope ctx.cubes ctx.types.length = true ∧
          B.checkScope ctx.cubes ctx.types.length = true then
        some ⟨.typeEq ctx A B l, [.isType ctx A l, .isType ctx B l, .termEq ctx A B (.univ l)],
          fun ⟨hA, hB, e, _⟩ => .codeCongr hA hB e h.1 h.2⟩
      else none
  | .piCongr A A' B B' l k m =>
      some ⟨.typeEq ctx (.pi A B) (.pi A' B') m,
        [.isType ctx A l, .isType ctx (.pi A B) m, .isType ctx (.pi A' B') m,
          .typeEq ctx A A' l, .typeEq (ctx.withTerm A) B B' k],
        fun ⟨hA, hL, hR, dom, cod, _⟩ => .piTypeCongr hA hL hR dom cod⟩
  | .sigmaCongr A A' B B' l k m =>
      some ⟨.typeEq ctx (.sigma A B) (.sigma A' B') m,
        [.isType ctx A l, .isType ctx (.sigma A B) m, .isType ctx (.sigma A' B') m,
          .typeEq ctx A A' l, .typeEq (ctx.withTerm A) B B' k],
        fun ⟨hA, hL, hR, dom, cod, _⟩ => .sigmaCongr hA hL hR dom cod⟩
  | .familyCongr A B a b l k =>
      if h : B.checkScope ctx.cubes (ctx.types.length + 1) = true ∧
          a.checkScope ctx.cubes ctx.types.length = true ∧ b.checkScope ctx.cubes ctx.types.length = true then
        some ⟨.typeEq ctx (B.substTerm ctx.cubes (TermSubst.single a))
            (B.substTerm ctx.cubes (TermSubst.single b)) k,
          [.isType ctx A l, .isType (ctx.withTerm A) B k, .termEq ctx a b A],
          fun ⟨hA, hB, hab, _⟩ => .familyTypeCongr hA hB hab h.1 h.2.1 h.2.2⟩
      else none
  | .shapeCongr J φ A B l =>
      some ⟨.typeEq ctx (.shapePi J φ A) (.shapePi J φ B) l,
        [.isType ctx (.shapePi J φ A) l, .isType ctx (.shapePi J φ B) l,
          .typeEq (ctx.withCubeGuard J φ) A B l],
        fun ⟨hA, hB, e, _⟩ => .shapeCongr hA hB e⟩
  | .reflCongr A a b =>
      let T := Expr.id A a a
      some ⟨.termEq ctx (.refl a) (.refl b) T,
        [.hasType ctx (.refl a) T, .hasType ctx (.refl b) T, .termEq ctx a b A],
        fun ⟨hl, hr, e, _⟩ => .reflCongr hl hr e⟩
  | .idElimCongr A a B d d' y y' p p' =>
      let left := Expr.idElim A a B d y p
      let right := Expr.idElim A a B d' y' p'
      let T := B.substTerm ctx.cubes (.forPath y p)
      let M := B.substTerm ctx.cubes (.forPath a (.refl a))
      some ⟨.termEq ctx left right T,
        [.hasType ctx left T, .hasType ctx right T, .termEq ctx d d' M,
          .termEq ctx y y' A, .termEq ctx p p' (.id A a y)],
        fun ⟨hl, hr, ed, ey, ep, _⟩ => .idElimCongr hl hr ed ey ep⟩
  | .idCongr A B a a' b b' l =>
      let L := Expr.id A a b
      let R := Expr.id B a' b'
      if h : L.checkScope ctx.cubes ctx.types.length = true ∧ R.checkScope ctx.cubes ctx.types.length = true then
        some ⟨.typeEq ctx L R l, [.isType ctx L l, .isType ctx R l, .typeEq ctx A B l,
            .termEq ctx a a' A, .termEq ctx b b' A],
          fun ⟨hL, hR, hType, hFirst, hSecond, _⟩ => .idCongr hL hR hType hFirst hSecond h.1 h.2⟩
      else none
  | .restrictCongr A B a b φ ψ l forward backward =>
      let L := Expr.restrict A φ a
      let R := Expr.restrict B ψ b
      if h : L.checkScope ctx.cubes ctx.types.length = true ∧ R.checkScope ctx.cubes ctx.types.length = true ∧
          verifyTopeCert ctx.cubes (ctx.withFace φ).topes forward ψ = true ∧
          verifyTopeCert ctx.cubes (ctx.withFace ψ).topes backward φ = true then
        some ⟨.typeEq ctx L R l, [.isType ctx L l, .isType ctx R l, .typeEq ctx A B l,
            .termEq ((ctx.withFace φ).withFace ψ) a b A],
          fun ⟨hL, hR, hType, overlap, _⟩ => .restrictCongr hL hR hType overlap
            (verifyTopeCert_sound h.2.2.1) (verifyTopeCert_sound h.2.2.2) h.1 h.2.1⟩
      else none
  | .lamCongr A B a b l k =>
      some ⟨.termEq ctx (.lam A a) (.lam A b) (.pi A B),
        [.isType ctx A l, .isType (ctx.withTerm A) B k, .termEq (ctx.withTerm A) a b B],
        fun ⟨hA, hB, e, _⟩ => .lamCongr hA hB e⟩
  | .pairCongr A B a a' b b' =>
      let left := Expr.pair a b
      let right := Expr.pair a' b'
      let sum := Expr.sigma A B
      some ⟨.termEq ctx left right sum,
        [.hasType ctx left sum, .hasType ctx right sum, .termEq ctx a a' A,
         .termEq ctx b b' (B.substTerm ctx.cubes (.single a))],
        fun ⟨p, q, first, second, _⟩ => .pairCongr p q first second⟩
  | .fstCongr A B p q =>
      some ⟨.termEq ctx (.fst p) (.fst q) A, [.termEq ctx p q (.sigma A B)],
        fun ⟨pairs, _⟩ => .fstCongr pairs⟩
  | .sndCongr A B p q l =>
      let left := B.substTerm ctx.cubes (.single (.fst p))
      let right := B.substTerm ctx.cubes (.single (.fst q))
      if stable : right = left ∨ left.transportTarget = true then
        some ⟨.termEq ctx (.snd p) (.snd q) left,
          [.termEq ctx p q (.sigma A B), .typeEq ctx right left l],
          fun ⟨pairs, fibers, _⟩ => .sndCongr pairs fibers stable⟩
      else none
  | .appCongrAt A B f g a b l =>
      let left := B.substTerm ctx.cubes (.single a)
      let right := B.substTerm ctx.cubes (.single b)
      if stable : right = left ∨ left.transportTarget = true then
        some ⟨.termEq ctx (.app f a) (.app g b) left,
          [.termEq ctx f g (.pi A B), .termEq ctx a b A, .typeEq ctx right left l],
          fun ⟨functions, args, fibers, _⟩ => .appCongrAt functions args fibers stable⟩
      else none
  | .appCongr A B f g arg =>
      some ⟨.termEq ctx (.app f arg) (.app g arg) (B.substTerm ctx.cubes (TermSubst.single arg)),
        [.termEq ctx f g (.pi A B), .hasType ctx arg A],
        fun ⟨e, harg, _⟩ => .appCongr e harg⟩
  | .sigmaEta A B p l k =>
      some ⟨.termEq ctx (.pair (.fst p) (.snd p)) p (.sigma A B),
        [.isType ctx A l, .isType (ctx.withTerm A) B k, .hasType ctx p (.sigma A B)],
        fun ⟨hA, hB, hp, _⟩ => .sigmaEta hA hB hp⟩
  | .piEta A B f g l k =>
      some ⟨.termEq ctx f g (.pi A B),
        [.isType ctx A l, .isType (ctx.withTerm A) B k,
         .hasType ctx f (.pi A B), .hasType ctx g (.pi A B),
         .termEq (ctx.withTerm A) f.atTermVar g.atTermVar B],
        fun ⟨hA, hB, hf, hg, e, _⟩ => .piEta hA hB hf hg e⟩
  | .shapeEta J φ A f g l =>
      some ⟨.termEq ctx f g (.shapePi J φ A),
        [.isType (ctx.withCubeGuard J φ) A l,
         .hasType ctx f (.shapePi J φ A), .hasType ctx g (.shapePi J φ A),
         .termEq (ctx.withCubeGuard J φ) (f.atCubeVar J ctx.cubes) (g.atCubeVar J ctx.cubes) A],
        fun ⟨hA, hf, hg, e, _⟩ => .shapeEta hA hf hg e⟩
  | .shapeAppCongr J φ A f g arg cert =>
      if sorted : checkCubeTyping ctx.cubes arg J = true then
        let argument := CubeSubst.single (checkCubeTyping_sound sorted)
        if h : verifyTopeCert ctx.cubes ctx.topes cert (φ.subst argument) = true then
          some ⟨.termEq ctx (.shapeApp f arg) (.shapeApp g arg) (A.substCube argument),
            [.termEq ctx f g (.shapePi J φ A)],
            fun ⟨e, _⟩ => .shapeAppCongr (checkCubeTyping_sound sorted) e (verifyTopeCert_sound h)⟩
        else none
      else none
  | .forgetCongr A φ a t u l =>
      let R := Expr.restrict A φ a
      let c := Expr.lam R (.var 0)
      some ⟨.termEq ctx (.coerce c A t) (.coerce c A u) A,
        [.isType ctx A l, .isType ctx R l, .termEq ctx t u R],
        fun ⟨hA, hR, e, _⟩ => .forgetCongr hA hR e⟩
  | .forgetIntro A φ a t l =>
      let R := Expr.restrict A φ a
      some ⟨.termEq ctx (.coerce (.lam R (.var 0)) A t) t A,
        [.isType ctx A l, .isType ctx R l, .hasType ctx t R, .hasType ctx t A],
        fun ⟨hA, hR, ht, hu, _⟩ => .forgetIntro hA hR ht hu⟩
  | .restrictExt A φ a t u l =>
      let R := Expr.restrict A φ a
      let c := Expr.lam R (.var 0)
      some ⟨.termEq ctx t u R,
        [.isType ctx A l, .isType ctx R l, .hasType ctx t R, .hasType ctx u R,
          .termEq ctx (.coerce c A t) (.coerce c A u) A],
        fun ⟨hA, hR, ht, hu, e, _⟩ => .restrictExt hA hR ht hu e⟩
  | .castCongr A B a b l =>
      some ⟨.termEq ctx (a.cast A B) (b.cast A B) B, [.typeEq ctx A B l, .termEq ctx a b A],
        fun ⟨eqType, eqTerms, _⟩ => .castCongr eqType eqTerms⟩
  | .cover A a b φ ψ cert =>
      if h : verifyTopeCert ctx.cubes ctx.topes cert (.disj φ ψ) = true then
        some ⟨.termEq ctx a b A, [.hasType ctx a A, .hasType ctx b A,
            .termEq (ctx.withFace φ) a b A, .termEq (ctx.withFace ψ) a b A],
          fun ⟨ha, hb, left, right, _⟩ => .termCover ha hb left right (verifyTopeCert_sound h)⟩
      else none
  | .piBeta A B body arg l k =>
      if h : arg.checkScope ctx.cubes ctx.types.length = true then
        some ⟨.termEq ctx (.app (.lam A body) arg) (body.substTerm ctx.cubes (TermSubst.single arg))
            (B.substTerm ctx.cubes (TermSubst.single arg)),
          [.isType ctx A l, .isType (ctx.withTerm A) B k,
            .hasType (ctx.withTerm A) body B, .hasType ctx arg A],
          fun ⟨hA, hB, hbody, harg, _⟩ => .termEqStep (.piApp (.piLam hA hB hbody) harg)
            (hbody.substTerm (CheckedTermSubst.single harg h)) (.piBeta hA hB hbody harg h)⟩
      else none
  | .shapeBeta J φ A body arg l cert =>
      if sorted : checkCubeTyping ctx.cubes arg J = true then
        let argument := CubeSubst.single (checkCubeTyping_sound sorted)
        if h : verifyTopeCert ctx.cubes ctx.topes cert (φ.subst argument) = true then
          some ⟨.termEq ctx (.shapeApp (.shapeLam J φ body) arg)
              (body.substCube argument) (A.substCube argument),
            [.isContext ctx, .isType (ctx.withCubeGuard J φ) A l,
              .hasType (ctx.withCubeGuard J φ) body A],
            fun ⟨hctx, hA, hbody, _⟩ =>
              let onGuard := verifyTopeCert_sound h
              .termEqStep (.shapeApp (checkCubeTyping_sound sorted) (.shapeLam hctx hA hbody) onGuard)
                (Derivable.shapeBetaRhs hctx (checkCubeTyping_sound sorted) hbody onGuard)
                (.shapeBeta (checkCubeTyping_sound sorted) hctx hA hbody onGuard)⟩
        else none
      else none
  | .sigmaFstBeta A B a b =>
      some ⟨.termEq ctx (.fst (.pair a b)) a A,
        [.hasType ctx (.pair a b) (.sigma A B), .hasType ctx a A],
        fun ⟨pair, first, _⟩ => .termEqStep (.sigmaFst pair) first (.sigmaFstBeta pair first)⟩
  | .sigmaSndBeta A B a b =>
      let fiber := B.substTerm ctx.cubes (TermSubst.single (.fst (.pair a b)))
      some ⟨.termEq ctx (.snd (.pair a b)) b fiber,
        [.hasType ctx (.pair a b) (.sigma A B), .hasType ctx b fiber],
        fun ⟨pair, second, _⟩ => .termEqStep (.sigmaSnd pair) second (.sigmaSndBeta pair second)⟩
  | .idBeta A a B d l k =>
      let fiber := B.substTerm ctx.cubes (TermSubst.forPath a (.refl a))
      some ⟨.termEq ctx (.idElim A a B d a (.refl a)) d fiber,
        [.isType ctx A l, .hasType ctx a A, .isType (ctx.withTerm A) (A.pathBinder a) l,
          .isType (ctx.withPath A a) B k, .hasType ctx d fiber],
        fun ⟨hA, ha, hBinder, hB, hd, _⟩ =>
          .termEqStep (.idElim hA ha hBinder hB hd ha (.idRefl hA ha))
            hd (.idBeta hA ha hBinder hB hd)⟩
  | .unitEta a =>
      if h : limits.checkLevel .zero = true then
        some ⟨.termEq ctx a .unit .unitType, [.hasType ctx a .unitType],
          fun ⟨ha, _⟩ => .termEqStep ha (.unitIntro ha.checkedContext (UniverseLimits.checkLevel_sound h))
            (.unitEta ha)⟩
      else none
  | .equalityOnEmpty A a b cert =>
      if h : verifyTopeCert ctx.cubes ctx.topes cert .bot = true then
        some ⟨.termEq ctx a b A, [.hasType ctx a A, .hasType ctx b A],
          fun ⟨ha, hb, _⟩ => .termEqStep ha hb (.termEqOfBot ha hb (verifyTopeCert_sound h))⟩
      else none
  | .boundary A a t φ l cert =>
      if h : verifyTopeCert ctx.cubes ctx.topes cert φ = true then
        let R := Expr.restrict A φ a
        some ⟨.termEq ctx (t.cast R A) a A,
          [.isType ctx A l, .hasType (ctx.withFace φ) a A, .hasType ctx t R],
          fun ⟨hA, ha, ht, _⟩ =>
            let onFace := verifyTopeCert_sound h
            .termEqStep (Derivable.restrictForgetApply hA ha ht)
              (Derivable.restrictBoundaryRhs hA ha onFace) (.restrictBoundary hA ha ht onFace)⟩
      else none
  | .recOrBetaLeft A a b φ ψ cert =>
      if h : verifyTopeCert ctx.cubes ctx.topes cert φ = true then
        some ⟨.termEq ctx (.recOr φ a ψ b) a A,
          [.hasType ctx (.recOr φ a ψ b) A, .hasType (ctx.withFace φ) a A],
          fun ⟨choice, branch, _⟩ =>
            let onFace := verifyTopeCert_sound h
            .termEqStep choice (Derivable.dischargeFace choice.checkedContext branch onFace)
              (.recOrBetaLeft choice branch onFace)⟩
      else none
  | .recOrBetaRight A a b φ ψ cert =>
      if h : verifyTopeCert ctx.cubes ctx.topes cert ψ = true then
        some ⟨.termEq ctx (.recOr φ a ψ b) b A,
          [.hasType ctx (.recOr φ a ψ b) A, .hasType (ctx.withFace ψ) b A],
          fun ⟨choice, branch, _⟩ =>
            let onFace := verifyTopeCert_sound h
            .termEqStep choice (Derivable.dischargeFace choice.checkedContext branch onFace)
              (.recOrBetaRight choice branch onFace)⟩
      else none
  | .refineType A B l topes certs => refinePlan limits (.typeEq ctx A B l) topes certs
  | .refineTerm a b A topes certs => refinePlan limits (.termEq ctx a b A) topes certs

/-- The caller's typing and formation checker. Accepted premises carry a
proof conditional on the exact dependencies returned by that checker.
The caller reports every declaration and assumption it consults. The
conversion verifier checks those references at its own current bounds. -/
structure ConversionPremiseChecker (Cert : Type) where
  check : ∀ (limits : UniverseLimits) (_earlier : List CheckedDeclaration) (goal : Judgment),
    Cert → Option (SupportedJudgment limits goal)

def boundedConversionPremises : ConversionPremiseChecker BoundedCertificate :=
  ⟨BoundedCertificate.checkAt⟩

mutual
  /-- A serialized conversion step and its premise traces. -/
  inductive ConversionTrace (Cert : Type) where
    | premise (certificate : Cert)
    | unfold (reference : DeclarationUse)
    | step (ctx : Context) (rule : ConversionRule) (children : ConversionTraceList Cert)

  /-- Children in the order prescribed by a conversion rule. -/
  inductive ConversionTraceList (Cert : Type) where
    | nil
    | cons (first : ConversionTrace Cert) (rest : ConversionTraceList Cert)
end

def ConversionTraceList.ofList {Cert : Type} : List (ConversionTrace Cert) → ConversionTraceList Cert
  | [] => .nil
  | first :: rest => .cons first (ofList rest)

private structure SupportedPremises (limits : UniverseLimits) (goals : List Judgment) where
  dependencies : DeclarationDependencies
  sound : ReplaySupport limits dependencies → ConversionPlan.Premises limits goals

private def checkPremiseDependencies (limits : UniverseLimits) (earlier : List CheckedDeclaration)
    (dependencies : DeclarationDependencies) : Bool :=
  dependencies.declarations.all (fun use =>
    (CertificateReference.checkAt limits earlier use.expected (.earlier use)).isSome) &&
  dependencies.assumptions.all (fun assumption =>
    (CertificateReference.checkAt limits earlier assumption.use.expected (.external assumption)).isSome)

private def Judgment.isInvariantComparison : Judgment → Bool
  | .typeEq .. | .termEq .. => true
  | _ => false

mutual

private def verifyTrace {Cert : Type} (checker : ConversionPremiseChecker Cert)
    (limits : UniverseLimits) (earlier : List CheckedDeclaration) (goal : Judgment)
    (trace : ConversionTrace Cert) : Option (SupportedJudgment limits goal) := do
  guard (goal.checkObjectScope && goal.levels.all limits.checkLevel)
  match trace with
  | .premise certificate => do
      let checked ← checker.check limits earlier goal certificate
      guard (checkPremiseDependencies limits earlier checked.dependencies)
      return checked
  | .unfold reference =>
      guard goal.isInvariantComparison
      CertificateReference.checkAt limits earlier goal (.earlier reference)
  | .step ctx rule children =>
      let plan ← ConversionRule.plan limits ctx rule
      if exactGoal : plan.goal = goal then
        let supplied ← verifyChildren checker limits earlier plan.premises children
        return ⟨supplied.dependencies, fun evidence => exactGoal ▸ plan.derive (supplied.sound evidence)⟩
      else none
termination_by structural trace

private def verifyChildren {Cert : Type} (checker : ConversionPremiseChecker Cert)
    (limits : UniverseLimits) (earlier : List CheckedDeclaration) (goals : List Judgment)
    (children : ConversionTraceList Cert) : Option (SupportedPremises limits goals) :=
  match goals, children with
  | [], .nil => some ⟨⟨[], []⟩, fun _ => True.intro⟩
  | first :: rest, .cons head tail => do
      let headReplay ← verifyTrace checker limits earlier first head
      let tailReplay ← verifyChildren checker limits earlier rest tail
      return ⟨headReplay.dependencies.append tailReplay.dependencies,
        fun evidence => ⟨headReplay.sound evidence.left, tailReplay.sound evidence.right⟩⟩
  | _, _ => none
termination_by structural children

end

/-- Replay a typing conversion at the exact supplied goal. Only transport
may occur at this root. The ordinary comparison API still requires equality.
Both children contribute to the resulting declaration footprint. -/
def verifyTransport {Cert : Type} (checker : ConversionPremiseChecker Cert)
    (limits : UniverseLimits) (earlier : List CheckedDeclaration) (goal : Judgment)
    (trace : ConversionTrace Cert) : Option (SupportedJudgment limits goal) :=
  match trace with
  | .step _ (.transport ..) _ => verifyTrace checker limits earlier goal trace
  | _ => none

theorem verifyTransport_sound {Cert : Type} {checker : ConversionPremiseChecker Cert}
    {limits : UniverseLimits} {earlier : List CheckedDeclaration} {goal : Judgment}
    {trace : ConversionTrace Cert} {checked : SupportedJudgment limits goal}
    (_accepted : verifyTransport checker limits earlier goal trace = some checked)
    (support : ReplaySupport limits checked.dependencies) : Derivable limits goal :=
  checked.sound support

/-- Replay an invariant comparison in a supplied declaration environment.
A named unfolding refers to an earlier, already elaborated equality at
the exact endpoints. The raw core has no additional constant syntax. -/
def verifyConversion {Cert : Type} (checker : ConversionPremiseChecker Cert)
    (limits : UniverseLimits) (earlier : List CheckedDeclaration) (goal : Judgment)
    (trace : ConversionTrace Cert) : Option (SupportedJudgment limits goal) := do
  guard goal.isInvariantComparison
  verifyTrace checker limits earlier goal trace

theorem verifyConversion_sound {Cert : Type} {checker : ConversionPremiseChecker Cert}
    {limits : UniverseLimits} {earlier : List CheckedDeclaration} {goal : Judgment}
    {trace : ConversionTrace Cert} {checked : SupportedJudgment limits goal}
    (_accepted : verifyConversion checker limits earlier goal trace = some checked)
    (support : ReplaySupport limits checked.dependencies) : Derivable limits goal :=
  checked.sound support

private def verifyClosedComparison {Cert : Type} (checker : ConversionPremiseChecker Cert)
    (limits : UniverseLimits) (goal : Judgment) (trace : ConversionTrace Cert) :
    Option (PLift (Derivable limits goal)) :=
  match verifyConversion checker limits [] goal trace with
  | some ⟨⟨[], []⟩, sound⟩ => some ⟨sound ⟨by simp, by simp⟩⟩
  | _ => none

/-- Use an invariant conversion trace as a closed kernel certificate. -/
def conversionCertifyingChecker {Cert : Type} (checker : ConversionPremiseChecker Cert)
    (limits : UniverseLimits) : CertifyingChecker limits (ConversionTrace Cert) where
  verify goal trace := (verifyClosedComparison checker limits goal trace).isSome
  sound {j c} accepted := by
    cases h : verifyClosedComparison checker limits j c with
    | none => simp [h] at accepted
    | some checked => exact checked.down

/-- The conversion trace and named schema arguments of a comparison declaration. -/
structure ConversionDeclarationCertificate (Cert : Type) where
  trace : ConversionTrace Cert
  schemaReferences : List CertificateReference

/-- Compare the exact judgment, using the recorded arguments and comparison dependencies. -/
def ConversionDeclarationValid (_earlier : List CheckedDeclaration) (d : DeclarationInstance)
    (footprint : DeclarationFootprint) : Prop :=
  ReplaySupport d.instanceData.limits footprint.proofDeps →
  ReplaySupport d.instanceData.limits footprint.conversionDeps →
  Derivable d.instanceData.limits d.instanceData.judgment

private structure CheckedConversionDeclaration (earlier : List CheckedDeclaration)
    (d : DeclarationInstance) where
  footprint : DeclarationFootprint
  sound : ConversionDeclarationValid earlier d footprint

private def replayConversionDeclaration {Cert : Type} (checker : ConversionPremiseChecker Cert)
    (earlier : List CheckedDeclaration) (d : DeclarationInstance)
    (certificate : ConversionDeclarationCertificate Cert) : Option (CheckedConversionDeclaration earlier d) := do
  guard (d.instanceData.check d.schemaKinds d.signature)
  let arguments ← checkSchemaReferences earlier d d.instanceData.args certificate.schemaReferences
  let checked ← verifyConversion checker d.instanceData.limits earlier d.instanceData.judgment certificate.trace
  return ⟨⟨arguments, checked.dependencies⟩, fun _ => checked.sound⟩

/-- Ordered declaration checking classifies every trace dependency as a conversion dependency. -/
def conversionDeclarationVerifier {Cert : Type} (checker : ConversionPremiseChecker Cert) :
    DeclarationVerifier (ConversionDeclarationCertificate Cert) ConversionDeclarationValid where
  verify earlier d certificate := (replayConversionDeclaration checker earlier d certificate).map (·.footprint)
  sound {earlier d cert footprint} h := by
    cases hr : replayConversionDeclaration checker earlier d cert with
    | none => simp [hr] at h
    | some checked =>
        simp only [hr, Option.map, Option.some.injEq] at h
        exact h ▸ checked.sound

end RzkCore
