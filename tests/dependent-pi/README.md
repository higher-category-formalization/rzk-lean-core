# Dependent function typing and substitution

```sh
lake --wfail build
lake env lean tests/dependent-pi/Examples.lean
rzk typecheck --rstt-safe=off --json tests/dependent-pi/release.rzk
```

The ordinary Π type has the maximum of the domain and family levels, with that classifier checked against the fixed bounds. The family and abstraction body are checked in the ordinary telescope extended by the domain. Application substitutes the argument into the dependent family. Typed β uses that same substitution in the body and result type. Congruence checks the two well-formed function types, comparison of their domains, and comparison of their families in the extended context.

The examples type the dependent evaluation `f A a` with a variable `f : (X : U₀) → X → X`. Applying `f` to `A` changes both the domain and result family of the remaining function. The examples also weaken that judgment, replay β and type its contractum, and prove that the type comparison cannot admit a codomain with an out-of-scope index.

The bounded context certificate still checks the initial telescope fragment. In the declarative kernel, contextual formation and typed extension are explicit judgments. Ordinary substitution retains the current cube and tope context. Its lifts use checked weakening through ordinary binders and the cube reindexing theorem through shape binders.

For η, the pinned Rzk v0.11.4 control typechecks the annotated ordinary function expansion by reflexivity, consistent with the one-step η comparison in the release. A typed η rule and full conversion replay remain in the full-language queue. [Rzk source profile](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/532#issuecomment-7626460266) · [Pinned η comparison](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L1008-L1034) · [Full verification #530](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/530)
