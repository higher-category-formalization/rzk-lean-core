# Ordinary dependent sums

```sh
lake --wfail build
lake env lean tests/dependent-sigma/Examples.lean
rzk typecheck --rstt-safe=off --json tests/dependent-sigma/release.rzk
rzk typecheck --rstt-safe=off --json tests/dependent-sigma/release-mismatch.rzk
```

An ordinary Σ uses the maximum of the domain and family levels. The family
is formed over the checked domain. A pair `(a, b)` needs `b : B[a]`, and
`snd p` synthesizes `B[fst p]`. For `p = (a, b)`, first-projection β
gives `fst p ≡ a : A`. Congruence of the formed family gives
`B[fst p] ≡ B[a]`. The second projection β judgment is homogeneous at
the synthesized type, where the right endpoint is admitted via this
conversion.

The Lean examples use `B(X) = X` and test the type of both projections,
their β judgments, weakening, and substitution of a constructed pair
for a variable. The mismatch asks for `q : P` when the declaration is
`q : Q`, with both `P` and `Q` already in the same universe. The Rzk
release reports `TypeErrorUnify` in `wrong-fiber`. The release tests use
Rzk's surface `U`. Lean's example forms the corresponding sum at the
successor classifier of `U₀` within a height-two stack.

Rzk v0.11.4 accepts `(fst p, snd p) ≡ p` by its typed pair η expansion.
Both source pins fbd8b267 and 575d5954 check this equation. The
[neutral pair](eta-common.rzk) uses a constant family, so changing just
[the second projection](eta-mixed.rzk) preserves typing but breaks
conversion. The [Lean replay](../full-verify/Eta.lean) uses a dependent
family as well. The checker reconstructs the left side from the same
neutral on the right and requires formation of both the domain and
the family, then typing of the pair. An unrelated projection fails
even when the result is well typed. An incorrect dependent fiber fails
at typing. Repeated uses under conversion retain all three references
in order.

The semantic proof uses the additional member law in
[ProductComparison](../../Semantics/ProductComparison.lean). Projection
β by itself allows two distinct members with identical projections.
This is ordinary Σ only. No projection through a modal lock is added.

[Rzk source profile](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/532#issuecomment-7626460266)
· [Pinned Rzk η expansion](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L1019-L1061)
· [Conversion work unit](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/680)
