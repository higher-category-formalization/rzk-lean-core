# Recovering universe constraints at the corpus pins

This diagnostic audit generates constraints for four source templates. It records the source span, dependency identity, rule and hypotheses behind each constraint. The Lean replay checks the resulting finite batch and one supplied schema instance. Its coverage is limited to those constraints and the supplied raw instance.

## Run the audit

Use the version 1 [dependency report from #666](../dependencies/README.md) and the same two pinned checkouts. The audit uses the report to select declarations and their direct candidate edges. It reads matched spans from the pinned Git blobs. A missing, ambiguous or changed template stops the audit. Type classification of the source and completeness of conversion dependencies still belong to [#556](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/556) and [#557](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/557).

```sh
python -B -m tools.corpus.universes.audit \
  --dependency-report dependency-evidence.json \
  --formalizations /path/to/rzk-formalizations \
  --shott /path/to/rzk-shott \
  --output /tmp/rzk-universe-audit.json \
  --lean-output /tmp/RzkUniverseReplay.lean
lake build
lake env lean /tmp/RzkUniverseReplay.lean
python -B -m unittest discover -s tools/corpus/universes
```

By default the schematic type parameters and the object universe being quantified over are instantiated at level 1. Use `--level` to change that input. The search checks valuations through `--search-bound` inclusive, by default 4. A result of `no_valuation_within_bound` is inconclusive. The suggested height is one greater than the largest supplied level at the chosen valuation. The Lean replay checks that height and also checks rejection of a shorter stack for the same marking batch.

## Supported forms and results

For the matched templates, a top-level schematic parameter `(B : U)` takes a type with an assigned object level. It does not itself form an object-level dependent product over a universe. In the body of an object type, `Σ (W : U)` or `Σ (A : U)` does quantify over the universe, so its domain contributes the successor. Ordinary Π and Σ over a type use the maximum of domain and fiber levels. Cumulativity allows a type at a smaller level where a larger classifier is required. Each audited reference gets a fresh level instance, with explicit constraints relating its arguments and result to the local levels.

- `marking B` collects a type `W`, two maps `W → B` and the hom family over `W`. With `B : U_i` and `W` quantified over `U_i`, the hom fibers fit at `i` if fixed-endpoint shape extensions preserve the object level. The endpoint maps and the product over `W` then fit at `i`. Quantifying over `U_i` gives the outer Σ level `max(i+1,i) = i+1`. The use `(W : marking B)` in `sends-marked-arrows-to-isos` consumes that higher type in a fresh marking instance. Pattern elaboration and the remainder of that use are unresolved. [Definition and use](https://github.com/higher-category-formalization/rzk-formalizations/blob/d171b847b3e968dcc04bd3b42903b78b03f4ca1d/src/categories/34-descent-of-classifying-maps.rzk.md#L19-L34) · [Shape extension in `hom`](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/05-segal-types.rzk.md#L44-L51)
- `S` is a Σ of `A : U_i` and `is-a-cov A`. If that predicate admits a classifier at `i`, then the Σ fits in `U_(i+1)`. The closure premise depends on interpreting `amazing-predicate` and its modal and auxiliary interval operations. The report also checks the size inequalities for `S-b` conditional on level-preserving flat and admissible modal introduction. It records the size, lock and stability obligations separately. FunExt and WeakFunExt are explicit source premises. [`S` and `S-b`](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/triangulated/05-diruniv.rzk.md#L31-L37) · [`is-a-cov`](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/triangulated/04-amazing-covariant.rzk.md#L82-L92)
- Forcing the output of `marking` into the same `U_i` as its quantified universe gives `i + 1 ≤ i`. The emitted Lean theorem derives a contradiction for every valuation directly from those two constraints. This scenario is a test of a forced reading of the unstratified source. The audit uses no resizing.

With the default input, the four extracted candidate batches have a valuation with result level 2 and height 4. The level checks in the second corpus are conditional on the unresolved modal obligations.

| Input | Names | Conditional constraints checked | Target declarations with unresolved work | Skipped |
| --- | ---: | ---: | ---: | ---: |
| rzk-formalizations including upstream sHoTT | 6,155 | 1 | 1 | 6,153 |
| rzk-shott including triangulated | 2,193 | 0 | 2 | 2,191 |

The report lists every skipped name with its reason. There is one demonstrated conflict scenario for rzk-formalizations and zero for rzk-shott. The conflict scenario shares the marking declaration with the positive case. Dependency coverage remains partial. The classification and transport consequences remain open in [#530](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/530) and [#665](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/665).
