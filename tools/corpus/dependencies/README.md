# Rzk corpus dependency evidence

This diagnostic report records source spans, edge evidence, reachable assumptions and lexical feature markers. Its graph is partial. The release checker supplies the actual module order and declaration names. Its public typecheck output leaves elaboration and conversion dependencies unknown. An empty result cannot establish that a declaration is assumption-free.

## Reproduce

Use Python 3.10 or later with PyYAML and Git. Check out [rzk-formalizations at `d171b847`](https://github.com/higher-category-formalization/rzk-formalizations/tree/d171b847b3e968dcc04bd3b42903b78b03f4ca1d), initialize `dependencies/sHoTT` to [`f3176d91`](https://github.com/rzk-lang/sHoTT/tree/f3176d918c293faa42efbdda729963aba05bbf7e), and separately check out [rzk-shott at `76c5b0cb`](https://github.com/higher-category-formalization/rzk-shott/tree/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae). For the compiler cross-check, supply [Rzk v0.11.4](https://github.com/rzk-lang/rzk/releases/tag/v0.11.4). This replays the pinned sources with `--rstt-safe=off`, consistent with the [source profile (#532)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/532#issuecomment-7626460266). The checker comparison is optional and its status is recorded.

```sh
python tools/corpus/dependencies/report.py scan \
  --formalizations /path/to/rzk-formalizations \
  --shott /path/to/rzk-shott \
  --rzk /path/to/rzk \
  --output dependency-evidence.json
python tools/corpus/dependencies/report.py inspect dependency-evidence.json formalizations is-final-constant-is-final
python tools/corpus/dependencies/report.py inspect dependency-evidence.json shott S-is-rezk-II
python tools/corpus/dependencies/report.py inspect dependency-evidence.json shott simp-monad
python -B -m unittest discover -s tools/corpus/dependencies
rzk typecheck --rstt-safe=off tools/corpus/dependencies/fixtures/conversion.rzk
```

The two corpora have independent graph namespaces. Entries contain repository, commit, repository-relative source path, command span with one-based Unicode columns, and written name. An ordinal in `direct_edges[].target`, `reachable_assumptions[].id`, `path` or `incomplete_through` refers to the zero-based position in that corpus's `declarations` array. The `inspect` command expands ordinals to revision-qualified IDs. It includes input-wide gaps from missing imports or disagreements with the checker. A declaration whose source is identical in both inputs still participates in each input's own graph.

An `observed` edge comes from a written `uses (...)` with a source scope match. An ordinary reference in a signature or body gives a `possible` edge. Each edge carries its occurrence span. Local binders and compiler-generated bindings can affect lexical resolution. Exported definitions can abstract over module and section hypotheses. Closure witnesses mark a path as possible if any step is possible, and carry incomplete coverage from the reached dependencies. The graph covers written names even when some assumptions become ordinary explicit parameters after section closure. Ordinary hypotheses printed in a declaration header have their own names and annotations. The `schematic_syntax` bit marks an annotation mentioning a schematic sort. The syntactic test does not resolve the classifier of each binder before elaboration. Extension markers flag direct occurrences and possible occurrences through graph edges. Implicit arguments, generated constructors and eliminators, and conversion dependencies may require a checker trace.

## Coverage at the pins

| Input | Modules | Definitions | Datatypes | Postulates | Written `#assume` names | Written `#variable(s)` names |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| rzk-formalizations including upstream sHoTT | 243 | 3,407 | 7 | 0 | 25 | 2,716 |
| rzk-shott including triangulated | 33 | 1,758 | 3 | 23 | 39 | 370 |

The compiler typechecks both inputs and confirms the order and the 6,155 and 2,193 written names, respectively. Using the [Hub inventory regex](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/scripts/sync_inventory.py) on the included unvendored Markdown yields 1,963 and 1,784 definitions and postulates. The scan matches all 1,963 in rzk-formalizations. The three rzk-shott differences are two definitions in an untagged illustration and a failed proof printed in a `text` fence. The compiler reports none of those three.

## Example witnesses

- `is-final-constant-is-final` has a local ordinary parameter `funext : FunExt`. Its use in `weakfunext-funext funext ...` supplies the named premise locally. The helper can contribute paths to generalized hypotheses in the graph. Those paths alone do not assert that the target proof imports a FunExt postulate. [Source](https://github.com/higher-category-formalization/rzk-formalizations/blob/d171b847b3e968dcc04bd3b42903b78b03f4ca1d/src/categories/01-final-objects.rzk.md#L8-L21)
- The words forming the witness `S-is-rezk-II → path-in-S-is-equiv → is-prop-is-a-cov → is-prop-amazing-predicate → rar` occur in the corresponding declarations. The last step is in the proof body of `is-prop-amazing-predicate`, where `rar` occurs twice. `rar` is a postulate. The result records a possible path to it and observed `uses` references for `funext`, `weakfunext` and `extext`. [Theorem](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/triangulated/05-diruniv.rzk.md#L2596-L2635) · [Last step of the witness](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/triangulated/02-internal-universe.rzk.md#L438-L447) · [`rar`](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/triangulated/01-tiny.rzk.md#L38-L47)
- `simp-monad` is present as a separate postulate. The source scan has no witness from `S-is-rezk-II` to it. [Source](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/triangulated/06-simpliciality.rzk.md#L155-L162)

The conversion fixture checks a term whose inferred type is an alias while its written type is `nat`. The alias mentions a postulate. The scan follows that witness through the inferred term's declaration and keeps the conversion coverage gap. This fixture and the hidden and unused postulate cases are inputs for the certifying dependency work in [#556](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/556) and replay work in [#557](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/557).
