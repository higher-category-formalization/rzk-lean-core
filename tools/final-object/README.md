# BR-1 source input for constant finality

[Hub #699](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/699)
binds the [actual source](https://github.com/higher-category-formalization/rzk-formalizations/blob/d171b847b3e968dcc04bd3b42903b78b03f4ca1d/src/categories/01-final-objects.rzk.md#L8-L22)
to a **raw verification input**. The output JSON includes the closed goal,
37 instances including the root, the ordered earlier environment, and a
plan with the pinned module manifest and exact source commands. The root
is a function taking FunExt explicitly as its first argument. The checked
history has no external assumptions. This says nothing about discharging
that parameter at a use site.

## Reproduce

Use Lean 4.35, Python 3.11+ (without -O), Rzk 0.11.4 and the pinned Git
trees from [source-files](../source-files/README.md). Generate the independent
formalizations capture as `$scratch/f.json` there. From the same checkouts
generate the [#666 dependency evidence](../corpus/dependencies/README.md)
as `$scratch/deps.json` and the [#669 universe report](../corpus/universes/README.md)
as `$scratch/levels.json`. Use the current compact schema for #666.

The trusted finite elaborator uses two fixed project research helpers.
In a clean directory `$scratch/helpers`, save the **first Python code block**
from each original note, without fences, trimmed and terminated by one LF.
Review these external helpers before executing them. The SHA-256 values
in `generate.py` identify the exact versions.

* [#707, comment 7630089798](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/707#issuecomment-7630089798) as `verify_final_object.py` extracts the 38-definition slice and five supplementary checks.
* [#703, comment 7630452425](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703#issuecomment-7630452425) as `verify_bridge.py` supplies the finite elaboration, including fresh section slots and implicit applications.

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/source-replay/Audit.lean
python -B "$scratch/helpers/verify_final_object.py" --create \
  --formalizations "$FORMALIZATIONS" --upstream "$FORMALIZATIONS/dependencies/sHoTT" \
  --rzk "$(command -v rzk)"
python -B tools/final-object/generate.py "$scratch/helpers" "$scratch/f.json" \
  "$scratch/deps.json" "$scratch/levels.json" "$scratch/plan.json"
lake env lean -DwarningAsError=true --run tools/final-object/Driver.lean \
  "$scratch/f.json" "$scratch/plan.json" emit "$scratch/request.json"
lake env lean -DwarningAsError=true --run tools/final-object/Driver.lean \
  "$scratch/f.json" "$scratch/plan.json" check "$scratch/request.json"
```

The capture and plan are trusted, independently regenerated inputs. Only
the final argument to `check` is exporter-controlled. The observed plan
SHA-256 was `0de2d15bf0a0ce9908c3de870adcdd6178a565f4e0a89b6c5a9e82b9d2520d18`.
The request SHA-256 was `2131d1d4cd8681a851d1cf7d218a6a8dcc5d57acaf38cc10dcd3ce8f8b173cfe`.

## Evidence and limits

* The root's seven written references agree with #666. The lookup ledger
  also records all 19 distinct earlier declarations inspected when
  elaborating the root, including unfolding and type comparison. It includes
  ordinary lookups, so these two lists can overlap. Reduction caches are
  cleared between declarations. #669 explicitly skips this source template.
  We supply the finite rank proposal of #703 instead and check the
  assignment 0, the two higher signature levels and height 3 through #553.
* The independent adapter supplies the closure, lexical binding, section
  abstraction (including the slice's scoped funext at eq-htpy), level
  decoration, implicit spines and reduction consultations. It projects the
  single shape schema Δ¹ to the full interval, represents the two faces
  by a disjunction and recOr, inserts explicit forgetting witnesses, and
  applies the based J motive under the two kernel binders. These choices,
  their completeness, the #698 parser and Git boundary remain trusted.
  The upstream check is a comparison. No supplementary test becomes a premise.
* Lean resolves the complete #698 input, locates the pinned commands and
  expands the 37 ordinary templates in dependency order by capture-avoiding
  substitution. It checks surviving slots against the two ledgers and
  compares the FunExt domain and annotation with the earlier definition.
  #556 checks exact references including judgments, #553 checks object
  scope, levels and schema saturation. Every earlier entry must occur in
  the transitive support of the root.
* `accepts_sound` identifies the actual audited root and all prior judgments
  and ledgers. `exact_replay` proves uniqueness at fixed inputs. The
  recording verifier authenticates footprints only. BR-1 (#697) must still
  check the derivations, including conversions and all required η laws.
  The BR-3a consumer (#707) needs the interpretation and transport.
* The driver exercises a swapped module, missing direct and conversion
  dependencies, a missing declaration, a changed level, low height, a
  different goal, a removed FunExt binder and altered profile flags.
