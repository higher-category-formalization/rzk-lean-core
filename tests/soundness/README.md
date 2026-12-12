# Track 05 soundness regressions

`run.py` reports each manifest case by checker, mode, pinned revision, expected decision and observed diagnostics. For Rzk the plain and JSON commands run on the same input with the same safety setting. Their exit statuses must agree. An acceptance needs a JSON diagnostic array with no error. A negative case checks the first error's code and line, plus the column and message fragment when specified. The Lean rejection cases check the intended diagnostic and location. The [modal suites](../modal/README.md#locked-case-analysis) include the recursive match, sharp coverage and sharp conversion controls.

The manifest's `paired_rzk` list runs each local file with `--rstt-safe=off` on both pins. The default expectation applies to both unless a `postfix` entry replaces it on the corrected pin. In particular,

- [The variance counterexample](../restriction/ill-variance-lambda-boundary.rzk) succeeds on the release and fails on the corrected pin.
- [The diagonal](../shape/compare-diagonal.rzk) and [the local restriction](../shape/compare-restriction-local.rzk) need the target guard during comparison. Only the corrected pin accepts them.
- [Sharp matching on a two-constructor type](../patterns/sharp.rzk) fails on both pins with distinct explanations. The [invalid cube arguments](../shape/invalid-arguments.rzk) yield two diagnostics. Only the first determines the verdict.

The Lean rows include every [full replay file](../full-verify/README.md). Both the Lake build and the fixture invocations treat warnings as errors. These are separate source and certificate controls. A successful pair does not establish correspondence with elaboration.

Use Python 3, Git, Lean 4.35.0 and Rzk executables for the two source baselines. Check out [v0.11.4](https://github.com/rzk-lang/rzk/tree/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a) and the [post-fix revision](https://github.com/rzk-lang/rzk/tree/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1) separately. Use the official v0.11.4 release binary for the first checkout. For the second, build the pinned checkout with `stack build` and use its installed `rzk`, or use the Linux CI artifact described below.

```sh
python3 tests/soundness/run.py \
  --release-tree /path/to/rzk-release --release-rzk /path/to/release-rzk \
  --postfix-tree /path/to/rzk-postfix --postfix-rzk /path/to/postfix-rzk
```

`--checker lean`, `--checker release`, and `--checker postfix` select subsets. The process exits `1` for an unexpected result and `2` for an unavailable selected checker. The report preserves manifest entries marked `pending` as a separate outcome. The executable's version and digest identify the runtime. Its digest indicates whether it matches the reference build.

`python3 -B -m unittest discover -s tests/soundness` checks first-error selection, exit and JSON consistency, registration of the paired fixtures, and pin-specific overrides. The core build also runs the existing compile-time `TopeTests` certificate witnesses. The Lean replay of identity elimination belongs to #546, and the source-to-model replay belongs to #31. [Tope certificates](../../RzkCore/Tope.lean) · [Identity elimination](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/546) · [Transport verifier](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/31)

## Pinned evidence

- The release reference is the official Linux x64 v0.11.4 binary. Both pinned Rzk revisions carry the same BSD 3-clause license. The eight post-fix fixtures and the Hurkens example are read from pinned Git blobs with the SHA-256 digests in the manifest. The repository contains the independently authored reductions and Lean cases. [Release license](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/LICENSE) · [Post-fix license](https://github.com/rzk-lang/rzk/blob/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1/rzk/LICENSE)
- The post-fix reference is the Linux x64 build from Actions run `46260924252`, artifact `15310087042`, head `3e8ac4d98e4e17e7d355c09978a5ce1e7180de51`. Its source tree and the pinned merge commit resolve to `ccc2e1ed019fbdae969fc6258c8d27ffa9b4d84f`. The archive SHA-256 is `1c1aac23fc6b38d9028bb37373ebba29df8c8de6731e8cd04f5aa8064a0add3e`. On Linux systems with an older libc, the optional `--postfix-loader` and `--postfix-library-path` select a compatible userspace runtime. The reference build was tested with Debian libc6 `2.43-9` extracted into a temporary directory. [CI build](https://github.com/rzk-lang/rzk/actions/runs/46260924252) · [Artifact](https://github.com/rzk-lang/rzk/actions/runs/46260924252/artifacts/15310087042)
- The object-universe reduction and legal schema case exercise the boundary in the Track 05 language profile. The upstream variance and modal fixtures use the ordinary release flags (`--rstt-safe=off`) to reach those rules. The two release modes are run separately for the universe cases. [Track 05 source profile](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/532#issuecomment-7626460266)

## Checking the pinned profile

[profile.json](profile.json) follows the 17 rows of the [#682 crosswalk](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/682#issuecomment-7638456687). It records a primary row for each production in the pinned grammar. A production can need several rules. Each row names a representative constructor, theorem, bounded Lean suite and source controls. The options entry tracks captured inputs and diagnostic behavior separately.

```sh
lake --wfail build
python3 -B -m unittest discover -s tests/soundness
lake env python3 -B tests/soundness/check_profile.py \
  --release-tree /path/to/rzk-release --postfix-tree /path/to/rzk-postfix --list
```

The audit reads both grammar blobs from their pinned Git revisions, resolves aliases and checks declaration kinds in the compiled Lean environment. Pass `--crosswalk FILE` with the original Markdown comment to compare its first column directly. The offline tests check the row and primary production fingerprints and require every local Lean file and every local Rzk file on both pins. Run the matrix above to check the actual decisions. The audit cannot establish the adequacy of a control, the meaning of a theorem, completeness of replay or source correspondence.

| Counterexample | First required Rzk failure | Bounded Lean control |
| --- | --- | --- |
| Hurkens | Release safe mode rejects the object type of V at 31:1. With safety off the release accepts the file. | [Diagonal](../full-verify/Diagonal.lean) rejects the same-level product and self-application step. |
| Invalid identity endpoint | The corrected checker fails invariant term comparison at 6:6. | [Diagonal](../full-verify/Diagonal.lean) accepts the forgetful map and rejects it as endpoint equality. |
| Recursive flat match | The corrected checker reports recursion at 8:6. | [Match](../modal/Match.lean) checks the recursive diagnostic. |
| Sharp disjunction | The corrected checker fails to establish the proposed cover at 6:13. | [Cases](../modal/Cases.lean) checks coverage with the same branches. |

For the three `reserved-*-S` cases the release fails on unsupported sharp matching. Only the corrected pin distinguishes the two generated-name collisions from the spare-name control. Higher and indexed path constructors are also explicit unsupported inputs. These early failures give no evidence about later checks.
