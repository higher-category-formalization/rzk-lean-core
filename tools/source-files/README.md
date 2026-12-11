# Pinned file and declaration correspondence

Start with the Git trees from [the dependency scan](../corpus/dependencies/README.md).
Check out [Rzk v0.11.4](https://github.com/rzk-lang/rzk/tree/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a)
separately. With Stack, Python 3.10+, PyYAML and the repository Lean toolchain,
run from the Core root. Set RZK, FORMALIZATIONS and SHOTT to absolute paths.
Use a trusted, clean parser build.

```sh
test "$(git -C "$RZK" rev-parse HEAD)" = fbd8b2676c1aeabdad4ec3fc4df8b0948218584a
stack --stack-yaml "$RZK/stack.yaml" build rzk:lib
scratch=$(mktemp -d)
export RZK_PARSER="$scratch/parse"
stack --stack-yaml "$RZK/stack.yaml" exec -- ghc -package rzk-0.11.4 -package aeson \
  -Wall -Werror -outputdir "$scratch" -o "$RZK_PARSER" "$PWD/tools/source-files/Parse.hs"
lake --wfail build
lake env lean -DwarningAsError=true tests/source-files/Replay.lean
python -B -m unittest discover -s tools/source-files
python -B tools/source-files/capture.py formalizations "$FORMALIZATIONS" "$RZK_PARSER" "$scratch/f.json"
python -B tools/source-files/capture.py shott "$SHOTT" "$RZK_PARSER" "$scratch/s.json"
lake env lean --run tools/source-files/Driver.lean "$scratch/f.json"
lake env lean --run tools/source-files/Driver.lean "$scratch/s.json"
```

The first argument of the driver is always an **independently regenerated**
capture. An optional second capture must decode to the same input. The
single-input smoke test resolves every module, then selects the last site.
Never use exporter output as the first argument.

| Project | Git sources | Modules | Resolved exports including generated names |
| --- | --- | ---: | ---: |
| formalizations | d171b847 (216), vendored rzk-lang/sHoTT f3176d91 (27) | 243 | 3,465 |
| organizational sHoTT | higher-category-formalization/rzk-shott 76c5b0cb | 33 | 1,807 |

The manifest and each raw file have SHA-256 digests. A second digest covers
the release parser's literate extraction with original line numbering. Command
spans start at the parser's one-based position and extend to the next command
or the first line past the input, including intervening whitespace. Both ASCII
and Unicode syntax go through the release grammar. Even aliases with identical
printed forms retain different raw commitments.

## Theorem and trust boundary

* Trusted outside Lean are Git object retrieval, UTF-8 decoding, manifest
  expansion, SHA-256, JSON transport, and the pinned Haskell parser, layout,
  Markdown, positions and printer. The helper projects written names, patterns,
  explicit uses, hole markers and variable/application trees. Its generated
  names follow the release's constructors, eliminators and path computation
  names for valid data commands. Their generation and the type checker's
  acceptance of a datatype are **not** proved. A capture records the selected
  CLI profile. Parsing alone does not run that profile's type checker.
* Lean checks a duplicate-free mounted order, every exact import prefix,
  absence of reported holes, section nesting, scoped parameter stacks, explicit
  uses, global uniqueness, generated slots and qualified sites. Each row keeps
  the complete earlier directive history newest first with file and section
  locations. The history binds set/unset choices even when an option is later
  overridden. Interpreting their effect, including CLI overrides, is upstream.
  The section parameter list describes active slots before generalization.
  For nested sections the release flattens inner commands. Parameters survive
  until the outermost explicit close. Lexical paths retain the inner names.
  Full term resolution and implicit argument plans remain separate.
* `accepts_sound` recovers the requested site and its exact row from this
  resolution, with manifest order, every import prefix and hole exclusion.
  `verify_sound` additionally connects an open, ordinary named application
  to #557's independent derivation. The local telescope uses newest-first
  binder names followed by active section parameters. Lookup prefers locals.
  Prior entries must be an ordered subset of visible exports. As in #557, the
  caller supplies the verified typed context and transparent instances at
  those identities. Their elaboration from annotations, authorization of any
  assumptions, dependency accounting and section closing are separate premises
  for full verification. This API does not turn a postulate into a proof.
* The driver tests cover a real two-file parse, shadowing, generated names,
  option edits, a stale import, section escape and a named hole. The Lean
  examples check actual resolution and an independent bounded certificate.
  Resolving the full manifests makes no assertion that all their terms
  project to this small certificate language.
