# Original covariant Yoneda: explicit premise check (reference only)

Source: organizational [09-yoneda.rzk.md, exact commit](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/09-yoneda.rzk.md#L79-L209), Git blob `34d0598947aa84b14e1cb80f232da78c0dc06c95`. The [source CI](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/.github/workflows/rzk.yml) specifies Rzk 0.11.4. No edit, fork, or write to the Rzk library is required.

| Reference item | Actual source requirement in this client |
|---|---|
| `evid`, lines 79–84 | Evaluates `φ a (id-hom A a)`. No Segal/covariance/FunExt argument. |
| `yon` and `evid-yon`, lines 90–100, 106–114 | Covariant transport and its identity law. Neither the inverse nor this triangle requires a FunExt argument. |
| `yon-evid-twice-pointwise`, lines 135–155 | Pointwise twice, via naturality and the left-unit path. Not itself equality of transformations. |
| `yon-evid-once-pointwise`, lines 161–171; `yon-evid`, lines 178–187 | Two distinct applications of `eq-htpy funext`: first over arrows with fixed target, then over objects. |
| `yoneda-lemma`, lines 198–209 | The separate client passes **one** `FunExt` value to the theorem along with the Segal and covariant data; it does not pass ExtExt. The nearby `extext` assumption at line 27 is not an argument to this theorem. |

**Checked, not just searched.** The positive client passed on the unmodified source prefix (all 13 HoTT files and the 8 simplicial-HoTT files through 09). To inspect real dependency use without importing unrelated postulates, a second run passed on a sufficient reference slice: 192 original definition blocks from 15 source files, 50 variable/group declarations and 2 file-scoped `#assume funext : FunExt` declarations, no `#postulate`, no admitted hole flag. The lexical filter is conservative, not a proof of minimality. Selected definition text is retained; in a section only variables needed in that slice are kept. Omitting the FunExt argument is rejected at the intended application (required FunExt, got universe-valued A). This tests this signature, **not** impossibility of any proof without FunExt. No claim of a warning-free Rzk run: the original prefix reported 84 warnings; the reduced run one shadowing warning.

**Reproduction.** Give the script a checkout of organizational sHoTT at `76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae` and a new, nonexistent output directory outside it. Each of the 21 exact source-file blobs is checked before projecting. With the checker on PATH, from this fixture directory:

```sh
SRC=/absolute/path/to/rzk-shott
OUT=/absolute/path/to/new-projection
python3 SliceReference.py "$SRC" "$OUT"
rzk typecheck "$SRC"/src/hott/*.rzk.md "$SRC"/src/simplicial-hott/0[2-9]*.rzk.md AuditClient.rzk +RTS -N1 -A1m -M450m -RTS
rzk typecheck "$OUT"/sliced/*.rzk AuditClient.rzk +RTS -N1 -A1m -M450m -RTS
# Expected rejection at negative-uniform-source-client, specifically expecting FunExt.
rzk typecheck "$OUT"/sliced/*.rzk MissingFunExt.rzk +RTS -N1 -A1m -M450m -RTS
```

**Do not promote across languages.** This is original Rzk, not a checked mRsk→C1 equivalence proof. Core #280 supplies separate source linkage for *evaluation*. The frozen Lean analytic branch proves an equivalence for the same mathematical map using a geometric construction; it does not interpret either call to synthetic FunExt or the full source `is-equiv` term. The model, review, package-build, and integration gates remain open.
