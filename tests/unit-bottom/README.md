# Ordinary Unit and empty-face elimination

```sh
lake --wfail build
lake env lean tests/unit-bottom/Examples.lean
rzk typecheck --rstt-safe=off --json tests/unit-bottom/release.rzk
rzk typecheck --rstt-safe=off --json tests/unit-bottom/release-unrestricted.rzk
rzk typecheck --rstt-safe=off --json tests/unit-bottom/release-cube-unit.rzk
```

The core forms ordinary Unit at the lowest allowed classifier and
uses the existing cumulativity rules to raise it. The inhabitant
`unit` and the typed equation `t ≡ unit : Unit` live in the ordinary
term layer. The cube has its separate unit sort and point.

The pinned source computes an expression at ordinary Unit to `unit`.
The positive source fixture also checks the dependent eliminator
`d : C(unit)` at the result type `C(x)`. The core supplies the typed
Unit equality. Using that equality in general dependent type conversion
belongs to the conversion work unit. [Pinned Unit evaluation](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L1275-L1285)
· [Conversion work unit](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/680)

For `recBOT`, the expected type is formed in the ambient context and
the contradiction is checked against that context's tope assumptions.
The Lean test instantiates an ordinary type variable with Unit and
specializes the cube present in the incompatible endpoint equations.
The original certificate rejects in an unrestricted context. Rzk
v0.11.4 likewise rejects an unrestricted `recBOT` with
`TypeErrorTopeNotSatisfied` and a cube point used as ordinary Unit
with `TypeErrorUnify`. [Pinned recBOT rule](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L1649-L1658)
