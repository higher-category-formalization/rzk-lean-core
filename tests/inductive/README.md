# Ordinary indexed points (Hub #688)

[Rzk 0.11.4 reference](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/docs/docs/en/reference/commands/data.rzk.md)
and `point.rzk` give the source examples. Run from the child root.

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/inductive/Point.lean
rzk typecheck tests/inductive/point.rzk
```

## What is checked

* `PointData.Environment.install` extends the supplied ordered `CheckedDeclaration` prefix and previous point families with a checked schema. The caller supplies the visible prefix. The check preserves it, reserves ordinary and modal generated names, and rejects empty names and clashes by unqualified name. Only ordinary entries are implemented. `check` alone checks the schema and ascriptions, leaving namespace checks to installation.
* A signature has finitely many uniform small type parameters and zero or one natural index. Points have ordered fields drawn from the fixed natural sort, elements of parameters, equality between natural expressions and direct recursive children. Indices use zero, successor and natural fields at de Bruijn positions counting **all** fields. Every result and child supplies the full parameter spine in order and exactly the declared index arity. A different well-sorted result expression defines a different valid constructor. Out-of-scope, non-natural or circular results fail. All arrow fields are unsupported, including negative recursion. The self marker in an index is rejected even under successor.
* In the fixed `UniverseLimits`, objects and elimination targets have level zero. Classifying those types requires level one. This fragment therefore requires height at least two. There are no large fields or large elimination. `rec-` can depend on the index. `ind-` can also depend on the scrutinee.
* Every proposed `eliminate with` is an already normalized entry, including mode, family identity, arities, ordered methods and level. Each mode may occur at most once. For its type we require literal equality with the generated entry. The method syntax fixes the motive application to the actual constructor and each hypothesis to the preceding child. Re-ascription cannot change a body. An ordinary point has definitional beta and no named `compute with` entry. All such proposals fail. Path rules belong to #693.

## Interpretation and trust

`method_ok` checks the generated augmented telescope and `aligned_entry` relates it to the original one on every assignment. The projection skips only the inserted hypotheses. In the graft test the later equality compares slots 0 and 3, and the result uses slot 6. A slot that does not carry a natural number has a dummy numeric coordinate. Sorted indices cannot select it.

`Tree` interprets a checked schema as a strictly positive indexed Lean type. A tag selects a point. Its dependent payload holds the ordinary fields, with children collected in a dependent tuple indexed by recursive slots. Later fields can depend only on natural fields. Each method receives exactly the children and their motive witnesses. `pack` and its inverses pair them by slot. Structural recursion yields both point computations by definitional equality. For constructor beta, `Application` precomposes a fixed constructor with varying arguments. The general elimination and recursion laws precompose arbitrary assignments, including varying parameter types, motives, branches and scrutinees with varying constructor tags.

This is an intrinsically typed entry interface alongside the ordered declaration history. It does not add a bare assumption, a `Derivable` constructor, or a claim about the initial soundness theorem. The fixed index sort and equality use Lean naturals and lifted equality. The natural example builds its own tree and does not identify it definitionally with that index sort. The Rzk and Lean fixtures are independently checked, with manual correspondence. Resolution of source bytes, self occurrences, names and normalization of proposed syntax are elaboration obligations (#708). General telescopes, higher ranks, modal rules and the remaining release features stay under #530. A compatible model witness is still required by #704, including interaction with the other rules. Downstream work also includes #692 and #701.
