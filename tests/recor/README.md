# Two-branch tope elimination

```sh
lake --wfail build
lake env lean tests/recor/Examples.lean
rzk typecheck --rstt-safe=off --json tests/recor/release.rzk
rzk typecheck --rstt-safe=off --json tests/recor/release-uncovered.rzk
rzk typecheck --rstt-safe=off --json tests/recor/release-overlap.rzk
```

The two-branch rule checks the expected type and each branch under
its guard. The branches agree at that type on their intersection, and
their union covers the current tope context. An entailment of a
guard gives typed computation at the corresponding branch. Ordinary
weakening, cube substitution, and tope refinement preserve the
required judgments.

The Lean example uses a domain consisting of the two endpoints, with
different terms on each endpoint. Agreement holds on the empty
overlap. Refining the domain to one endpoint gives its computation,
and the proof survives cube specialization. The nondegenerate interval
edge shows why the endpoints alone cannot cover the unrestricted
interval. The overlap rejection uses two typed terms on the same
inhabited face, and the unrefined example has no left branch computation.

Rzk v0.11.4 accepts the refinement and postcomposition controls and
rejects the uncovered and incoherent cases. The exact tagged tree has
`happy-tope-rec-and-restrict.rzk`. The filename
`happy-recor-decided-at-refinement.rzk` cited by #544 is absent at that
revision. The committed standalone controls include both refined endpoints,
specialization to zero, and a postcomposed boundary at a multi-face
type. Lean checks the two-branch core with one expected type. Rzk also
prunes vacuous restriction faces during branch checking and computes
a common syntactic branch even before a guard is entailed. These source
features remain for broader conversion replay. [Tagged recOR and restriction fixture](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/test/typecheck/cases/happy-tope-rec-and-restrict.rzk)
· [Pinned branch checking](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L923-L954)
· [Pinned evaluation](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L1338-L1343)
