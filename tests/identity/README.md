# Based identity elimination

```sh
lake --wfail build
lake env lean tests/identity/Examples.lean
rzk typecheck --rstt-safe=off --json tests/identity/release.rzk
rzk typecheck --rstt-safe=off --json tests/identity/release-reversed-path.rzk
```

The identity type checks both endpoints against the same formed type.
Reflexivity inhabits the identity of a term with itself. The based
eliminator takes a fixed anchor, a motive over an endpoint and its
path from the anchor, and the base case at the anchor and reflexivity.
It checks the supplied path in that orientation. The resulting type
instantiates both motive variables. The β equation has the same
instantiated type on both sides.

The motive has its own permitted classifier. The tests transport a
term of a variable type to a different variable type along a supplied
identity, show the exact result type and its weakening, and check β.
Another test eliminates from Unit into a higher classifier. The path
in the transport example does not derive a definitional equality of
the two endpoint types in the tested context.

Rzk v0.11.4 checks the corresponding transport and β definitions with
`idJ` and rejects the reversed-path control with `TypeErrorUnifyTerms`.
Rzk writes the motive as a function. The core stores the body under
two binders and instantiates it directly. Source elaboration and model
soundness remain separate work. [Pinned typechecking rule](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L1883-L1902)
· [Pinned computation](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L1331-L1336)
