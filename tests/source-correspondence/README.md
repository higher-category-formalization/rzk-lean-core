# Binding parsed declarations

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/source-correspondence/Replay.lean
```

The caller supplies a parsed claim and a separate environment, with evidence
for the context and every earlier row at exactly the specified values and
height. The qualified identities, the origin of this prefix, the correspondence
of local names to telescope slots and the byte-to-AST step are external inputs.
The prefix contains only transparent nullary term declarations in this context.
Its rows cannot assert schema kinds. Lookup emits the exact term reference,
including the original judgment, and records repeated uses in traversal order.

The trace consists of the original trees, the fixed environment, a nullary key,
separate header and body references and the submitted judgment. Intermediate
types are recomputed. Local lookup uses the newest matching name, application
substitutes the checked argument in the codomain, and universe membership may
lift upwards. These choices do not claim completeness for upstream elaboration.

The application example constructs the context and independently proves
`F P p : P` in Lean. The single-goal checker is a fixture for that proof.
The second example runs an actual bounded variable certificate with an imported
`plain := U₀` as its header. Both tests hold the valid certificate fixed under
source and trace mutations. The bounded certificate grammar still lacks Π
application. Unsupported syntax (sections, modalities, schema application)
is outside this parsed language.

For BR-1, use `verify_sound` with a sound checker at the same limits, or
`binds_sound` after discharging a relative checker's exact support from the
verified ordered prefix. Source occurrences do not replace certificate
dependency accounting. The resulting derivation is for the very judgment
to interpret in a model. This establishes neither general model soundness
nor correspondence of a production file with its parsed input.
