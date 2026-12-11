# Executable invariant conversion

`RzkCore.ConversionCertificate` checks explicit finite traces against the
invariant `typeEq` and `termEq` judgments. Each node computes its exact goal
and its ordered premises. For β steps it computes the substituted body
and type. It checks the cube sort and active guard for a shape application,
the appropriate boundary or branch under its guard, and the two relative
entailments and overlap equality for a restriction comparison. A refinement
supplies one entailment certificate for each original tope assumption.
Congruence, Unit η, empty-face equality, equivalence steps, and common
classifier lifting use the existing typed constructors.

A premise checker takes an exact judgment and returns its derivability
conditional on the dependencies it reports. The premise checker must
report every declaration and assumption it consults. The conversion checker checks
the raw scope and universe bounds of each goal. It rechecks every reported premise reference against the current
valuation, height, and scope. Declaration keys must resolve to the
exact earlier judgment. The ordered declaration checker authorizes
external assumptions. The verifier retains all accepted premise
dependencies. Use the bounded adapter for its supported typing
fragment or supply a stronger formation and typing checker. The closed
adapter accepts comparison traces with empty dependency lists.

The declaration adapter uses the same ordered environment, keys, level
valuation and height for the whole trace. A named unfolding cites the
already elaborated equality of a specific earlier declaration instance.
Its key and both endpoints must match. Binding source names and bodies to
those raw equality judgments belongs to elaboration. The raw core has no
new constant reduction rule. The trace reports its uses under conversion
dependencies. The ordinary argument pass reports the dependencies of
named schema arguments separately. The ordered checker verifies
authorization and computes the transitive report.

The replay has typed β and boundary checks, a reversed cover with
β-related branches, a refined guard check and ordered environment tests.
The two variance reductions use checked formation and typing witnesses
for both sides. The identity comparison requests invariant equality of
the second endpoint. The lambda comparison requests invariant equality
of the bodies at the common classifier under the binder. Both reject the
available directional forgetting witness at that premise. The Lean
fixture adapter supplies previously proved typing judgments for these
reduced programs. The upstream Rzk replay checks the exact source
fixtures and their intended diagnostic. [Pinned soundness suite](../soundness/README.md)

```sh
lake --wfail build
lake env lean tests/conversion-certificate/Replay.lean
python3 tests/soundness/run.py --checker lean
```
