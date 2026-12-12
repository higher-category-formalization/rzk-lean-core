# Resolved pattern compilation

Source revision `fbd8b2676c1aeabdad4ec3fc4df8b0948218584a` (Rzk 0.11.4).
See [PatternCompilation](../../RzkCore/PatternCompilation.lean),
`docs/docs/en/reference/match.rzk.md`, `Foil/Names.hs` desugarTuple,
`Foil/Convert.hs` bindings, `TypeCheck/Judgements.hs` checkMatch and
motiveFromGoal, and `TypeCheck/Decl/Data.hs` methodTy.

## Fixed inputs and output

The caller fixes the parsed source including spans, qualified names
and checked prefix. As in Hub #557, source bytes, resolution and the
provenance of these inputs still need separate checks in #708.

* A binder uses `Source.synth` on its scrutinee. Each ordinary local
  becomes a typed projection in the same context. Unit introduces no
  names. Tuples associate to the left. The second component uses the
  first projection in its type. Substitution into the body supports
  local and imported names and explicit application with exact domains.
  The result records both resolutions, imported uses and terms in scope.
  `scope_subst` and `expansion_subst` transport scope and typing under
  checked substitutions. Unit η and the two Σ computation rules apply
  at every split. There is no projection from a modal first field.
* A match uses the prefix's resolved declaration kind. For a point
  signature the prefix supplies a fixed local scrutinee (including
  parameters and index), a named small result family and typed prior
  method symbols at that instance. These types use #688's intrinsic
  point family and its argument and hypothesis types. A symbol is fixed
  by its qualified identity independently of the submitted arm. This
  pass checks the source spine against those types. It does not establish
  the prior methods from their source definitions.
* Written `into C` selects induction. The supported inferred goals are
  a named family at an unindexed local variable and a fixed result type.
  The latter selects recursion. An indexed dependent goal needs explicit
  `into` here. The release abstracts the scrutinee but keeps the ambient
  index fixed in an omitted motive. In `index.rzk` it consequently
  rejects the branch that tries to replace n by i. Store the selected
  family and mode with the checked spine. No invariance of rerunning
  inference on a different scrutinee is assumed.
* Each point arm is an explicitly applied earlier method. Its head
  must resolve at this constructor and its arguments must be the bound
  names in exact generated order. Names are distinct and nonempty.
  Recursive fields immediately bind their own hypotheses. The method
  receives the packed dependent payload and each child paired with its
  own hypothesis. `Compiled.coverage` and `Compiled.permute` connect
  source arms, including their spans, to the methods in declaration
  order. `Compiled.value` has the family at the checked subject.
  `Compiled.compute` gives point computation in both modes.
* A guarded Shape arm has one cube variable and an explicit family.
  The checked Shape method supplies typing and computation under the
  original guard. Higher inductives require a separate method for
  each path, with transport for induction and an opaque computation
  law. `elaborateMatch` reports this boundary instead of dropping path
  constructors. Use the explicit #693 interface for those entries.
  Modal matching is outside this pass (#702). The [guarded point replay](../realization/README.md#resolved-point-matches)
  checks an explicit family and method by their earlier instance keys.
  General body elaboration, anonymous methods, conversion, arbitrary
  scrutinees and checking the implementations of point methods from
  source remain #705 and #708.

## Indexed point programs

[PointReplay.run](../../RzkCore/PointReplay.lean) takes a closed ordinary
history, a resolved point instance, a proposed eliminator and a match.
It checks the ordinary certificates and installs the signature locally
against the resulting names. This rechecks the height, positivity,
parameter and index spines and the exact generated eliminator. The
family and the selected method names must also be fresh. This local
namespace test compares unqualified names, so it can reject imports
from different modules with the same spelling.

The result contains the ordinary history, the eliminator, the motive
name, the method names in constructor order and the resulting dependent
function. `Accepted.compute` identifies each lookup and proves the
equation at that constructor, including the recursive hypothesis for
each child. `Accepted.exact` identifies the reported methods with the
heads in the arms. `Accepted.permute` proves that permuting complete
arms preserves the ordered method list and the function. The
[program tests](Matches.lean) exercise both induction and recursion on
an indexed tree and inferred induction on an unindexed two-point type.

The instance fixes small parameter types, a local scrutinee, a small
motive and a lookup of intrinsically typed Lean implementations. These
are explicit inputs to this judgment. The checker does not infer them
from the source or turn them into ordinary declarations. Only the
ordinary prefix projects to unconditional kernel derivations. General
method bodies, cross-fragment conversion and authentication of the
resolved instance remain open.

## Controls

Run `lake --wfail build` and
`lake env lean -DwarningAsError=true tests/patterns/Matches.lean`.
The indexed tree has two recursive arguments separated by an index
and equality field. The tests use the right hypothesis for height and
the left for equality at the output index. The hypotheses are distinct
even when the two child indices coincide. The inferred unindexed match
computes a different value for each nullary constructor.

Run `rzk typecheck` separately on each fixture. `positive.rzk` checks
a reversed dependent match against the generated eliminator, computes
right height, infers an unindexed family and destructures a triple.
Seven negative files isolate branch arity, duplication, omission, a
foreign constructor, swapped hypotheses, the free index in an omitted
motive and unsupported sharp matching. Error sites in Lean are supplied
source spans, not byte offsets reconstructed by the checker.
