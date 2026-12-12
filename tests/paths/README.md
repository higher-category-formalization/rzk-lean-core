# Point and path computation

The input to [PathData](../../RzkCore/PathConstructors.lean) is a resolved
signature. The reference is Rzk 0.11.4 at
`fbd8b2676c1aeabdad4ec3fc4df8b0948218584a`, in particular
`docs/docs/en/reference/commands/data.rzk.md` (path constructors),
`rzk/src/Rzk/TypeCheck/Decl.hs` (endpoint images) and
`rzk/src/Rzk/TypeCheck/Decl/Data.hs` (methodTy and computeTy).

## Scope of verification

* A small unindexed family takes small type parameters followed by maps
  between them. The point prefix uses the type parameters of PointData.
  Maps are fixed additional parameters. Every constructor head in this
  syntax implicitly uses the whole fixed parameter spine. The path target
  must also declare that spine explicitly. Fields are parameter elements
  or recursive points. One path follows the point prefix. Fields are
  numbered in binder order. Map and point heads refer to earlier slots.
  Check generated names against each other and the supplied earlier
  ordinary declarations and point families. The [ordered checker](../full-verify/README.md#ordered-computation-witnesses)
  uses this check at installation and verifies local witnesses separately.
* Given this prefix and the ordinary recursor or inductor, requests
  check the normalized **path part** of a proposed type. The surrounding
  motive, point methods and tail are fixed by the signature and mode.
  Recursion uses a small result type. Induction uses a small family.
  In the path method each recursive field contributes its own hypothesis.
  Images reduce at points using the corresponding point methods.
  In a computation entry each such hypothesis is instantiated with the
  section at that field. The action is ap or apd along the constructor.
  Only apd transports the starting image. The computation entry is opaque.
  `verify_sound` checks these references and spines. `equation_subst`
  includes substitution of a point application for a recursive variable.
* For an interpretation of the resolved heads, `Kernel.generated` derives
  formation of the specialized computation type in the shared kernel.
  It builds ap/apd by J, including a second J for transport in apd.
  The supplied names include an already specialized section. The carrier,
  endpoints, path, J motive and reflexivity case must check, as must the
  branch at the point images and the comparison of its type with the J
  instance by point computation. The conclusion supplies neither a term
  of the law nor judgmental computation on the path. The kernel type
  reindexes by checked term and cube substitutions.
* Parsing, name resolution and correspondence with the full source
  telescope, general conversion of re-ascriptions, arbitrary field telescopes and modal eliminators are
  outside this check. Indexed paths and higher paths are rejected by the
  pinned release too. See Hub #530, #701 and #708 for integration.
* Hub #704 still needs actual carriers, constructors, stable elimination,
  strict point computation and propositional path laws for **every**
  accepted signature. These include the circle (base, loop), pushouts
  of arbitrary spans (inl, inr, glue), truncation (inc, squash) and
  recursive point prefixes. The Unit example below tests type formation
  only. It supplies no model of the circle.

## Controls

Run `lake --wfail build` and
`lake env lean -DwarningAsError=true tests/paths/Entries.lean`.
The tests instantiate the kernel theorem on two independent path
variables. Ordinary function β compares the point images. The same
conversion trace for J succeeds on reflexivity and fails on a free path.
They also check both nested binders of apd and audit the theorems.

Run `rzk typecheck tests/paths/positive.rzk` with the pinned release.
It checks point β by reflexivity and uses generated entries for circle
recursion, dependent pushout induction and truncation recursion.
Run each remaining file separately. `conversion.rzk` changes only the
loop proof to reflexivity. It and `swapped.rzk` must fail unification.
`higher.rzk` and `indexed.rzk` must report unsupported declarations.

## Several paths over one point declaration

[PathFamily](../../RzkCore/PathFamily.lean) checks a nonempty family
after all its points. Each path has its own fields, endpoints and
computation names. The point declaration, parameter spine, maps and
ordinary eliminator names are shared. All names are reserved together.
[Declaration tests](../full-verify/PathFamily.lean) include collisions
with another path's generated names and a change to the last parameter map.

The [two-path fixture](family-two.rzk) uses two paths with identical
endpoints. Selecting the [wrong computation](family-wrong-method.rzk)
or [swapping the methods](family-swapped.rzk) still fails. The Lean
[local witnesses](../full-verify/PathWitness.lean) specialize the paths
to loops on Unit. Joint replay requires one checked witness per path
in order, using identical point and method tables, context, carrier,
mode, motive and section. Unused table entries must agree, but are
not thereby assigned a type. Only the specialized equations are checked.

`Ordered.checkedFamily` expands this joint check into an ordered
declaration and the exact sequence of lookups, subject to freshness
in the other namespaces. Separate uses may instantiate the declaration
differently. No global eliminator or judgmental path computation is added.
