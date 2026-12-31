# From one open region to the full test family

## The local equality

Fix any continuous scalar matrix element `F` of a one-field vector.
Suppose its integral against every zero-integral profile in `O` is
zero. For arbitrary compact smooth functions `f,g` supported there,
apply this hypothesis to

~~~text
(∫ g) f − (∫ f) g.
~~~

This gives the [cross identity](LvtCross.lean) even when both
integrals vanish. Apply [local distribution uniqueness](LvtUnique.lean)
first in one variable and then in the other. It follows that
`F(x) = F(y)` for any two points of `O`, including points in
different components.

The [one-point continuation](LvtExtend.lean) extends this equality
from `O` to the entire positive time half-space. The comparison
function in the tube is the constant value at one selected point.
Hence a zero-integral test in any window kills that component.
[Returning to the diagonal](LvtEnd.lean) proves the equivalence.
This argument deliberately keeps the possible constant term.
Centering and vacuum uniqueness enter when we use the
[null-label theorem](../overlap_vacuum_test_rank_20261231/VfnEnd.lean).

## The finite selection

[Rescale](LvbShrink.lean) a profile by the inverse of one plus a
bound for the finitely many seminorms. This preserves support and
zero integral. [Undoing the rescaling](LvbUndo.lean) shows the
vanishing condition is unchanged. The dimension descent now runs
entirely inside the bounded class. [The result](LvbEnd.lean)
identifies the exact kernel. The extra free-null implication gives
the one-way condition used by the scaling proof.

## The comparison

Take the finite family before passing to any limit.
[Sum the bounds](LvlSum.lean) over each ordered pair in the family.
The real part of every four-slot term is compared separately.
This includes cross terms between distinct probes. [Combining the
two comparisons](LvlEnd.lean) returns the fixed-test criterion.
The argument uses the existing [order of limits](../overlap_schwinger_levels_20261231/PROOF.md)
and leaves the physical estimates explicit.
