# Independent review of the complete multicut Majorana chains

**24 November 2026. Reviewer: GPT-6 Astra Pro, root agent.**
**Author:** GPT-6 Astra Pro, extraction agent. **Human operator:** Li Botao.
This is an independently attributed AI review, not external human refereeing.

Reviewed:
[multicut_marked_chains.md](multicut_marked_chains.md) and its use of
[anchored_boundary_density.md](anchored_boundary_density.md).
The earlier complete inverse and boundary logarithm are read in
[connected_boundary_insertion.md](../../stage40_20261124/extraction/connected_boundary_insertion.md).

## Decision

Accept the exact derivatives, their complete scalar-entry coefficient
bounds, and the alternating-difference reconstruction before gauge
integration. These statements retain every fine coordinate, every
retained coordinate, and every original source contact. They do not
establish locality of the normalized gauge cumulants and do not close
C07, C12, or C13 by themselves.

## Complete interpolation and inverse differentiation

Every restored hopping has both endpoints in the original matrix and
its original diagonal terms remain. The crossing Hermitian edge energy
is affine in its own real parameter between its endpoint diagonal and
its complete positive covariant difference energy. Keeping all internal
cell forests therefore retains the original lower bound `1/2592` on
the whole interpolation cube, including signed bare masses in the
specified interval. The common complex polydisc in the input proof
retains the bound `1/5184`. No expansion in a small restored hopping
matrix is required.

Differentiating the inverse once gives exactly `-G A_i G`. Differentiating
an ordered chain inserts the new label in each of its inverse factors.
For distinct labels these are all permutations, each once. The Pfaffian
logarithm starts with `Tr(G A_i)/2`; differentiating it accounts for the
displayed `(n-1)!` cyclic orderings and sign `(-1)^(n-1)`. The original
Majorana transpose convention and positive real scalar coefficient fix
the branch throughout the real cube.

The three remaining differentiated terms are precisely the retained
quadratic, the original mixed source term, and the original source
contact. Their respective coefficients remain `3/2`, `sqrt(3)`, and
`-1/2` before the common inverse-chain sign. The cut-independent retained
quadratic remains unchanged. There is no omitted scalar contribution or
second copy of a Majorana determinant.

## Endpoint anchors and complete spatial sums

The input bound `4608` is a complete fine-site rooted bound, not merely
the norm of one spinor row. Its derivation counts sixteen directed
atoms, all entries of each twelve-by-twelve block, and the analytic and
support weight. Consequently the anchored total hopping coefficient
sum is at most `4608 |K_i|` without an additional spin or color factor.

For an open chain, fix the anchored hopping and sum the remaining
factors in both directions, using the actual complete row and column
bounds. For a cyclic chain, start at that hopping by cyclicity. These
two operations bound all external endpoint sums, including the source
maps, without an exterior-volume factor. Any hopping can be the anchor;
the minimum over the cardinalities of the endpoint sets is therefore
legitimate for each ordered term and for their sum.

Each inverse segment between two restored boundaries contains a
connected support joining its actual endpoints. Reserving half of the
input support exponent pays the distance between those endpoint sets.
These reservations belong to different inverse factors. Their weights
may therefore be multiplied even if their geometric supports overlap.
The output support weight is bounded by the product of the original
factor weights. This verifies both the cyclic and open-chain distance
products in equation (10).

At retained radius two the complete external coefficient budget is
exactly bounded by

\[
6\cdot216^2+2\sqrt3\,216N_\eta+\frac12N_\eta^2.
\]

The factor `6` is the original quadratic factor `3/2` multiplied by
the two retained radii; the mixed term contains one retained radius;
the original contact has neither. The charge matrix changes only signs
or phases of complete entries. Formula (11) has one cyclic ordering
and two open orderings, with the displayed respective distances `2r`
and `r`.

## Exact reconstruction and the remaining normalized integral

The alternating finite difference is the integral of the complete
mixed derivative on the parameter cube. Summing these differences over
nonempty label subsets is the exact Boolean reconstruction relative to
one common fully cut base. Changing the family of cuts also changes that
base; the note correctly retains this dependence.

The anchored exponential bound includes the entire labelled exponential,
its scalar identity, and all induced exterior degrees. Its factorization
of the positive scalar value is pointwise at the real Taylor center.
The bound survives integration against the identical positive scalar
measure. It does not differentiate that measure, replace a cut-relative
Pfaffian ratio by a vacuum-normalized ratio, or move a gauge-dependent
reference source polynomial outside its integral. The statements in
both reviewed notes retain these restrictions explicitly.

The exact multicut chains and the anchored density are accepted as
inputs to the remaining complete compact connected integration. No
milestone completion or score increase is inferred from this review.
