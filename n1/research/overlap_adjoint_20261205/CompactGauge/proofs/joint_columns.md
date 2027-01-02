# Several simple ideals at one point

## The gauges and the readings

Use the fixed periods and the one fit on each component
orbit in [the physical prescription](compatible.md). Work
in a contractible parallel frame for the component group.
Keep the entire list of simple colors on the base. All
identifications in what follows refer to this frame, with
the induced permutations and diagram maps on changing it.
A frame at the boundary of a period is continued on the
cover. The test for a spin return uses the original sign.

The vector space of connection and spin readings at a
point is the graded tensor product of those of
[the separate readings](marks.md) **including** their units.
In fact the Haar projector for invariants under the
connected group is the product of the separate projectors.
The finite central kernel acts trivially in every adjoint.
After fixing total weight, reorder the exterior generators
into factor order with the sign of the permutation on
odd letters. The multilinear coefficients are the symmetric
and exterior powers of direct sums. This proves surjectivity
and injectivity at every weight, including repeated isomorphic
factors. No averaging over permutations has yet been made.

Choose the same increasing order and ratios throughout.
Use the largest $b_s$ in [the step](step.md) for shared
supports, the actual $t_s,h_s$ on each block. The $x_s$
on finitely many interacting blocks have bounded pairwise
ratios. The changes of cover radii are bounded by a fixed
factor and one can use this common $b_s$ already in each
support estimate. For a slot of color in block $i$ use
its own $h_{s,i}$. Keep the individual coordinate and copy
in every test for a repeated slot.

Here is the linear integration at a root with one insertion.
Take the product of the independent unmarked integrations.
Resolve each regular function of that insertion at the
identity of all its links, keeping its full list of mixed
differentials. At fixed total derivative order there are at
most the number of copies to that power choices of blocks.
Extend each gradient used in [the one-child calculation](columns.md)
in its own block, setting it to zero in the others. Its
infinitesimal terms with a differentiated direction gain
$t_{s+1,i}$. The term with a single degree-zero free color
vanishes in that block. The Taylor remainder in total order
$J_s+1$ incurs a factor $C_j L_{s+1}^{-1}$ per direction.
For the preceding terms spend the farthest moment only once,
on the remainder coordinate or on the total spin differences.
The minimum powers in the table of that calculation are
unchanged. A contraction is internal to a block and gives
both small slot factors from that block. For an uncontracted
list sum the decaying rows with the individual block known
at each end. If colors are summed, increase the slot
reserve by the fixed number of blocks. In particular there
is no constant to the length of the schedule from comparing
the blocks.

For a term with $n_i$ curvature inputs and $k_i$ spin inputs
in copy $i$, at total weight $w$, the leading transfer in
the one-child reading is

$$
 L_{s+1}^{-w}\prod_{\substack{i\\\mathrm{simple\ copies}}}
 (t_{s,i}/t_{s+1,i})^{n_i}(h_{s,i}/h_{s+1,i})^{k_i}.
$$

The preceding estimates give error $C_j L_{s+1}^{-w-1}$
on it and on every lower reading after lower zeros.
They apply also to the number at positive input weight.
For that number the non-error deterministic substitution
has zero argument at the identity and no contraction,
so it is zero. Use the product of clover lifts, then the
integer charge projector on each factor and the common
reflection and component averages on the maps. These give
the prescribed reading, lower zeros and the same error
by the sign expansion at the first nonvanishing order.
For a radial monomial the factor converting it per unit
physical volume at its reference $r$ is

$$
            a_r^{-w}
     \prod_{\substack{i\\\mathrm{simple\ copies}}}
                         t_{r,i}^{n_i}h_{r,i}^{k_i}.
$$

All tensor coefficients are retained. For instance a
simple clover divided by its fixed reference coupling
has in addition $1/g_{*,i}$, with
$g_{*,i}=\sqrt{2l_i/x_{*,i}}$.

## A single insertion and a product of insertions

An insertion involving several copies is a **single**
vertex. Attach all its supports to its original root
before applying the marked integration. The hard degrees
of freedom and assignments of different copies are distinct.
Within each copy the flag identity of [the placement](marks.md)
is used even for a copy that acquires only a support
enlargement. For example a regular product with masks
$\chi_1,\chi_2$ in two copies has the four terms obtained
by multiplying
$\chi_i=\chi_i^++(\chi_i-\chi_i^+)$ for $i=1,2$.
Every nonempty choice of differences requires the assigned
exception in **each** corresponding copy. The union of
the old disjoint packing throughout this operation is
taken copy by copy. If these components are joined through
the insertion, keep the product of their costs. On summing
a second incident anchor there is at most a fixed factor
from the copy choices per incidence. Thus the two tree
majorants in [the connected estimate](collisions.md) apply
with a larger $p_s$. On the cover the same proof holds
by keeping the sheet and using actual deck transitions.
This proof also works if one of the insertions in the
connected term is a pure gauge tensor.

Use these one-child maps in the triangular and diagonal
systems of [the columns](columns.md), with **one profile
position** for a mixed field, and the original separate
positions for different fields. The inverse bound uses
$2^{\sum_{\substack{i\\\mathrm{copies}}}k_i}$ at fixed weight. Hence the pre-ratio bounds are finite.
This gives [the collision recursion](collisions.md)
with exactly its $w_I$, references, column and number
estimates and two starts. For a derivative of a tensor
use the total derivative on the tensor product. The
freeness proof for positive simple weights applies to
this product because it is a direct sum over choices
of nonunit factors, and the product action on a free
factor tensored with the remaining ones is free.
Choose complements respecting the pure summands.
Do not count a formal product of two fields at a
point as two source positions followed by evaluation
of their distribution on a delta function.

For lists in a single copy retain its original lifts,
centers, reference and coefficients. This restriction is
exact. Integrate the unused copies first in the reference,
where their entire output is unmarked. In the logarithm
with the unmarked factors taken out, an input wholly
in one copy thus has no coefficient in the others.
For lists of disjoint copy types and independent positions
the same calculation gives a sum of logarithms. In the
packing representation keep disconnected output products
as products, even if the base projections of their supports
meet. This follows by cancellation of disconnected partitions
in the connected formula, or by forming the products before
regrouping by the base supports. The diagonal inverse
of each pure column stays in that column's own sector by
uniqueness of the triangular solves. No connected lift is
made across independent copies on such lists.
On a permuted cover use the same reference lifts and
the [actual winding differences](sectors.md). At no step
is the expectation in that sector assumed to factor over
the labels on the base.
