# Two exact integrations without a second smallness assumption

## The admissible presentation

Use the [original law](finite.md), [full tree](exterior.md),
[subset center](reserve.md) and [compact estimates](compact.md)
at both $b=3,9$, with their common constants and even output
extents. In particular the defining $SU(3)$ radius is $1/240$.
In this version the disintegration and signed source identities of
[two steps](two_steps.md) are unchanged. Replace the hypotheses
on the smaller stationary chart and the **uncompensated** second
lift by the following conditions.

1. An input to the second map is a measure on current links,
   current fermions, and tags with an exact representation by
   the first conditional integral. Retain the original measures,
   current values, orbit frames, prescribed path products,
   all conditional coefficients and every intermediate contact. A gauge
   factor on the current coordinates is pulled back by the actual
   product map. The conditional integral must push forward to
   the given measure, including singular fibers.
2. The representing law obeys the two finite chart and
   compensation tests in exterior, the primitive estimates
   of compact on both coordinate systems, and the same
   physical row and parameter budgets. Optional inserted
   activities require the projected $P^{-11}$ price in
   both systems. In particular the bare input has no such
   additional activities. The active subset is determined
   separately by the output of each integral.
3. The evaluated first output has the representation by
   disjoint components with the full scalar reference of
   compact, and rooted sum at $s+u_*$ at most $u_*/4$.
   On the good domain its logarithmic correction has norm
   at most $u_*$. Use the same bounds on the second output.
   The extraction costs at either level are the displayed
   $B_{\rm read}$ and $E+N_*D_*B_{\rm read}$ of
   [extraction](extraction.md), with $E$ computed in compact.
   The degree tail above $j-1$, $j\ge3$, at field radius
   $h\le2$ costs $(h/2)^j E$. At rough output retain every
   deletion and the unsplit reference. Do not attempt to
   take its logarithm. The entire extracted and remaining
   terms are recombined on passage to the next operation.

The presentation is generally redundant. The hypotheses do not
ask that an unrelated list of small interactions have a physical
preimage. They are sufficient tests on the output that will
actually be used.

## Verification on the whole first output

The incoming compact law satisfies item 2 by the chart bounds
on both widths. The first actual integration satisfies items
1 and 3 by construction and the two tree sums. For the second
integration the current input may first be reassembled in
the conditional representation by equality of coefficients
on every finite box. Absolute convergence of the disjoint
sum and the full reference bound permit this operation prior
to integrating the remaining compact variables. The exact
change from the $81\cdot320+320$ Haar variables to
$4(9^4-1)$ free links is given in
[disintegration and the second square](two_steps.md).
The prior tree frames are undone. The actual intermediate
matrix inverse for the noise alone is
$(1-Q'^T Q'/4)/3$. Consequently integration with every
intermediate tag gives $c_9=4/9$ and the stated intermediate
conditional mean and covariance. No inversion of a
coarse physical coefficient is involved. Insert the
width-nine compensated lift only at this point.

Now item 2 at width nine is exactly the proved bare
chart, gap, and superposition of the two means on the
same paths. It gives the full numerical conclusion of
item 3 at that width with no factor for the first
extraction, since its representatives and remainder
sum to the original output. This argument integrates
the first interaction of every degree. It would not
hold if the second step replaced any part by a
conditional mean. The fixed rank and frame constants
are uniform in the step **label**. The conclusion
gives one next-input verification, not a third
application of the specified finite chart. The
arbitrary-depth calculation needs its own estimates
on the same underlying law.

For a single simple group the scalar, six zero-momentum
spin entries, forty one-derivative entries and twenty-one
curvature pairings total $1+6+40+21=68$. With $SU(3)$
the representation dimension in $B_{\rm read}$ is 3
and $d=8$, hence the last coefficient is $9216$ and
the second-order coefficient is 16. The two commuting
diagonal rotations $i\operatorname{diag}(1,-1,0)/2$
and $i\operatorname{diag}(1,1,-2)/(2\sqrt3)$ are both
unit in the kinetic metric. For either, projection of
the cube onto the traceless skew space gives $-1/4$
times that direction. Indeed $\operatorname{tr}X^2=-1/2$
and Cayley–Hamilton gives
$X^3-\operatorname{tr}(X^2)X/2-\operatorname{tr}(X^3)1/3=0$.
Thus a disjoint plane probe on a repeated unit direction
is nonzero in both Cartan directions. A symmetric cubic
multiplying a separate connection fails the inhomogeneous
gauge variation test in extraction. It cannot be removed
from the higher tagged remainder by that argument.

## Complete source bound at zero mass

At fixed links apply the lifted square of exterior
with the compensator still present. One may take the
block inverse bound
$U=320000[(1+e^{-10^{-9}})/(1-e^{-10^{-9}})]^4$
in row and column sums. Indeed the diagonal commutes
with every site weight, and the change of the lifted
matrix under that conjugation is bounded by
$840\alpha/(1-\alpha)+64\alpha/(1-64\alpha)$ at
$\alpha=10^{-9}$, less than $1/320000$.
Thus for **all** coordinate tags including tags for
original slots of the compensator take the quadratic
bound $B_0=(1+4d)10^6(1+81)^{12}(1+U)$ of
[two steps](two_steps.md) with the indicated new $U$.
For a compensator supported on $n_H$ fine sites, let
$w$ now be the vector of nonnegative radii on all other
coordinates. A bound on the complete variation in units
of the modified lifted body is

$$
       \exp\left(B_0\|w\|^2/2+
                  (2d B_0+2d)n_H\right).
$$

To see this, give all $4d n_H$ possible original legs
independent tags of unit radius. The square-sum estimate
before extracting their coefficients gives the first two
terms in the exponent. Contract with the coefficient
list of the negative compensator, of absolute sum at
most $e^{2dn_H}$ by its $2d$ pairs per site and $0\le H\le1$.
This estimate is in lifted units only. For the local
bound one can either increase $P$ in compact to dominate
the fixed $2d(B_0+1)$ and the finite window count, or
use the original Wick proof there. The event cost is
paid on all nonzero instances of $H$, never on the
basis of a scalar physical mean. The ordinary and
equation substitutions of two steps can be used with
$B_0$ so enlarged, and with the additional displayed
event cost. Make the equation translation **before**
introducing the compensator. Equivalently translate
both its signs on the same original slots.

The final Berezin integral cancels the two artificial
quadratics exactly and restores the physical $Z_m$.
Balanced linear lists of radius budget $R_0$ of
two steps still cost at most $e^{3R_0^2}$ in physical
units. Surplus terms at zero mass are the ordered
saturated minors, and the bound of [regulator](regulator.md)
uses the full $Z_0/Z_1$ before a temporary mass is chosen.
Every source variation and the negative terminal left
divergence follow by differentiation on the finite box.
Both signs of the compensator are varied, including
every occurrence of $H$. Component covariance follows
because the extra multiplier is a scalar test of the
adjoint chord and the paths transform at their two
ends. Thus neither the axial change nor the physical
current insertion has acquired an additional term.
