# A joint distribution on the physical lists

## The cutoff and the two insertions

Use $D_0=3^i$ with all four antiperiodic spin
returns, periodic gauge links and the common sequence
of [the fit](compatible.md). The following construction
uses $m=0$. A nonzero residual sequence requires its
own comparison. At every cutoff evaluate the full
ordered finite integral with the [original divisor](count.md).
Use a separate square-zero label for each position,
also when the field or profile is repeated. The
domain of physical fields is all invariant
polynomials in the curvature jets and spin jets
with their **ordered** covariant derivatives, their
tensor products across the simple and central
summands at one position and ordinary derivatives
of these fields. Work equivariantly under the
components, with the invariant whole tensor in the
physical law. The unit integrates out its argument.
An open test takes its values in the dual of the
label space. The sources can also be kept with
all their coordinates before taking the invariant
contraction.

Use the [joint field readings](joint_columns.md),
[central legs](mixed_jets.md) and
[scalar and diagonal rule](collisions.md), including
the special pure inputs there. For specificity, the
linear columns needed in *solving for a counterterm*
use the point lifts in those systems even when
the test at a physical singleton has a separate
prescription. A diagonal with its own coefficient
is a term of the starting polynomial, not the
addition of an independently normalized singleton
source. All source products use the exponential,
including the disjoint partitions of counterterms.

At a fixed side and observing level $s$ keep the full
ordered output, the readings of the gauge and instruction
variables, and all spin coordinates. Pair any remaining
central legs as in [the last Gaussian contraction](shells.md),
including a varying test when taking a coefficient.
With profiles supported in a fixed box and of unit
norm through $D+2p+4$ after moving derivatives, the
following bounds hold in the untwisted reference
units of each cover. Write $F_{s,T}$ for the full
coefficient at start $T$ relative to the reference
probabilities on that level. These are bounds for
the smooth covariance calculation. The true lattice
version incurs the vanishing errors below.

$$
 \|F_{s,T}\|_\infty\le C_{s,D_0,I},\qquad
 \|F_{s,t}-F_{s,N}\|_\infty
           \le C_{s,D_0,I} M_{s,t-1}^{-1/40}.                      \tag{1}
$$

For the first inequality there are finitely many
roots and coordinates at $s$. Use the individual
connected estimates at each, the summed scalar
remainders above $s$, the finitely many pending
lower numbers, the full unmarked bound and the
strict vacuum lower bound of [the selected sides](vacuum.md).
At the last central pairing use $K^{[s]}$ at fixed
$s$, bounded with all prescribed derivatives.
Equivalently insert its Wick functional there,
so a final internal contraction within that symbol
is excluded. On a reference the difference estimate
uses the factor $M_{s,t-1}^{-1/20}$ on one sublist
at a time in precisely the same bound. For other
covers apply [the winding proof](sectors.md). At
$s_*=\lceil4\log_3(2+\log H_t)\rceil$ its chart
error is bounded by a constant times
$\exp[-c H_{s_*}^{19/30}]$. This dominates every
power of $H_t^{-1}$, whereas the logarithm of the
loss below $s_*$ is $o(\log H_t)$. Indeed
$\log H_{s_*}\le C(1+\log(2+\log H_t))^2$.
The scalar differences are summed from their
own levels. For central arguments the shell
differences are identical in a chart, and the
smooth re-pairings are identical across surviving
sectors at the given period. A root interaction
with a seam carries the actual frame. For a fixed
list on the torus one can partition position space
into lifted small product boxes. At a collision
choose a common lift for its coincident positions,
and for separate boxes keep separate transition
data. This proves (1) on the full domain.

The error (2) in [the smoothed covariance](shells.md)
after applying (1) on the open central positions
is at most $C_{s,D_0,I} a_N^{1/4}(1+H_t)^{C_I}$.
Its omitted compact and nonsurviving terms are
at most a fixed power of $1/a_N$ times
$C_{s,D_0,I}g_0^{1/3}$. Both vanish at fixed side.
In the second bound $g_0$ denotes the central
coupling. Omit terms on absent blocks. When there
are no simple copies one may use any one of the
same grids with $y=1+\log(1/a_N)$ for the stop.
There is then no simple comparison error. In the
dimension-zero case the [finite gauge count](count.md)
leaves the normalized constant field.

## Auxiliary arguments and elementary measurements

For a fixed positive measured grid and any fixed
finite subdivision of the allowed paths, one may
also keep elementary tests in the same expression.
Use the marked start $t$ when adjoining the
measured elementary family to the higher physical
lists. Its restriction to a list without the measured
labels has the same continuum value as the microscopic
prescription by (1). A list with only the previously
admitted profiles has the bounds and comparisons of
[the full measured family](normalized.md), with its
entire width norms and the actual common noise.
There is no uniform assertion for unlimited degree
in high derivatives.

More explicitly, on the interacting copies apply
[the graph calculation](graph.md) **before** adding
the fixed higher polynomial at $t$. Its uncompensated
cost for the list and every sublist, including the
numbers, is at most $C_{D_0,I}(1+H_t)^{C_I}$
in the physical coefficients by [the filled estimate](tiled_jets.md).
This is absorbed by $e^{C_I V_t}$ in those estimates.
The variation bound of the resulting elementary
factor on $b$ specified unit elementary tests and
$g$ unit integrated gauge observations costs at most

$$
             b!(1+C_B)^g(1+C'_B)^b A_1 ,                           \tag{2}
$$

with $A_1$ the absolutely convergent orbit sum of
[the normalized bound](normalized.md). Indeed on
the tree block of $k$ labels use the integrated
root estimate and $k! A_1$, and on the numerical
blocks count at most $(b-k)!$ pairings, each bounded
by the fixed support and stencil constants. Sum
the choices with the binomial coefficient. This
factor is even. Multiply by the measured law on
the fixed graph and the auxiliary measure with
the marked polynomial, with the sign for bringing
the measured slots first. In the latter factor
use (1) **after** the elementary comparison. Thus
the error $M_{s,t-1}^{-1/40}$ is multiplied by
(2), never by an uncompensated power of $H_t$.
All preceding graph errors with a power saving
in $y$ still vanish since $H_t\le(\log y)^{1/100}$.

The central measurements retain the actual
parallel frame, flat kernel, smoothing errors
and ordered pairings. On the smooth physical
test domain use the central elementary rows
as additional ends, with the full equation,
noise and mixed terms of [the free list](free.md).
After eliminating an equation the incident contact
is a shift of the corresponding open field, paired
with its smooth row by $C^{-1}$ in the original
units. This follows by integrating a field-order
linear factor first, also if that factor belongs
to a Wick polynomial. The remaining ordinary
contraction uses the free spin kernel. The same
polynomial argument leaves the self-subtraction
outside these shifts. Smooth shifts are controlled
in [the last part of the mixed bound](mixed_jets.md).
If $m_W$ physical bond coordinates are observed,
a smoothed central curvature in a fixed derivative
has conditional mean of variance at most
$C_{D_0,j}(1+H_t)^{C_j}a_N^2 m_W$ by
[the conditional estimate (1)](free_measure.md),
since its counting test is bounded by
$C_j a_N^2 a_t^{-4-j}$. Its covariance change
has the same bound by Schwarz. Integration of
the absolute moments of these mean terms costs
at most a fixed Gaussian moment per occurrence.
One may first expand the starting polynomial
at $t$ and its numerical coefficients at fixed
degree, at cost polynomial in $H_t$. This
leaves a vanishing error also for the sampled
stencils with $m_W\le C_{D_0}a_N^{-1}(1+\log n)^{C}$.
The estimate is in variation on the observed
coordinates. The final convergence of unscaled
central link products has the topology of
[the central graph](central_graph.md), including
its obstruction for discontinuous tests.
At fixed levels keep arbitrary bounded Borel
arguments on the retained simple histories.

The physical distributions above act on joint
smooth tests. For a discontinuous elementary
profile the stronger two-norm extension on the
previous path and cycle domain is unchanged.
On a separated region the smooth kernels from an
external linear end with support there extend to
the incident interior with the required derivatives
by the positive distance. Arbitrary differentiated
delta contacts are applied to smooth tests. No
claim that they are continuous in the two-norm of
a discontinuous endpoint is needed or made.

## Successive selection and distribution estimates

Take the last transfer from $s+1$ to $s$ in (1).
It has a bounded matrix kernel on the two fixed
probability spaces, converging in square integral
on a subsequence on which the finite parameters
converge. This is the [compact last transfer](resolution.md)
on the **same** exterior bases. It uses no projections
depending on a moving stationary history. Include all
central contractions and numerical scalars before
applying it. Approximation of its entries by finite
linear combinations of rectangles gives strong
precompactness of the output in the two-norm and
hence in variation. Take simultaneous subsequences
at the selected periods over levels, frame and
correction data, directions, basis labels, degrees,
rational support boxes and a countable dense set
of smooth tests in each of the indicated derivative
norms. Include the earlier measured subsequences
and fitted parameters at every fixed level.
Telescoping and (1) extend convergence to all fixed
tests. Attach the remaining history by its actual
conditional kernel with common draws on overlaps.
Its dependence on the fitted numbers passes by
domination at fixed period.

For the next limit use [the tile estimate (3)](tiled_jets.md),
including its last section, in place of (1).
For auxiliary observations one also has the bound
with the integral norm of the multiplier on a fixed
compact set of link and instruction arguments.
To see this, first test one tile, and keep its
multiplier and its reflected images throughout the
cut. On a full repeated assignment in the absolute
bound the remaining density has the same supremum
bound **without** the multipliers. Integrate the
product of their moduli against the reference
probabilities. The Haar coordinates are disjoint.
The restricted instruction sets are independent
of the union of the others by the two margins
in [the auxiliary law](halves.md). Thus the cost
is the integral norm to the power $M$ when all
copies are of a single type. Reflected copies
have the same norm by equivariance. Divide the
original multiplier by this norm before applying
the log argument, with a null multiplier treated
by the density bound. Take the cutoff limit for
each bounded multiplier first. The comparison
error for this argument can depend on its
supremum norm. Extend afterwards to the integral
norm by density. For a finite number of lower
levels transfer the observation to its finest
level first. Only a fixed enlarged set of inputs
is needed. The conditional output likelihood is
bounded there, the spin substitution is bounded,
and unused draws integrate to one. One can thus
use integral norm approximation on that common
set, with converging parameters by domination.
The reference on such a set agrees for all
sufficiently large periods by the local instruction
law. Its integral-norm space is separable.

Select again over countably dense data, with
the same sector and period choices, and extend
by the stated bounds. The measured factor of
(2) converges on each fixed localized graph by
[the incident table](resolution.md) and the
corresponding central comparison. Products with
a bounded joint argument follow by variation for
the simple measured law, the integral-norm extension
for the auxiliary argument at every measured value,
and dominated convergence. Use continuous tests
on concentrating central group variables, or
keep the common probability coordinates of their
conditional law. In particular no selection is
made separately for each Borel multiplier.

For explicit seminorms at $p$ physical positions
of dimensions at most $\Delta$, take

$$
 m=D+2p+12+\lceil\Delta\rceil,\qquad r=(m+4)p+2.
$$

The extra orders allow descendant derivatives,
folding of smooth elementary shifts and the
single-leg Fourier bound. A shift tested in $k$
derivatives uses at most $k+7$ derivatives of
the endpoint. Use $p$ including all continuous
positions under consideration. On an enlarged
product box insert smooth cutoffs in each
position, then expand the joint test in Fourier
modes. The growth is at most $C(1+|n|)^{mp}$.
Integrations by parts on a largest component
leave $(1+|n|)^{-4p-2}$ times $C\|\Phi\|_{C^r}$,
summable on $\mathbb Z^{4p}$. This is uniform
also with bounded coefficients by taking the
supremum in the other arguments. Use partitions
subordinate to any required open halves and
separated supports. Thus all contact terms pass
to joint tests in the same topology.

For pure physical labels use the arbitrary
translates in [the tile argument](tiled_jets.md)
and a partition into integer translates of
a fixed smooth cutoff. Since the sum of the
reciprocal weights over the integer box centers
converges, the four-space estimate is a constant
times

$$
 \max_{|\alpha|\le r}\sup_{x\in\mathbb R^{4p}}
          (1+|x|)^{4p+2}|\partial^\alpha\Phi(x)|.
$$

The coefficient estimate used here is for the
cutoff limits. It never moves the volume limit
past the cutoff limit. The case of no positions
is the original normalized empty coefficient.
