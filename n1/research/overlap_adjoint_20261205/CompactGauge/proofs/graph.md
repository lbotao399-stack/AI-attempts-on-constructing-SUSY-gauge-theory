# Joint variation on a measured graph and a fixed auxiliary level

## Variable gauge widths

Keep $D_0=3^i$ fixed, $y=x_N$, $a=a_N$, and the
[stop $t$](variation.md). Write $h$ for the least
ternary width in sites with $ah\ge y^{-4}$. Use
$h_*=\lceil y(\log y)^{3/2}\rceil$ as in
[the long-product estimate](smoothing.md).
A gauge tag with width $u=3^l\le n/32$ is

$$
 Y_j=(au)^4\sum_{\substack{o\\\mathrm{width}\ u\ \mathrm{roots}}}
               f_j(ao)H_{j,o}(U^{(l)}).
$$

Here $H$ is a singlet stencil of fixed radius on that
measured grid, bounded by one. Use compact supported
data $|f_j|\le1$ of absolute weighted sum at most $C_B$
on a fixed box $B$. Use commuting square-zero labels
with total radius at most $R_g$. Their exponential
costs at most $e^{C_B R_g}$. Each occurrence can have
its own width and the same tag can recur. Use local
frames with the corresponding corrections on each
prescribed lift. For the moment treat the interacting
sheets together. For $u<h_*$ replace the tag by its
reference mean on those sheets. By [the two-label
variance](moments.md) this costs at most $C_B a^{5/4}$
in two-norm on $|\rho_t|$.

For $h_*\le u<h$ replace it by the mean on independent
Haar links of the measured grid in their prescribed
cosets. Expand the position sums of $Y_j$, its conjugate
and their product. The first and second moments use
a bounded number of distinct straight products of
length $u$. Identify repeated edges first. Apply
the long-product estimate with error $C K'_t y^{-30}$
and the complete-line test, absorbing its norm in
$K'_t$. Keep the original mass in front of the Haar
moments. On the independent grid disjoint stencils
have zero covariance. For intersecting stencils the
sum of the absolute weight products is at most
$C_B(au)^4$ by bounded incidence per root. Thus the
integrated absolute error is bounded by

$$
 C_B K'_t((au)^2+y^{-15})\le C'_B K'_t y^{-8}.
$$

For an untwisted normalized reference one can also
use its actual vacuum mean by applying the same
estimate to the empty output. Integrate the derivative
of the gauge exponential between original and replaced
values. These errors are invariant under all connected
rotations, so the [orbit norm](births.md) pays for
the full descending path series in their presence.
The fixed other blocks in [the replacement](connectors.md)
cost $e^{C_B R^2}$. Including any fixed $e^{C A_t}$,
the price for all gauge replacements is at most
$C_{B,R,R_g}(a+y^{-7})$ after delay. Write $\bar E$
for the resulting factor at $u<h$ and $E$ for the
unaltered gauge exponential on widths at least $h$.

## Measured and auxiliary observations

Let $W$ consist of the full physical grid at width $h$
and a fixed finite family of polygonal products on the
common lift. Use the [subdivision rule](paths.md)
with spacing $1/\lceil a^{-1/4}\rceil$ on the affine
line, ordered axial steps and the endpoint connectors.
Subdivide shared collinear intervals before rounding,
identifying reversals. Axial products use the exact
lattice straight lines. A fixed positive grid refines
to the width-$h$ grid eventually. In particular $E$
is a function of $W$. Let $A$ be the auxiliary history
from **fixed** $s$ through zero including those draws
and fields, with the output open at $s$. For large
$N$, $s<t-1$ and $h\mid M_{t,N}$ since
$ah<3y^{-4}<a_t$. Thus every retained $t$ site is
a grid corner.

Take [the elementary lists](births.md) with total
radii $R$ per kind and [the profile list](profiles.md)
at its physical radii, inserted at $t$ with its own
readings and all counterterms on that start. Use
either centered or restored incident contacts. Order
equation, ordinary, profile and remaining output
sources in this order. Moving $p$ odd inserted letters
past $q$ open slots uses $(-1)^{pq}$ including two
singletons. Denote the measure on $(W,A)$ by $\nu$
in reference units. Put $\nu_{s,T}$ for its auxiliary
part with only the profile marks at start $T=t,N$.
Let $\gamma_t$ be the positive probability of
[the network calculation](network.md), conditional
on the fixed global data. Then in coefficient variation,
using Hilbert norm on each open output,

$$
 \|\nu-\bar E\,W_*(\widehat Z E\,d\gamma_t)
                          \otimes\nu_{s,N}\|
      \le C\big(y^{-1/100}+M_{s,t-1}^{-1/40}\big).
$$

For centered grid families without local and ray tags
the bound is
$C(a^\epsilon+y^{-6}+M_{s,t-1}^{-1/40})$.
A real spatial growth bound with no volume factor is
a separate assertion. We prove these comparisons
at each fixed period. Unlike a direct descent there
is no presumption that the small connector law is that
of independent microscopic links.

Apply the [mixed comparison](connectors.md) and the
gauge replacements before inserting the profiles at
$t$. Their uncompensated norm costs at most $e^{C V_t}$
by [the two-start proof](profiles.md), paid in the
outside exponential. The remaining kernels are
probabilities and exterior contractions by
[the vacuum calculation](vacuum.md). It remains to
compare the fine factors $\widehat Z E$ in the joint
vector measure $\rho_t$ with their values on an
independent draw of $\gamma_t$. Retain the full
$t$ arguments and output on the auxiliary side
throughout this comparison. Coincident observations
at retained vertices use the same frame coordinates.
In particular this comparison also bounds tests of
$W$ with values in the dual of the open coefficient
space. All variation bounds below are for such tests.

## Truncation and the number of roots

Put $k_0=\lfloor(\log y)^{1/6}\rfloor$. In the
descending part of $\widehat Z$ with births keep only
terms of degree $k\le k_0$ in elementary slots.
In either measure the integrated tail after the
remaining operations costs at most

$$
 e^{C A_t}\sum_{\substack{k>k_0\\\mathrm{degrees}}}
   (2R)^k[C\sqrt{1+k}]^k/k!
 \le e^{-c k_0\log k_0}\le M_{s,t-1}^{-1/20}
$$

eventually. Indeed $A_t\le C(1+\log\log y)^2(\log y)^{1/25}$
and $H_t\le(\log y)^{1/100}$. This is a bound on
the whole orbit before testing by any external
multiplier. The remaining fixed blocks are bounded
functions of $W$ or numerical, with absolute series
at most $e^{C_B R^2}$. In particular the fixed direct
digit connectors are aligned products on $W$.

For a fixed paired term at degree $k$, expand its
widths and roots. Common suffix cancellation leaves
one connector between the two roots per pairing.
The numerical price for a pair of widths $u\le v$
on intersecting cells, before the root weights, is
at most $(u/v)^2$ by the intersection volume, times
at most $1+D_0$ for the common birth multiplier.
No site count remains. At a singleton root outside
the observed endpoints and retained sites its
independent rotation kills the term in either
measure. The number of unrestricted roots is at
most $C_B(1+y^{17})$, since $(D_0/(ah))^4\le y^{17}$
eventually. At such roots use Schwarz to sum each
weight at price $C_B(1+y^{17})^{1/2}$. At all other
roots partition by equality, with block size at least
two and cost one for the product of weights by
Hölder. This argument counts **occurrences**, so
a connector starting and ending at the same site
uses two weights. The width count is at most
$C(1+y)$ per label. Partitions, possible pairings,
color indices at the ends and summing source radii
therefore cost in all at most $y^{C_1(1+k)}$.
No expansion in matrix entries along a macroscopic
chain has been made.

## Long intervals in a single term

For each positive nonaxial polygon interval choose
an interior subinterval avoiding all other noncollinear
segments and endpoints with positive clearance. There
are at least $c\lceil a^{-1/4}\rceil$ runs of length
at least $\eta/(2a)-2$ on a largest-slope direction
there, where $\eta=1/\lceil a^{-1/4}\rceil$. One
transverse coordinate of nonzero slope has distinct
rounded values on those steps. Exclude values on
the $h$ grid and on the at most $C(1+k)(1+\log n)$
axial runs of the extra connectors. The grid excludes
at most $C(1+D_0/(ah))$ such values. A surviving run
is private. Replace the **whole** interval by one
fundamental Haar draw using this run. Endpoint
multipliers may depend arbitrarily on the unselected
products. For the remaining axial observations and
connectors split each line at all collinear endpoints.
No splitting at transverse crossings is necessary,
since they use different bonds. Replace every
distinct interval of length at least $h_*$ by Haar,
using one draw also on every repeated appearance.

The number of distinct products is at most
$C_B(1+y^{17}+(1+k)(1+\log n))$ after subdivision.
Use $b'=\lceil32(C_1+100)(1+k)\rceil$ segments per
comparison, allowed by [the length bound](smoothing.md).
Apply this first to $\rho_t$ and separately to
$m_t\gamma_t$ via the test $\Xi$, where $m_t$ is
the mass of $|\rho_t|$. The latter probability in
the desired product is multiplied by a marginal
of norm at most $m_t$. Thus the error after division
is bounded by the **same** error including the
test norm. If $m_t=0$ there is no term to compare.
Including the counting losses the total cost is
at most $C y^{-30}$ after delay. This estimate was
made before any polynomial expansion of short factors.

## Short pieces with a bounded observation still present

Let $q_*$ be the least ternary power at least $h_*$.
The long replacements just made are independent
fundamental variables, with the original transitions.
The remaining distinct short pieces have the following
description.

1. All digit runs of place at least $q_*$, as well
   as grid runs, have endpoints on the $q_*$ grid.
   Their cuts by one another create no short pieces.
   For one connector all later places together have
   total length at most $4q_*$ and at most
   $C(1+\log y)$ runs, entirely inside one aligned
   $q_*$ cell. This uses the geometric sum of at most
   eight times the place. In particular the path stays
   strictly below the upper faces. Only the four
   positive $q_*$ edges from that cell corner can be
   subdivided on a collinear overlap there. Include
   these four edges as possible reads.
2. A fixed rounded polygon endpoint can add at most
   a fixed number of cuts on the lines through it.
   On a $q_*$ line include the adjacent $q_*$ edge
   containing such a cut. Other axial lines can have
   short pieces only next to a short suffix, since
   the uncut fixed positive intervals have lengths
   bounded below in physical units. Add stubs of
   length at most $h_*$ beyond the first and last
   suffix cut on such a line **within its cell**.
   The total of the latter stubs per suffix is
   bounded as follows. A run strictly inside a cell
   creates new short pieces outside itself only if
   it overlaps another suffix or a fixed axial polygon
   interval on the same line. For the latter there
   are boundedly many lines. For the former assign
   the union of covered pieces to the runs covering
   them. Gaps off those runs are unobserved unless
   a grid line or polygon covers them, already included
   above. Thus there is no cost per unobserved gap.
3. Subdividing an axial line into distinct pieces
   costs at most twice the count of original endpoints
   there. In the indicated cells the high-place
   endpoints are $q_*$ corners. Consequently there
   are at most $C(1+k)(1+\log y)$ distinct short
   pieces. Assign each once to the covering runs,
   edges and stubs, with total distinct length at
   most $C(1+k)h_*$. One may partition the reads on
   each assigned walk into groups of $C(1+\log y)$
   pieces, using the intervening parts of the walk
   as dummy connections. There are at most $C(1+k)$
   groups, each with total length and diameter
   $C h_*$. These are precisely the geometric bounds
   of [the short network](network.md).

We must still allow **Borel** tests of $W$. Regard
the measured grid and the remaining collinear polygons
as a graph subdivided at their own common endpoints
but before the extra digit cuts. Its distinct axial
intervals have disjoint bonds. In an interval containing
at least one replaced long piece use the independent
Haar of that piece as the integration variable for
the **whole observed product**. Conditional on the
other pieces this is a Haar change by translations
or inversion. Thus the Borel argument here is now a
free Haar variable, and the solved long piece inside
any connector is a product of that variable and the
other factors with prescribed inverses.

Any remaining observed interval has length at most
$C(1+k)h_*$ by the short count in length. A grid
edge has length $h$ far greater than twice that bound.
Distinct rounded polygon vertices have fixed positive
separation on the lift. So each such interval joins
a grid corner to an off-corner polygon endpoint in
the interior of one grid line. An off-corner point
can be interior to only one grid line. There is
at most one such short interval at that point.
All off-grid axial polygon intervals not collinear
with grid lines have fixed positive original length.
Thus each short observed interval has a private
off-corner endpoint among the remaining Borel
arguments, even if many connectors use that endpoint.

At each such endpoint average its site rotation
and transform the auxiliary independent long pieces
by their endpoint actions. The observation has no
retained site there. Haar at the endpoint can be
changed to the **observed short product** by a
translation or inversion. In the connector entries
retain the resulting rotation on every occurrence
incident there. Equivalently transform the remaining
short variables by the vertex rotations with the
long observed variables held in the new coordinates.
This does not remove their appearances in connector
products. To check the formula, for a short product
$Q$ ending at a rotated vertex write $Q'=Q g^{-1}$.
Set $g=(Q')^{-1}Q$, which is Haar conditional on $Q$.
Every other incident edge receives this same $g$ or
its inverse. A neighboring solved long product uses
its independently integrated whole value. These changes
are identical on both sides of the comparison.
The two measures are invariant at the chosen vertices.
No endpoint gauge action on a retained ket is used.

## Polynomial comparison on the short pieces

With the new independent variables held fixed the
Borel test now depends only on them and on the retained
data. The scalar connector multiplier depends on the
remaining short pieces by a polynomial of modulus at
most one in their adjoint entries, of degree at most
$(1+y)^C$ in each variable. Indeed each original word
has at most $C(1+\log n)$ runs, each run is split at
at most $C(1+y)^{18}$ endpoints, and the two changes
of variables above replace any occurrence by at most
a polynomial number of pieces. Fixed signs, diagrams
and endpoint matrices are unitary. A repeated zero
digit can revisit a short piece on many scales.
Counting one independent matrix sum per visit would
not give the required estimate.

For one short argument the polynomials through degree
$D=(1+y)^C$ on the connected group have dimension
at most $\binom{D+d^2}{d^2}$. This span is generated
by matrix coefficients of tensor powers through $D$.
Decompose their unitary representations orthogonally
by removing invariant subspaces and taking orthogonal
complements. An irreducible summand of dimension $b$
contributes its $b^2$ matrix entries multiplied by
$\sqrt b$ to an orthonormal basis. Indeed averaging
a matrix between two summands gives an intertwiner,
zero for inequivalent summands and trace divided by
$b$ times identity on equal ones. Keep equivalent
summands only once. This proves the claimed basis
and bounds $b$ by a polynomial. The same argument
works on a coset after its fixed translation. On all
short pieces use the product basis. The coefficient
two-norm is at most one by the modulus bound, evaluated
on arbitrary independent short variables. Consequently
the sum of absolute coefficients in **unit** matrix
entries is bounded by

$$
                    \exp[C(1+k)(1+\log y)^2].
$$

One may first take each component of a tensor product
with fixed exterior indices. Integrating the new Haar
variables against a bounded vector test leaves the
same bound in the dual norm. This finite polynomial
identity is used on the original correlated short
variables.

Average each basis product over all site rotations
off the $t$ sites. This is legitimate after the above
changes because no Borel argument depending on the
remaining short variables has been left behind. Apply
[the network comparison](network.md) with tensor
powers through $D$. Replacing by its mean in the
**same** $\gamma_t$ costs at most $C a^{1/4}$ on the
full vector. Including the basis bound, initial
counting, $e^{C A_t}$ and the sum over $k\le k_0$
costs at most $C a^{1/5}$ after delay. Reverse the
long-interval replacements on the positive side as
already estimated. Integrating the retained insertions
and projecting now gives the asserted product with
$\nu_{s,t}$.

The leading factor has absolute coefficient variation
at most $A_R e^{C_B(R_g+R^2)}$ by [the orbit bound](births.md)
on the positive invariant law, independently of the
sector mass. Finally change the start to $N$ in the
auxiliary marginal. At fixed $s$ the
[two-start estimate](profiles.md) gives
$C_{B,s,D_0}M_{s,t-1}^{-1/20}$ before winding errors.
For the [winding comparison](sectors.md) choose
$s_*=\lceil 4\log_3(2+\log H_t)\rceil$ instead.
It is below $t-1$ eventually since $\log H_t\le C(1+t)^2$.
Then $\log H_{s_*}\le C(1+\log(2+\log H_t))^2$
and all lower propagation losses have logarithm
$o(\log H_t)$. The winding exponent at and above
$s_*$ dominates $(\log H_t)^2$. This absorbs those
losses while retaining $M_{s,t-1}^{-1/40}$. This
proves both comparisons.

At a **fixed** finite positive grid with finitely
many fixed positive digit widths only, all its digit
connectors are finite words on that grid after a fixed
refinement. To identify their limit, apply the original
long-product estimate directly to the open vector on
those finitely many intervals. Axial collinear products
are first subdivided at their endpoints. At fixed grid
an endpoint exactly on a grid vertex is the same
rounded vertex, and a distinct coordinate along the
line has fixed positive separation. Nonaxial intervals
have the private runs proved above. The limit in this
comparison is independent fundamental Haar on every
distinct interval, including occurrences shared with
the tested graph. This last step needs no lower bound
on $m_t$ and does not identify the law of elementary
paths shrinking in physical units with Haar.
