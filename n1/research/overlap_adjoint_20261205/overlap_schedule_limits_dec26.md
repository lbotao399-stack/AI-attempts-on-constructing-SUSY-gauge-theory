# One hierarchy of all local singlets in finite volume and on four-space

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§7.1, 16.1, 48, 118–120, 123, 125–127
under the hypotheses of the indicated estimates.
All field labels, even those of different weights,
use one schedule.

* [Common schedule §§1–4](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Integration §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns §§1–4](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products §§1–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivatives §§1–4](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Reflection §§1–5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Fixed limits §§2–4](overlap_order_limits_dec26.md)
  **3d5c89f9b1486d69f80da15a82b4fbf4979b3406**.
* [Fixed vacuum §§1 and 3](overlap_order_vacuum_dec26.md)
  **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
* [Fixed marks §§2, 3 and 6](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Density §§1–3](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Volume §§1–4](overlap_antiperiodic_volume_dec25.md)
  **d0b834d5678f515f8feec873a7cf4d8c76e14f85**.
* [Connected §§1–3](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Hierarchy §4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Signed instructions §§1–2](overlap_spin_repair_dec25.md)
  **6bf8084a4db06129c35acf754e2be2dc60282466**.
* [Repair §1](overlap_occupied_repair_dec24.md)
  **675aca93ccc4f06c717cfcd21657901feff34368**.
* [Plane (3)](overlap_gram_plane_dec25.md)
  **c278ff8605df25b6f17d1f8dacf7f1de356e0ef6**.
* [Buffer §§1–3](overlap_gram_buffer_dec25.md)
  **14c4ebce9b5a33ac1f97f09c6948b71512718cbf**.
* [Original trajectory §§1 and 4](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Original Ward reading (10)](overlap_antiperiodic_ward_dec25.md)
  **6ef50c5fd45efc5c925354a156d48a4df93dede7**.

## 1. Statement and order of limits

Fix the original renormalization scale,
$x_*$ and the full-measure choice of
Original trajectory §1, including the
local condition of Original Ward reading
(10). Use its one massless adjoint
Majorana field with the literal overlap,
the smooth collar, periodic links and
antiperiodic spin in all four directions.
The center background is trivial. The
mass is zero at each depth and there is
no separate mass limit. Use the whole
undivided polynomial, with its physical
vacuum once, including all index sectors
and their saturated coefficients. A
sector-by-sector division is never used.

**Theorem.** With the hypotheses of the
cited proofs there is one subsequence
of the original microscopic depths and
then one subsequence of the selected
periods such that the following hold.

* At every retained period all products
  of the gauge-invariant local polynomial
  fields of Columns §1, with the physical
  readings and coincidences of Products
  and the derivative prescription of
  Derivatives (8), have joint limits.
  One can include fixed-level centered
  auxiliary observations as in §2.
  At each physical period the limiting
  reflected matrices on the strict halves
  of Reflection §1 are positive semidefinite.
* The cutoff limits have a volume bound
  on each fixed box, independent of the
  selected period once the box fits with
  the indicated margins. Every finite
  word on the resulting list has a
  four-space limit on the same period
  subsequence. The bound in §4 applies
  to product tests. For $p\ge1$ physical
  labels of dimension at most $\Delta$
  put
  $$
     D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil),\qquad
     r=(D+5+\lceil\Delta\rceil)p+2 .
  $$
  The maximum of the suprema of the
  absolute values of the joint partial
  derivatives through total order $r$
  is a sufficient seminorm on any such
  compact box. Constants can depend on
  that box, $p,\Delta$ and the auxiliary
  resolution. This is a statement for
  every fixed list, without an analytic
  radius uniform in degree.
* The normalization, grading, sublist
  rules, total derivatives, contacts and
  agreement with the product of single
  fields on pairwise disjoint supports
  are those of Products and Derivatives.
  No choices for a lower field depend
  on the order of another field. The
  limiting functional has the adjoint
  identity and half-space positivity
  at the coordinate grid planes of §4.

The single schedule and exact equality
of bare spacings and couplings use
Common schedule (1)–(2). Its $a_0$ in
the new integration equals a fixed
$a^1_{s_1}$ in the original hierarchy.
The physical scales of Products (1)–(3)
are fixed multiples of this one
length in the original units. Neither
a new bare coupling nor a new list of
gauge draws is chosen for a higher
degree. The original measurements and
the bare Ward condition still hold on
this subsequence. This fact alone
would not identify normalized composites
from different integrations. The theorem
uses just the common field prescription
in the specified integration.

## 2. Simultaneous fixed-period compactness

First use the representative labels of
Derivatives §3. Write $s$ for a fixed
level and $d$ for the physical period.
Every prescribed finite word can be put
in one group, with its own finite $p$
and $\Delta$. One may also use several
groups, with all products of distinct
groups at positive distance. At sufficiently
large depths Products §§4–5 gives exactly
the same result on these profiles in
either calculation. The use of groups
in §3 will give a bound independent of
how many such groups occur.

Use the full exterior coefficient density
$\mathcal H_{s,N}$ of Reflection (12),
including the scalar terms still pending
below $s$ and division by $\mathcal Z$.
For profiles supported in the indicated
box and bounded by one in $C^{D+1}$,
and bounded vectors in their finite
weight spaces, one has
$$
       \|\mathcal H_{s,N}\|_\infty\le C_{s,d},\qquad
       \|\mathcal H_{s,t}-\mathcal H_{s,N}\|_\infty
                \le C_{s,d}M_{s,t-1}^{-1/20}\quad(s<t<N).          \tag{1}
$$
The second estimate is needed only for
$t$ above the references of the word.
For the first use Products (6) at $s$,
its summable scalar remainders in §4,
and the finitely many pending local
terms at levels below $s$. A fixed
coefficient is a finite sum on partitions,
each part giving at most the corresponding
per-root estimate times the number of
sites. The unmarked exponent and packing
have the absolute bounds in Reflection
§4, with the integrated lower bound
there. The estimates precede pairing
with a bra and hold also for odd
coefficients. The difference is exactly
that of Reflection (12). Restore the
product of the profile norms by
multilinearity.

At each fixed $s,d$ the conditional
integral from $s+1$ to $s$ is a compact
operator on square-integrable ket densities
in the fixed site coordinates, after
taking limits of its two fitted numbers
$\beta_{s+1},z_s$. Here is the precise
convergence. The actual conditional rules
at this pair of levels depend on the
fixed choices at those levels. The
auxiliary projections and stationary
rows used in estimates do not enter
the unexpanded substitution on the
entire ket. By Fixed vacuum §3 and
Reflection §5 the finite lists of
choices are independent of $N$ and
the real bond likelihood of Density
(3) is bounded by
$\exp(8\kappa\beta_{s+1} V_s)$, where
$V_s=(d/a_s)^4$ and $\kappa$ is the
fixed stiffness. The remaining choice
likelihoods relative to fixed reference
probabilities have finite bounds given
by the sizes of the lists. The operator
norm of the exterior substitution is
at most one by the last column estimate
of Reflection §4. At fixed $s,d$ all
matrix dimensions are finite.

The fitted numbers for these levels
are bounded independently of depth
by Integration. Select on all $s,d$
at once so they converge. Dominated
convergence gives convergence of the
matrix kernels in the square integral
of the Hilbert–Schmidt norm, since at
fixed arguments they are continuous
in these numbers. Approximating each
entry by finite sums on measurable
rectangles gives finite rank operators,
with operator norm error bounded by
that square-integral norm. This proves
compactness of the limiting operator and
operator norm convergence. It acts
on the whole input of (1) at $s+1$,
bounded in square integral. Its output
is exactly the desired coefficient
at $s$, since the numerical subtractions
are already included. This gives relative
compactness in the square integral for
each word.

Take a further diagonal over all fixed
levels, selected periods, dimensions,
degrees, basis lists, rational boxes
and dense profile sets in $C^{D+1}$.
Use the lifted sheets with the prescribed
signs. The dense sets may use a slightly
larger support preserving any positive
margins. Every vector space used at a
fixed weight is finite dimensional,
and the weights are half integers.
By telescoping one argument at a time
in (1) this gives strong convergence
for all such profiles and vectors.
It also gives convergence in $L^1$
of the whole ket density. As in
Density §3, attach all the remaining
conditional draws through level zero.
A change of density costs its $L^1$
difference by probability normalization.
A change of the finitely many likelihoods
costs a quantity tending to zero by
dominated convergence against the fixed
limiting density. The subsequent
centered substitutions are bounded
and converge at fixed arguments.
Hence one may test any bounded Borel
function of this fixed history and
any finite ordered centered rows
thereon, with the actual joint draws
at every overlap. This is convergence
in variation for the indicated densities,
not a weak convergence restricted to
a countable set of Borel tests.

By (1) the same limits result if the
marks are born at any $t(N)\to\infty$
below $N$. Derivatives (8) gives all
the physical polynomial labels with
the indicated extra profile orders.
Reflection (1) now gives fixed-period
positivity for every finite matrix with
the stipulated margins on that hierarchy.
The same reasoning applies to a torus
filled with a finite number of groups
at each fixed $d$. It does not use
any of the volume estimates below.

## 3. A bound independent of the number of groups

Use the cells of Volume §1. For
$d=3^i$, $\ell=3^k/2^q$, $1\le q\le5$,
$k\le i$, the number $M=d/\ell$ of
cells on each axis is even. Put the
faces on link planes spaced by $\ell$
with offsets $(n_\mu+1/2)a_0$. In
these units $1/a_0$ is $32$ times a
power of three, so the planes are
common to all levels. The integer
$M$ counting cells is distinct from
$M_{0,l}=a_0/a_l$ below.

Place up to $g$ groups per cell, at
most $p$ labels in each, of dimensions
at most $\Delta$. Use unit profiles
and orientation bounds for the
representatives as in §2. Use a
physical margin $\delta_0>0$ from
each face and distance at least
$2\delta_0$ between groups. One may
include in each cell a gauge-invariant
centered observation $Y$ of definite
parity as in Volume §1 with all
arguments at level $s$ a distance at
least $B_s a_s$ from the faces,
$B_s=8 b_s$ as in Reflection §5.
Take $\ell>4\max(\delta_0,B_s a_s)$.
The physical products in the cell
may have arbitrary coincidences in
each group. For the bounds use
Products evaluated groupwise. Depths
beyond the fixed reference thresholds
for an individual group suffice in
this computation. The cutoff limit
at any fixed $d$ agrees with the
full-list limit of §2.

**Local sums.** Write $l$ for the
level and $j=J_{l+1}$, $L=L_{l+1}$
for a step there. Put
$$
   \delta=\frac1{40p},\qquad
   \kappa_*=\max(\Delta-4,0)+4\delta,\qquad
   r_l=r_* M_{0,\max(l,l_0)}^{-\kappa_*},                            \tag{2}
$$
where $0<r_*\le1$ and $l_0$ will
be fixed independently of $M,N$.
These are label radii, unrelated to
the trial disks of Integration. At
cover exponent two take $g_l,q_l$
to be the two evaluated norms of
Connected (1), summing respectively
over nonempty sets within one group
and sets meeting at least two groups.
At a given root each set $I$ is
weighted by $r_l^{|I|}$. The sum
is **inside** the supremum over
roots. We show
$$
 \begin{aligned}
     g_l&\le C r_* M_{0,l}^{-2\delta},\\
     q_l&\le C r_*\exp(-c_0 M_{0,l}^{19/20})\quad(l\ge l_0),\\
     q_l&\le C_{l_0}r_* \quad(l<l_0).
 \end{aligned}                                                      \tag{3}
$$
The constants can depend on the
geometry and labels per cell.

For $g_l$, a surviving evaluated entry
at cover $n$ must read a descendant in
a contributing profile support within
$C(1+n)b_l a_l$ of the root. This
holds at a diagonal derivative too,
and is preserved under support
enlargement and every placement.
The number of possible cells at that
distance is at most $C_\ell(1+n)^4$,
including an overcount of periodic
copies. Each has at most $g(2^p-1)$
single-group subsets to consider.
Use an extra cover unit on the
output in Products (6), with its
prescribed reserves as in Columns
§2. More explicitly that proof of
(6) uses the linear and nonlinear
bounds once at the desired output
exponent, the induction at input
exponent two and the lifts (5)
of Columns at the output exponent.
The constants at finitely many
early levels are fixed. The spare
unit pays the above count. At $N$
use the bounded support stencil cost
with startup failures assigned as
in Products §3. The exponent from
one group before the radius obeys
$$
    w_I-4+(2|I|-1)\delta
               \le |I|(\kappa_*-2\delta) .
$$
Since $r_l\le r_*M_{0,l}^{-\kappa_*}$,
this proves the first line of (3).

For the remaining sets take $l$ so
large that the cover lower bound
in Products §5 holds with
$n\ge c_0(m-1)M_{0,l}^{19/20}$
for $m\ge2$ groups. The constant
is independent of their total number,
since the traversal there meets at
most one selected point per enlarged
ball and the minimum separation is
fixed. These sets have no starting
terms and their evaluation uses
Products (5) without projection.
From exponent four to two on the
output the gain is at most
$e^{-2c_0(m-1)M_{0,l}^{19/20}}$
in the upper bound. Restoring the
radii to $r_l$ costs at most
$L^{2\kappa_*p(m-1)}$ since
$|I|\le pm\le2p(m-1)$. At the input
radii use Connected (2)–(3) with
the proof of Products (7), including
its per-flag count for this evaluated
list. Indeed, before summing the
orders of the nonlinear operation
one can use independent choices of
sets at each distinguished hit after
the raw flag bound. The exponential
divisor and the plane-tree count in
Fixed marks §3 then give a bound
$\sum_{k'\ge2} p_l^{k'-1}
 (g_{l+1}+q_{l+1})^{k'}$ with
$k'$ the number of occurrences.
Increasing the scale polynomial
$p_l$ by a fixed factor to include
the geometric sum gives
$$
 \begin{split}
 q_l\le \sup_{m\ge2}
   \left\{L^{2\kappa_*p(m-1)}
                    e^{-2c_0(m-1)M_{0,l}^{19/20}}\right\}
 \big(C_j L q_{l+1}+p_l(g_{l+1}+q_{l+1})^2\big)                    \tag{4}
 \end{split}
$$
provided $p_l(g_{l+1}+q_{l+1})\le1/2$.
For the linear part the set of labels
does not change. Use Columns (2) at
the lowest weight and count the
$L^4$ preimages. All these operations
work with the absolute sum over
the original sets at one radius.
There is no new choice of $m$
individual groups after (4).

Choose $l_0$ large enough that, for
$l\ge l_0$,
$$
   2\kappa_* p\log M_{0,l+1}
       +\log(4(1+C_j L))\le c_0 M_{0,l}^{19/20}.                   \tag{5}
$$
This follows from Integration (3)–(4),
in particular $L$ and $C_j$ cost at
most $C_\eta M_{0,l}^{\eta}$ for
every fixed $\eta>0$. Take $l_0$
also so the exponential in the
second line of (3) is at most
$M_{0,l}^{-2\delta}$. On the
inductive bounds at $l+1$ with a
common constant $C$ large enough
for the first line of (3),
$p_l(g_{l+1}+q_{l+1})\le C' r_*$
by $p_l\le C_\delta M_{0,l}^{\delta}$.
Make this at most $1/2$. The parentheses
in (4) are bounded by
$C r_*(C_j L+1)$. The supremum
costs at most
$e^{-c_0 M_{0,l}^{19/20}}/(4(1+C_j L))$.
This proves the second line of (3)
from $q_N=0$. For $l<l_0$ use the
same linear and nonlinear estimates
with radius unchanged and no cover
gain. At each of these finitely many
levels a bound $C' r_*$ at the input
implies one with a new finite constant
at the output after decreasing $r_*$
for the smallness condition. This
gives the last line. The threshold
for a fixed group and $l_0$ may be
required below $N$ since we are
taking the cutoff limit first at
each period.

**Extraction at a fixed radius.** Take
$r_{l_0}$ on every label. For a
cross-group array or scalar at
$l\ge l_0$ go directly from input
radius $r_{l+1}$ to that radius in
(4). The price is now at most
$$
          M_{l_0,l+1}^{\,2\kappa_*p(m-1)}
              \le M_{0,l+1}^{\,2\kappa_*p(m-1)} .
$$
It is covered by (5). The same-set
linear scalar map uses only $q_{l+1}$.
There is no scalar subtraction for
a set across groups. Thus all such
scalar terms combined cost at most
$$
 C\sum_{\substack{l<l_0\\\mathrm{levels}}} V_l+
 C\sum_{\substack{l\ge l_0\\\mathrm{levels}}}
              V_l e^{-c_0 M_{0,l}^{19/20}}\le C'd^4 .
$$
Indeed $V_l=d^4 a_0^{-4}M_{0,l}^4$
and the second weight after the fourth
power is at most $C M_{0,l}^{-1}$,
summable by $M_{0,l}\ge3^l$.

For a set in one group use its
**unevaluated** estimate of Products
§4, including its Taylor terms.
The sum of its scalar remainders is
bounded by a constant per group,
hence per cell, with constants unchanged
by location in the torus. For the
pending scalar subtractions below
$s$, use the full bound on the
numerical terms in Products (12).
At a given level $l<s$ and cover $n$
the number of candidate cells per
root is bounded by $C_\ell(1+n)^4$
as before, also for the central
Taylor value and the one-label
subtraction. The spare cover pays
this and the fixed polynomial losses
of the Taylor terms. There are
finitely many such levels, costing
at most $C_s V_s$. On the arrays
at $s$ the change to $r_{l_0}$ for
a single-group term costs only the
fixed factor
$M_{l_0,\max(s,l_0)}^{p\kappa_*}$.

Now estimate the normalized density
as in (1) by the absolute exponential
and packing sums, retaining the label
radii. The scalar and the array bounds
just proved, the unmarked bound in
Reflection §4 and its vacuum inequality
(10) give
$$
       r_{l_0}^{-pgM^4}\exp(C d^4+C_s V_s)                          \tag{6}
$$
in essential supremum for the whole
filled coefficient. Each label costs
one inverse radius. No constant in
this expression depends on $d,N$
or the total number of cells. The
onset of the vacuum bound is allowed
to depend on $d$. At each fixed period
use (6) beyond that onset.

For a level-$s$ observation $Y_c$ in
cell $c$ use its operator norm on the
exterior ket at the given arguments.
Write $\|Y_c\|_{L^1}$ for the integral
of that norm against the unweighted
reference probabilities. The norm of
the joint product is at most the
product of these norms at fixed
arguments. Its majorant integrates
to the product of the individual
integrals since the Haar arguments
are disjoint and the instruction
choices in one region are independent
of the union of the others by Signed
instructions §1 and Repair §1 with
the chosen margins. No independence
is used in the physical gauge law,
which is included in the density.
Divide the exponent in (6) by $M^4$,
using $d^4/M^4=\ell^4$ and
$V_s/M^4=(\ell/a_s)^4$. At the
cutoff limit, for the filled cells
$A_c$ this proves
$$
   \left|\omega_d\left(
       \prod_{\substack{c\\\mathrm{cells}}} A_c\right)\right|
       \le C^{M^4}
          \prod_{\substack{c\\\mathrm{cells}}}\|Y_c\|_{L^1}.          \tag{7}
$$
The constant can be enlarged for the
finite signed images of the labels.
One can first use bounded Borel
observations. Extension of a single
cell to integrable observations will
follow below.

## 4. Local distributions and the volume limit

**Removing the extensive cost.**
Apply the four-axis chessboard argument
of Volume (6) to the fixed-period
cutoff limits of §2. All reflected
halves are admissible grouped words,
since every group stays a positive
distance from the faces and every
cross-group subtraction vanishes.
In particular renormalizing such
a union agrees with multiplying the
renormalized words in the indicated
order. Products of definite parity
can be reflected in either order
up to a sign from reversing the
odd labels and the spin seam.
The signed action in Reflection (13)–(14)
and Hierarchy §4 identifies the
images obtained along different face
paths up to such signs. Even cell
count gives a well-defined identification
in absolute value, since any closed
path is generated by commuting
perpendicular reflections, inverse
steps and full-period moves. For
example on one axis the two reflecting
faces of a cell generate translations
by two cell lengths, and a reflection
changes the parity of the cell index.
No reflection on that axis fixes
the cell modulo even $M$.

For one axis the Cauchy–Schwarz
inequality bounds the square of the
absolute value at an assignment by
the product for the two assignments
formed by reflecting each half across
its end face. One uses both arguments
in the positive half of the form,
transporting the other half there by
reflection. Opposite parities pair
to zero. For finitely many possible
slab words rescale each so that its
constant assignment has absolute
value at most one. If a constant
value is zero the rescaling may be
arbitrarily large. A maximum larger
than one would have a maximizing
assignment with a longest constant
run. Unless the run is the whole
circle, reflect the half containing
it from one end if it is shorter than
$M/2$, and a half within it otherwise.
The resulting assignment is still
maximizing by the inequality and
has a longer run. This is impossible.
Undoing the scaling gives the product
of the constant-assignment bounds
to the power $1/M$ on each axis.
Iterate in the other three axes,
grouping the slabs already obtained.
Thus the exponent is $1/M^4$ for
each original cell.

Take one word $A$ in one cell and
the identity elsewhere. The normalized
empty coefficient is one. Applying
this exponent to (7) and restoring
profile and vector bounds gives
$$
 \left|\omega_d(A)\right|\le
   C(s,p,g,\Delta,\ell,\delta_0)\,\|Y\|_{L^1}
       \prod_{\substack{i\\\mathrm{physical\ labels}}}
                    |v_i|\,\|f_i\|_{C^{D+1}} .                    \tag{8}
$$
Here $v_i$ are the representative
vectors of Products §1 in fixed
coordinates. Reflections act by
bounded matrices at each fixed weight,
and preserve the reference law with
the lifted transports. For the auxiliary
operator norm this follows also by
the canonical creation and removal
exchange of Plane (3) as used in
Volume §3. Equivalently at fixed
$s,\ell$ all norms in the finite
slot algebra on the cell are equivalent
with constants independent of $d$.
For $d\ge2\ell$ but $i<k$ only finitely
many selected periods were missed.
Use (1) and integration of $|Y|$
for these periods and enlarge the
constant. This proves (8) and its
extension by density to $L^1$.
The estimate for $m$ prescribed
nonempty cells follows as well with
the product of their $m$ separate
right hand sides, leaving all other
cells empty. The constants are
independent of the relative cell
locations. These are estimates of
the **cutoff limits**.

**One sequence in volume.** Exhaust
the compact sets by the cells just
used, for instance with $q=1$ and
increasing $k$ with suitable grid
offsets. For sufficiently large
periods the lifted finite neighborhoods
of the fixed observations have the
same restriction of the reference
probabilities. In particular by Repair
§1 and Signed instructions the
restrictions of each displacement
coloring to finite open segments have
the prescribed open-word law and
separated segments have the same
independence once the lifted adjacency
relations agree. No cycle of a fixed
nonzero displacement is contained
in these fixed lifted sets for all
large periods. Include the common
frame variables in the same law.
The spaces of $L^1$ tests of finitely
many such choices and links with
finite-dimensional slot coefficients
are separable. One may average them
over gauge transformations, which
does not increase the norm.

Use a countable dense set of those
tests, and the dense profiles and
vectors of §2 at every fixed order,
together with rational positive
margins, all cells and fixed levels.
Select one further subsequence of
periods for the cutoff limits and
the fitted numbers at every fixed
level. Inequality (8) and multilinearity
extend this selection to all tests
in the stated classes. The cell and
its margins are only used for the
estimates. The functions evaluated
at finite period are the same on
overlaps. A word of observations at
several levels is evaluated at its
finest one by the conditional kernel
on all its requested reads. The
support calculation of Reflection
§5 keeps it in a sufficiently large
cell. The actual operator is bounded
on $L^1$ for this fixed finite set
of arguments, since its likelihoods
are bounded by the argument of §2,
and the fixed-dimensional substitutions
are bounded. The dependence on the
fitted parameters is continuous in
this norm on each test by dominated
convergence, with all decisions
at the same arguments. These
statements apply to the joint
kernel with shared reads, before
any multiplication of separately
averaged tests. Thus (8) passes the
exact linear change of level to the
limit as in Volume §4. In particular
at every fixed order the functional is
$$
       \omega_\infty(A)=
              \lim_{d\to\infty}\ \lim_{N\to\infty}
                            \omega_{d,N}(A)                         \tag{9}
$$
on the two subsequences. No interchange
of these limits or of a separate mass
limit was used.

**Joint tests.** For $p$ physical
positions apply Derivatives §4 to
(8), allowing $D+1+\lceil\Delta\rceil$
derivatives at each position. Extend
a smooth joint test supported on a
fixed box by zero inside a larger box
and use the Fourier series on the
larger box. Insert smooth single-position
cutoffs equal to one on the original
box. At frequency $n\in\mathbb Z^{4p}$
the product of the resulting norms
is bounded by
$C(1+|n|)^{p(D+1+\lceil\Delta\rceil)}$.
Integrating by parts $r$ times along
a component of largest magnitude bounds
the coefficient by
$C(1+|n|)^{-r}\|\Phi\|_{C^r}$ for
the joint profile $\Phi$ and $r$
of §1, with the direct integral at zero.
Since
$$
 \sum_{\substack{n\in\mathbb Z^{4p}\\\mathrm{Fourier\ frequencies}}}
                       (1+|n|)^{-4p-2}<\infty,
$$
the series extends the functional by
the asserted joint seminorm, before
and after the volume limit. Use (1)
with its own constant for the same
calculation at fixed period before
the cutoff limit. Smooth Fourier
sums converge with every prescribed
derivative. Their product-cutoff
versions therefore give the unique
extension to compactly supported
smooth tests. They can also be taken
strictly inside a prescribed half space.
For disjoint regions use separate boxes
for the positions, and finite partitions
inside the open set of separated
arguments on any compact subset.
This proves consistency of the
distributional restrictions as well
as on product profiles.

For each fixed reflected matrix on
four-space the other plane leaves its
compact supports for large periods.
Apply the fixed-period result of §2
and (9), then the joint test extension.
The limiting functional has the exact
$a_0\mathbb Z^4$ translations and proper
signed permutations about common roots,
by the finite laws of Reflection §5.
To prove the adjoint identity place a
parallel grid plane below all supports
and margins. The matrix on the empty
word and $F$ is Hermitian. Hence for
even $F$,
$$
          \omega_\infty(\Theta F)
                       =\overline{\omega_\infty(F)} .               \tag{10}
$$
For odd $F$ the two sides vanish.
The composition of the two parallel
reflections translates by twice their
separation, a grid translation. This
gives (10) on any of the stated
planes, without a restriction on
where the plane meets the support
of $F$. Unbuffered fixed finite local
observations can be placed inside
a large cell and above a sufficiently
distant plane for (10). Positivity
for observations adjacent to the
reflecting plane is not asserted by
this argument.

## 5. A bound over all translates of a fixed number of boxes

For the pure physical fields the
estimate also gives a tempered
distribution on all $4p$ variables.
To see this, take product profiles
supported in $p$ translates of a
fixed cube of side $b$ in physical
space. Choose $\ell$ as in §3 with
$$
                  \ell>p(b+2\delta_0+2a_0)
$$
and sufficiently large for its other
requirements. On one axis the grid
offsets modulo $\ell$ of the cell
faces have spacing $a_0$. Each of
the $p$ enlarged intervals excludes
at most $(b+2\delta_0)/a_0+2$ such
offsets. Choose an allowed offset
on each axis. Put all the labels
in the same cell in one group, and
leave the other cells empty. There
are at most $p$ occupied cells
and a uniform positive margin.
Use the multiple-cell version of
(8) with the largest constants for
these finitely many group sizes.
This works for all sufficiently
large periods for the given translates.
The resulting four-space bound is
independent of the translates. The
Fourier calculation also gives the
same joint seminorm with uniform
constant on all products of these
translated boxes, enlarging $b$ by
a fixed amount for the smooth cutoffs.

Take a smooth partition of unity by
integer translates of fixed compact
bumps, on each position, with uniform
derivative bounds through order $r$.
For a Schwartz test the sum of the
joint estimates on these boxes is
therefore bounded by a constant times
$$
       \max_{|\alpha|\le r}
        \sup_{y\in\mathbb R^{4p}}
             (1+|y|)^{4p+2}|\partial^\alpha\Phi(y)|.                \tag{11}
$$
Indeed the weight on the translate
of each fixed box centered at the
integer vector $n$ controls a constant
times $(1+|n|)^{4p+2}$, and the
reciprocal is summable as above.
This proves the extension by continuity,
with no bound asserted uniform in $p$.

The theorem uses the original scalar
subtractions of Products. They may
depend on the auxiliary grid origin.
Arbitrary translations of coincident
products, other source families, and
the identification of independently
renormalized fields are separate questions.
There is no assumption of uniqueness,
clustering, a nonzero matrix element
for every polynomial or a mass gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
