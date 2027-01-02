# A uniform local source radius by four positive cuts

OpenAI Codex, 2027-01-01. C18 local sources. Use [the per-cell
estimates](../../research/overlap_adjoint_20261205/overlap_antiperiodic_radius_dec25.md)
and [the finite cutoff comparison](../../research/overlap_adjoint_20261205/overlap_ap_radius_dec25.md).
We prove the bound before any period limit on the common sequence
of [vacuum §4](vacuum.md).

## 1. Test class and budget per copy

Fix a physical compact box $B$ and a finest auxiliary observing
level $s$. Include the link and reference tag arguments at $s$,
the requested joint history down to level zero, and centered
auxiliary row coordinates at those levels. To read step choices
from $s+1$ start one level higher. Enlarge $B$ to contain all
the desired argument stencils. For example if $B$ lies in a
cube of side $h_B$, the number of spin coordinates is at most
$32\sum_{l\le s}\lceil 2+h_B/a_l\rceil^4$. At these fixed
levels sum over all ordered coordinate monomials in a fixed
basis order. By alternation this covers repetitions and any
other order, with the usual permutation sign. In addition
allow any finite current and pair list of [collisions](collisions.md)
with unit orientation and $C^4$ profile bounds supported in $B$.
Denote the normalized coefficient measures with these insertions
at $u$ by $F_u$, using $u=N$ and $u=t$ of comparison §4. Include
all scalar subtractions. On local history arguments take total
variation individually on each coefficient. Weight the current
and pair subsets $I$ by $\prod_{j\in I}\eta q_j$ where $q_j\ge0$,
$\sum q_j\le1$ and sum. Write $\|\cdot\|_\eta$ for the supremum
of this sum over lists and weights.

Take $b$ a sufficiently large power of three so a tile of side
$b a_0$ contains the box with all margins of halves §1 and the
extra birth neighbourhood, leaving at least one extra $a_0$
on each face. Translate the array of cuts to put all faces
on level-zero link planes. For all sufficiently large $d=3^i$
the count per axis $n_0d/b$ is an even integer. Put
$M=(n_0d/b)^4$. Thus $V_s/M=(bL^s)^4$. Allow any set of
occupied tiles, with disjoint label names, and total budget
**one per tile**. Include one local coordinate monomial
times a Borel multiplier of modulus at most one in each
occupied tile. Each individual half-word must be a singlet
for [paired §1](paired.md). For estimating a component with
an arbitrary multiplier on the original tile, average their
product over the site gauge group at all its endpoints. The
expectation is unchanged by gauge covariance of the samplers,
and the average has the same support. A transformed slot has
unit row norm. This argument applies separately on each tile
because the full enlarged endpoint sets are disjoint.

## 2. Integrated cost of the array

Use physical radii $r q_j/8$ on this array at first.
After substituting the profiles keep every support record.
In the evaluated norm use (1) of profiles with exponent two,
radii $r q_j L^{2l/5}$ on level $l$, omitting only the profile
supremum. The rough linear and nonlinear estimates (3) there
still hold. Indeed evaluation commutes with each integration
and product. Root-to-hit conversion sums a polynomial in
$(1+b_{y_l})(1+n)$ against one spare cover exponent. In that
sum all labels are counted **at the incoming root**. The
positive majorant uses independent choices only after the
distinct-slot and recipient checks, including the maximum
of 32 raw slots at one site. No global label sum is needed
as an extra factor. The gain for a zero constant reading cannot
be used after deleting terms whose evaluation is zero.

Instead evaluate the established linear and degree-two solutions
of collisions §1 at every level. A column only reads profile
arguments in its own cell, meeting a bounded number of tiles.
This gives $C r L^{-9l/100}$ at degree one. For two labels
$j,k$ run that degree-two proof on the list consisting just
of them, with a spare cover exponent. By homogeneity each
weighted bound has factor $C r^2 q_j q_k L^{-2\gamma l}$.
For a nonzero evaluated entry with root $o$ and cover $n$,
each profile meets descendants in radius $C(1+n)b_{y_l}a_l$.
Thus $e^{-n}\le C e^{-c(R_j+R_k)}$ where $R_j$ is the physical
distance to the tile containing profile $j$. The sum over
$j,k$ of $q_j q_k e^{-c(R_j+R_k)}$ is bounded independently
of $d$ by the square of a four-dimensional exponential sum
over tiles. Numerical coordinates $z_l,v_l$ alone need no
such property. They appear multiplied by diagonal columns,
so they evaluate to zero for distinct tiles and read just
one cell for a single tile. This proves the second-degree
bound $C r^2 L^{-2\gamma l}$ in the evaluated norm.

Higher degrees use the ordinary rough multiplier $C L^{-1/5}$
and quadratic forcing $P K^2 r^2 L^{-7l/100}$ as in collisions
(2), now in the evaluated norm. Hence the total increment costs
$K r L^{-\gamma l}$ and the unsubtracted scalar of degrees
at least two costs $C r^2 L^{-\gamma l}$ at each root. Take
$K$ large and $r$ small after the two low-order constants.
For the scalar remainder within one tile use the unevaluated
collisions (3) on the sublist there, valid by restriction.
Summing over tiles gives $C r^2 M L^{-16l/25}$. Across tiles
the subtraction vanishes. For nonzero entries meeting two
tiles the profile separation gives
$1\le C(1+n)^4 L^{-4\nu l}$, $\nu=19/20$. Sum with the
cover reserve and physical radius gain $L^{-4l/5}$. The
total is at most $C r^2 V_0 L^{-16l/25}$. The first-order
scalar is removed exactly.

The remaining pending subtractions at $l<s$ use only individual
tile lists. At each central point at most one tile contributes
positive-degree Taylor products. Their absolute sums cost
$C r^2$ per root as in matching §1. For degree one use the
linear scalar bound on the evaluated array, $C r$ per root
after the radius change. Thus the pending cost is bounded by
$C(r+r^2)\sum_{l<s}V_l$. With every subtraction pending at
$t$ it is at most $C r V_t$. There each site touches at most
one list and the same-site preimages from other tiles vanish.
The total absolute coefficient norm as an observation on the
ket at $t$ is consequently at most $e^{C V_t}$.

At $s$ the absolute sum in the regular exponent and packing
is at most $C K r V_s$. Applying vacuum (1),(5), including
the scalars just estimated, bounds the sum of coefficient
suprema of the normalized physical density by $e^{C_s V_s}$.
The order of supremum and sum is justified because the
individual branch and support estimates precede evaluation of
the gauge data. The remaining history kernels have mass one.
The simultaneous evaluation of all coordinate slots costs
at most one by the Gram determinant on their cumulative rows
to level $s$. This proves the same exponential bound on the
weighted physical reading for the entire array.

## 3. Taking the root on a single integral

For this whole list at the moving insertion $t$, changing
to the paired comparison costs at most
\[
                 2^{-(N-t)}\exp(C' A_t).                            \tag{1}
\]
Indeed use comparison (4) at $t$, and the preceding full
operator sum at that level. The later transition kernels cost
$C V_t r_t^{\rm trial}2^{-(N-t)}$ in variation by comparison §4,
where $r_t^{\rm trial}$ is the inverse coupling disk radius.
The cumulative row difference costs $C2^{-(N-t)}$ per
coordinate, with the other rows of norm at most one.
There are at most $C_{B,s}M$ of them and no factorial by
alternation. This proves (1) after increasing $C'$.
At fixed $d$ impose (1) at most one by delaying the cutoff
once, independently of the number of labels. Every such
comparison array now costs at most $\exp(C_s' V_s)$.

Take $k$ specified labels on a single tile, with weights $1/k$
each. Divide their ordered coefficient times the auxiliary
observation by $(8k/r)^k$, with divisor one when $k=0$.
Every array made from signed reflected copies and blanks has
modulus of its comparison expectation at most $e^{C_s'V_s}$.
Place all signs using halves §2 including the order reversal
on each reflection. Orientation changes belong to a fixed
finite spin group up to signs. Uniform orientation bounds
can be included in the initial radius choice. Each copy
uses the same physical numerical prescriptions at its new
location because the translations are by whole cells and
the reflection planes respect every descendant grid. No
initial counterterm connects two distinct tiles. The proof
of halves (1) therefore applies to each cut through faces
of the array, at finite cutoff on the comparison law.
For the two half-products opposite parities give zero.
For equal parities use Cauchy–Schwarz on that one positive
form to bound their reading in modulus by the geometric
mean of the two readings formed by keeping one half and
reflecting it into the other. No spin character is changed.

At each comparison choose the retained half uniformly.
The occupied count is a bounded martingale since each retained
count doubles. In one direction regard the transverse occupancy
patterns as a circular list of slab labels. Cut before a longest
constant run, with the opposite cut half a period away. With
probability at least $1/2$ the new array doubles that run or
makes this direction constant. Thus a fixed finite number
of consecutive favourable choices suffices, and blocks of that
length give almost sure stopping by a geometric bound.
Directions made constant remain so on subsequent axes. Apply
this on all four axes. Starting with one occupied tile, the
probability that the terminal array is full is $1/M$ by
bounded convergence. A zero initial expectation needs no bound.
Otherwise every descendant in a geometric mean is nonzero.
Apply the logarithmic inequality for a bounded number of
trials, bounding unresolved arrays above by $C_s'V_s$ and
using log value zero on the empty array. Let the trial count
grow. The initial logarithm is at most
$C_s' V_s/M=C_s'(bL^s)^4$. Undo the divisor and apply (1)
once more on the single tile. For every Borel multiplier of
modulus at most one, the physical coefficient therefore costs
at most
\[
                 2 e^{C_s'(bL^s)^4}(8k/r)^k .                      \tag{2}
\]
This includes complex multipliers, hence also variation on
the local history.

## 4. All orders and both births

For the original list $\sum_{|I|=k}\prod_{j\in I} q_j\le1/k!$
by expanding the $k$th power of the total budget. Using
$k^k/k!\le e^k$, take $\eta\le r/(16e)$. Equation (2)
then sums by $\sum_{k\ge0}2^{-k}$ even with the variation
supremum separately on each coefficient. Sum the fixed
number of coordinate monomials from §1. A bounded ball of
auxiliary rows with any fixed total radius is allowed by
expansion in this finite basis. The cost per unit row is
at most the square root of the coordinate count, with
$a_l^{-3/2}$ or its specified physical factor at level $l$.
The sum of these additional subset costs is bounded by the
exponential of the total scaled radius.

For $F_N-F_t$ on one box apply matching §§2–3 at $s$ with
the pending subtractions as in halves §3. This estimate holds
also with the coefficient sum outside the supremum. Indeed
in the difference of products use the summed majorant at the
single differentiated factor, and the absolute products of
the remaining factors. The cost at the differentiated factor
is $C_B(1+V_s)L^{-(t-1-s)/20}$ by the array bounds and the
pending scalar estimates at the fixed lower levels. Apply
the same kernel, row and projection estimates as for $F_t$.
The resulting $C_{d,s,B}L^{-(t-1-s)/20}$ is at most
$L^{-(t-1-s)/40}$ after a period-dependent delay, common to
all the lists. Therefore
\[
     \max(\|F_N\|_\eta,\|F_t\|_\eta)\le C_{B,s},\qquad
     \|F_N-F_t\|_\eta\le C_{B,s}L^{-(t-1-s)/40}.                    \tag{3}
\]
Finitely many smaller selected periods use their fixed-period
bounds. On half the radii the tail from degree $k$ gains
$2^{-k}$. The constants in (3) are independent of period
and cutoff after the indicated onsets. This removes the
extensive price for the centered local list. Open microscopic
paths, shared noise and the raw contact terms still need
estimates in the joint experiment.
