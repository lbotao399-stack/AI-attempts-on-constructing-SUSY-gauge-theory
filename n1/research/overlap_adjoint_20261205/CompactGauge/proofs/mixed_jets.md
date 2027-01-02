# Bounds for the open central legs

## The additional arguments of a reading

Use [the smooth central insertion](shells.md) and
[the common simple columns](joint_columns.md).
The following estimates are for fixed lists, through
any finite weights. At a leg of central dimension
$d$ keep the dimensionless argument $a_s^d Z(x)$
in the Wick symbol, where $Z$ denotes the physical
central curvature or spin. In the dual estimates
replace **this dimensionless argument** by a test.
Keep the location $x$ in the determining hull.
At a differentiated leg use
$\rho_s^{|\gamma|}\partial^\gamma$ of that argument,
$\rho_s=b_s^2 a_s$. Use the profile norm of
[the placement](marks.md) with these additional
positions, separately symmetric on equal curvature
legs and alternating on equal spin legs. The tests
are closed in each curvature argument, also when
the other arguments are fixed. Use the source order
of all central and simple letters before these
projections. In taking a dual bound one may keep
ordered leg names and only symmetrize the actual
values. For estimates on a fixed list allow through
$D+1$ derivatives in **each** additional argument,
where $D$ is the order specified by $\max(5,4+\lceil p(\Delta-4)_+\rceil)$
for $p$ labels through dimension $\Delta$.
For the elementary paths below one may increase
this finite order to $D+2p+4$ throughout.
Enlarging the derivative list decreases the dual
supremum. All derivatives of the joint test in the
remaining arguments are available with the same
restrictions. The product inequality in the placement
calculation consequently holds for these tests.

Let $u$ be the sum of the $d$ of the open legs.
A reading has simple weight $w'$, now including
the identity $w'=0$ when $u>0$, and central
polynomial degree $i$. Its field weight is
$w'+u+i$. Use the ordinary homogeneous Taylor
coordinates in the central variables about the root
in units $\rho_s$. The homogeneous pieces of a closed
two-form about the root are closed since the exterior
derivative is homogeneous of degree minus one. Thus
there is no lost equation in the Taylor remainder.
The inverse lifts use the central derivative evaluations
at the root, dual to these polynomial spaces, times
the original simple lifts. Symmetrize and alternate
on the genuine powers before taking the right inverse.
The finite-dimensional inverse can be chosen equivariant
by averaging, and on a tensor with a pure summand
keep that summand's prescribed lift. At the reference
$r$ the elementary conversion for the additional
legs is exactly $a_r^{-u}\rho_r^{-i}$. This undoes
the two test dilations, with no coupling assigned
to a Maxwell field already in canonical units.

For derivatives use the complement rule of
[the derivative calculation](marks.md). With central
arguments its proof works on every tensor containing
a spin leg, a nonunit simple monomial or two curvature
legs. Indeed a free factor suffices and each linear
curvature factor shifts positive exterior homology
by two. For a single central curvature keep the
space of closed jets itself. Move derivatives onto
the profile with the usual sign. On this last
module apply the Bianchi relations as identities
of the smeared curvature, including in higher
lists as detailed below. The identity field has
only its undifferentiated integral.

## Linear transfer

At one child there is no edge between distinct
entries. Thus the Wick rule acts by the identity
on the *physical* open coordinates, with exact
factor $R^{-u}$ on the dimensionless variables,
$R=L_{s+1}$. Apply the original simple map also
to its scalar, retaining the scalar as a coefficient
when a central leg is present. An input numerical
simple identity is returned exactly, with no
change of the unmarked ket. In a chosen simple
parity the possible simple weights are then
$0,3,4,\ldots$ or $7/2,9/2,\ldots$. For a
zero identity reading the old positive-weight
estimate applies directly. With no such zero
use the bound of weight zero on the sum of the
identity and the other terms. Missing intermediate
weights add no projections.

Let $\bar w$ be the top including external profile
orders as in [the diagonal system](columns.md).
Translate the test to the child center in the
central and profile arguments at the same time.
A term of total degree $i$ in these arguments
carries $(\rho_{s+1}/\rho_s)^i\le (4/R)^i$.
When all readings through $\bar w$ vanish, its
simple part has zeros through $\bar w-u-i$.
If that permits the identity, in particular the
identity coefficient is zero on that polynomial.
Use the original one-child bound at the first
permitted larger weight. The remainder after
degree $\bar w-u-w_{\min}$, with $w_{\min}$ the
lowest simple weight allowed for this list of
legs, costs

$$
 C_j(1+n)^{\bar w-u-w_{\min}+1}
       (4/R)^{\bar w-u-w_{\min}+1}
$$

when the exponent is positive. Use the direct
bound otherwise. This is Taylor on the derivatives
below the remainder order and the input bound on
the rest. The additional orders on the central
legs cause no loss. A monomial with more open
legs than the top requires no cancellation and
uses $R^{-u}$ directly. The spare cover pays for
$1+n$. The one-child bound on the kernel of all
the readings is therefore

$$
             C_j R^{-\max(\bar w+1,u+w_{\min})}.                   \tag{1}
$$

Here the zero-leg case uses the original simple
positive minimum and emits its scalar. In the
positive-leg case there is no scalar emission.

At a top field reading of central polynomial degree
$i$ the diagonal factor is

$$
 R^{-w} (b_{s+1}/b_s)^{2i}
       \prod_{\substack{h\\\mathrm{simple\ copies}}}
       (t_{s,h}/t_{s+1,h})^{n_h}(h_{s,h}/h_{s+1,h})^{k_h},
             \qquad w=w'+u+i.                                    \tag{2}
$$

In fact translate the polynomial on each additional
position to the child. Every degree decrease would
require a lower reading of the compact lift.
The highest coefficient is unchanged before scaling.
Removing the lift with the same leading value gains
one power by (1). This proves the leading formula
and $C_j R^{-w-1}$ error also for lower readings.
The factor $(b_{s+1}/b_s)^{2i}$ lies between one
and $4^i$. The reciprocal is at most one.

Now use the triangular proof of
[the one-field and diagonal inverse](columns.md).
At a given field weight take all central polynomial
components in its leading block. External profile
derivatives act only on profiles. Thus in the
diagonal matrix the factor for a profile derivative
of order $k$ is still $(\rho_{s+1}/\rho_s)^k$
and the binomial factor merging positions is
unchanged. The inverse estimates and their
two-start differences hold with the same exponents.
The required finite constants for each top are
chosen before its ratio. For fixed open leg multiplicity
above a current top, (1) without a reading uses only
the number of open arguments, with no new inverse.
The number of types through the fixed top is finite,
and linear transfer preserves each open list.

## Nonlinear estimates

For an edge of $E_s$ the cost after dimensionless
normalization and differentiation of total order $j$
on its two positions is bounded by

$$
 a_{s+1}^{2d}\rho_{s+1}^{j}
              C_j a_{s+1}^{-2d-j}
         =C_j b_{s+1}^{2j}.
$$

For recombination with $K^{[s]}$ scale the outgoing
open arguments by $a_s^d$ and use the same bound
with $s$ in place of $s+1$. Both kernels are closed
in their curvature arguments. In applying the
product estimate an edge removes its own two
arguments. Derivatives on the other arguments
never hit that edge. This proves the bound for
test slices too, with a finite order-dependent
factor from the ordered derivative counts.
An $E_s$ hit costs a polynomial number of sites
within its range in child units times the old
anchor-to-leg count. The latter is bounded by
$C_j(1+b_{s+1})^4(1+n)^4$ for a fixed leg, paid
by spare cover. Only the $E_s$ edges require this
hit estimate. Every $K^{[s]}$ recombination is
internal to an already connected entry. These
observations give the nonlinear bound of
[the connected calculation](collisions.md) with
an increased delayed $p_s$ for a fixed list.
In applying $(1+n)^4$ at several hits use the
fixed number of legs on that list.

The true minimum field weights for this calculation
are at least $2$ in even parity and $3/2$ in odd
parity. All weights in one parity differ by integers.
Use the original references and $w_I$, with the
additional readings just specified. The elementary
inputs in the last section have explicit estimates.
For every other singleton solve by (2), and for
every other list solve the descending and ascending
systems, with its proper subsets already supplied.
A lift at the start has all position arguments
at one site, with the smooth physical central
arguments there. Its central field and profile
derivatives have their prescribed dilation factors.
The coefficient vector is common across all roots
in the reference by translation of entire child
trees. The two starts use the same $K^{[s]}$ for
every shared step.

For the descent the multiplier on a remainder in
the units of that proof, including one change of
start, is at most
$C_j R^{-1+\epsilon/2+1/20}$. This follows from
(1) times $R^4$ and the incoming factor
$R^{w_I-4+\epsilon/2}$. The new minimum matters
only when it gives more gain. The same ascent sum
and scalar Taylor argument give
$C_{I,\epsilon}H_s^{w_I-4+\epsilon}$ and the
difference with factor $M_{s,t-1}^{-1/20}$.
A simple scalar with remaining legs has already
been included in this descent. For a term with
no remaining leg the scalar Taylor order is still
$w_I$ when nonnegative and the power of its
summed remainder is still $-9/10$. Every additional
edge described here is internal to a fixed list.
No estimate summing arbitrary central valences
with one small radius has been used.


## Exact inputs on one and two central letters

Keep the pure undifferentiated central pair and
curvature-spin vertices, with arbitrary tensor
coefficients, *exactly* in the scheme of
[the path and cycle calculation](free_graph.md).
That is, use their ordered Wick polynomials with
the full $K^{[t]}$, their physical profile integrated
over continuous positions, and only the prescribed
scalar Taylor parts on closed cycles. This integration
over the position of a smooth bump defines a finite
ordinary lattice insertion by expanding the legs.
Partition it over the centered cells of any finer
start for the calculation. Use the orthogonal radial
cutoff and root average of that prescription on
the scalar integrals. Both starts have exactly
the same integrals. Use this convention on every
such sublist, including as a proper subset in
the recursion.

Here is the bound on what remains open at level
$s$. Sum first all cell placements of a pure
connected contribution and anchor it at a
uniformly chosen one of its vertices in the parent
cell. Retain the coordinates of all vertices.
This rule is applied before adjoining any simple
input. A pure entry has no gauge flags or auxiliary
tests. There is therefore no restriction to separate
cells on the other vertices. If already anchored
at a finer step, sum over its old anchor choices
with total share one before reassigning. A previous
closed scalar has no remaining legs and cannot
enter a subsequent connection.

Write $E=K^{[t]}-K^{[s]}$. At fixed smooth
surviving fields, the connected ordinary polynomial
after contraction of the higher shells has as its
open graphs paths with edges $E$ and two remaining
ends. Indeed within-vertex subtractions cancel the
self edges, the two-valent connected graphs are
paths and cycles, and disconnected graphs give
the ordinary exponential. At level $s$ writing the
two ends in Wick order adds their $K^{[s]}$ pairing
to the scalar if their types agree. For a singleton
retain just its original Wick symbol. This description
also follows by first contracting the sum of shells.
In particular every open graph has identical entries
at the two starts on their common levels.

Use relative coordinates along the edges of a path
and the absolute position of the chosen vertex. The
linear change is unimodular by successive deletion
of leaves. For each occurrence of the high kernel
the integration bound on a smooth test $f$ is

$$
 \left|\int E(v)f(v)\,d^4v\right|
 \le \|\partial f\|_\infty
       \int_{|v|\le a_s/8}|v|\,|E(v)|\,d^4v
 \le C a_s^{4-2d}\,a_s\|\partial f\|_\infty .
$$

Use (1) of [the shell calculation](shells.md)
and $|K^{[l]}(v)|\le C(|v|+a_l)^{-2d}$ at
$l\le t$ to perform the last radial integral.
The estimate holds on the full relative coordinate
because the constant part integrates to zero.
Apply it successively, commuting other relative
derivatives through the integral. At most $p-1$
physical derivatives hit any one argument and
$a_s/\rho_s\le1$. At the root the volume is $a_s^4$.
For $v$ vertices with end dimensions $d_1,d_2$ the
result in the dimensionless open symbols is

$$
 C_p a_s^4
 \left(\prod_{\substack{e\\\mathrm{path\ edges}}}a_s^{4-2d_e}\right)
 a_s^{-d_1-d_2}=C_p a_s^{4v-\sum_{\substack{i\\\mathrm{vertices}}}\Delta_i}.
$$

The cover is bounded in terms of the list. For
slices of the joint test with additional derivatives
use the increased finite orders stated above.
This proves the required fixed-list input estimate
even for the two-current curvature edge. Taking
the absolute value of that edge before the
constant subtraction would cost an arbitrarily
large logarithm of $a_s/a_t$.

For a fixed bottom level the compensated pure
scalar can be bounded without separating divergent
summands. It is the connected fully contracted
cycle with its prescribed Taylor subtraction,
minus the connected terms obtained by joining
the just bounded open paths by $K^{[s]}$.
This follows by doing the last Wick expansion
on the exponential of these paths. The latter
cost is finite at fixed $s$ on a bounded group.
For the former apply [the shell and trace bounds](free_graph.md)
to the mollified continuum kernels. In detail
the Fourier multipliers of the bumps have modulus
at most one for a nonnegative bump, the position
bounds hold with $a_t$ in place of $a$, the
long localized edge is smooth at the shell
scale also at the innermost cell, and the two
end multipliers converge strongly to one.
Take $\phi\ge0$ throughout. The same trace
Hölder bound on five spin edges and the same
dyadic Taylor tail $C s_*$ below physical size
$s_*$ give precisely the previous continuum
value by first keeping that size fixed. Every
path has the ordinary operator product by strong
convergence. Hence the bivalent prescription has
the same limits including the curvature contact.
In using this argument on many independent groups
keep **all** these closed scalars outside the
connected iteration. They need no separate
per-step remainder estimate. The absolute cost
of the starting numerical counterterms at fixed
degree is polynomial in $H_t$ by (1) there.

Finally put the pure **linear** central spin and
curvature insertions, including their derivatives,
outside the projection recursion. Pair them with
each other and with the remaining open arguments
by ordinary Wick expansion. Equivalently at the
bottom insert the pairings among these linear sources
and translate every open symbol by its pairing
with their tests. At the finite start this is
the completion of a Gaussian polynomial, also
with Grassmann shifts in their given order.
For each prescribed derivative order $j$ a
shift and its derivatives through $j$ cost at
most $C_B\|f\|_{C^{j+7}}$ uniformly in $t,D_0$
on translated bounded support. Indeed at frequencies
above one sum $(1+|p|)^{-7}$ after differentiation
and below one sum the spin pole or the bounded
projector. Derivatives on the inserted linear
field are moved onto $f$. For a jointly dependent
test apply the bound with the other variables
fixed first. Each such central curvature pairing
is closed, even before removing the bump, so a
linear Bianchi test gives zero beside every
other label. In this convention a linear source
in a larger list needs no contact counterterm of
its own. Its complete equation contact is retained.

For compact lattice errors first use the Gaussian
identity at the actual smoothed covariance. The
difference from the Wick coefficients used to
define the insertion is (2) of the shell calculation.
As in that calculation do its contractions last,
including within one remaining block. They are
smooth closed tests with the indicated small norms.
The preceding bounds and the fixed-period terminal
bound on the simple ket at level zero multiply
one such difference by a fixed constant. Explicit
pure-cycle subtractions are numbers, and the
remainder for the perturbed covariance is obtained
by the same last pairings on the open paths.
Thus the error is $C_{D_0,I}a_N^{1/4}(1+H_t)^{C_I}$
at fixed period. This avoids multiplying it by
unbounded microscopic derivative counterterms.
