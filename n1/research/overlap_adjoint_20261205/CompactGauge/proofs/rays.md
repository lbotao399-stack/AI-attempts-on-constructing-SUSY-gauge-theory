# Repeated rays and protected observations

## Contraction in a common tensor product

Use the fixed-anchor monotone lifts of [the measured families](rows.md).
Keep a fixed number $k$ of paths with their original adjoint
entries. Reverse selected paths if necessary to give nondecreasing
coordinate on the axis of the calculation. A reversed transport
uses transposed indices. Arrange the bonds in layers by midpoint
on that axis, so integer and half-integer layers alternate.
Each interval of layers takes a consecutive subword of each path.
On a given interval list, for each distinct bond, the pattern
of its signed uses in $\{-1,0,1\}^k$. In the matrix of these
columns group identical nonempty rows. They are identical
directed paths, since a simple open path is ordered by its
oriented bond set. This also works on subintervals of the
given one, with the original groups held fixed.

Use one simple sheet at a time. Split the bounded number
of lifts at their seams first, with all fixed intertwiners
outside. On the tensor product use the orthogonal projector
$P$ given by probability Haar once per group of rows and
identity on unused rows. A tensor product $T$ of actual
transports on any subinterval has $TP=PT=P$. This retains
every invariant tensor, including the symmetric cubic
when present. We extend the [octet calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/raytensor.md)
as follows.

Select one bond of each pattern with disjoint conditional
charts of [the smoothing proof](smoothing.md), holding the
rest fixed. On the successful normalized laws, for
$\beta=\beta_{\rm bare}$,
$$
                \|(\mathbb E T)(1-P)\|\le1-c'_j/\beta .           \tag{1}
$$
Indeed each right logarithmic derivative of the tuple
of group products has entries
$\sigma_i\operatorname{Ad}(h_i)X$, with $\sigma_i$ its
signed occurrence and $h_i$ group elements. These
images generate the full direct sum of the simple Lie
algebra over the distinct nonempty rows. They project
onto each summand. On two summands the kernels of
the projections map to ideals, so a proper subdirect
algebra must be the graph of an automorphism.
Different supports preclude this. An opposite sign
on a common bond would require $-\operatorname{Ad}(h)$,
which reverses the bracket sign and cannot be an
automorphism. With identical signs and support
the two rows are in the same group already.
Induct on the summands. A final kernel zero would
give a surjection from the preceding direct sum
to one simple algebra. The images are commuting
ideals so only one can be nonzero, contradicting
the pair test. For multiple copies one can work
on the actual lifted edges in a common chart,
including all equivalent occurrences before this
argument. Diagram changes conjugate the entire
factor by its fixed frame action.

A vector killed by all derivatives is killed by
their brackets and hence fixed by the connected
groups. Compactness of all the $h_i$, the unit
sphere orthogonal to $P$ and the finite list of
patterns gives a positive lower bound on the sum
of squared derivative norms there. For a simple
algebra of dimension $d$ each component variance
in the uniform centered ball of radius
$\delta_j/\sqrt\beta$ is $\delta_j^2/((d+2)\beta)$
by radial integration. Use the product minorant
in the conditional charts, centered at their
group minima using left coordinates. The Taylor
remainder in two-norm is at most $C_k\delta_j^2/\beta$,
since the undisplaced transports are isometries.
The minimum expected square distance to a constant
is therefore at least $c'_j/\beta$ for unit vectors
orthogonal to $P$. This proves (1), also for
centerless groups. In the octet the denominator
is $10\beta$.

## Reduction to polynomially many short arguments

An interval is complete if it contains every pattern
of the part under consideration. In a part with at
least $\lceil y^9\rceil$ disjoint complete intervals
one may replace the full tensor by $P$, for error
$C_A M^{-A}$ in the first comparison of
[the interval proof](intervals.md), for every fixed
$A$. Use $\lceil y\rceil$ successive groups of
$\lceil y^{1+1/128}\rceil$ portions. Give each
portion a complete interval per pattern and choose
the corresponding bond there. Between choices
leave $400\lceil y^4\rceil$ unused complete intervals.
There are at most $3^k-1$ patterns, so the required
count is $O_k(y^{6+1/128})$. Remove enlargements
by $100\lceil y^4\rceil$ of the bounded number
of fixed fine slots and truncated physical stencils.
Each eliminates $O(y^4)$ candidate intervals.
The proof uses the displacement of layers on a
fixed lift. At a periodic cut work on parts of
span below half the period, identifying all actual
shared bonds before making independent choices.

On $1-P$ telescope a successful group using the
conditional means of portions in order. The all-mean
cost is bounded by
$\exp(-c'_j y^{1+1/128}/\beta)\le y^{-1/8}$.
For the first difference telescope over its chosen
bonds in order. In the two-copy formula of
[the smoothing proof](smoothing.md) one difference
of the tensor is bounded by $C_k$ times the coordinate
displacement. The other difference is an integrated
ket derivative. The second displacement moment
gives $C'_j/\beta$. Sum against the preceding
contractions (1) for cost $C'_j/c'_j$. The difference
and the product preserve the complement. On failure
keep the actual rotations, choosing one failure
among the probes. Restore the chart masses and
use the $H=\lceil y^4\rceil$ derivative and event
bound. The total per group is at most
$$
 y^{-1/8}+(C'_j/c'_j)y^{-1/16}
       +C'_j y^{1+1/128} e^{-S_y^{3/2}/2}\le y^{-1/32}.
$$
Only one probe per group is used in this product.
The resulting power pays every fixed power of
$M$ including the physical placements. On $P$
the tensor is already the identity of its range.

Otherwise divide into shortest complete prefixes
and the remainder. Set aside the last layer of
each complete prefix. Every open remainder now
has fewer patterns, giving at most
$(2\lceil y^9\rceil+2)^{3^k}$ pieces by induction.
On a single half-integer layer keep at most one
bond per path. On an integer layer repeat on the
remaining axes. To protect a polynomial list of
straight products, first reserve the transverse
layers containing them and the endpoints of
their axial intersections. Within an intervening
gap an axial protected line is either traversed
through the gap or absent on each monotone path,
after also cutting at the entrance and exit of
the path on that line. Retain traversals on this
line as straight products. This recursion in at
most four axes leaves polynomially many additional
arguments. Errors telescope with a fixed tensor
dimension per error, since all intervening
projections and rotations have norm at most one.
Keep their common matrix multiplications without
summing internal absolute coordinates at each cut.

## Borel polygons and the physical gap

An active ray is unpaired or in a nonidentical
match. For its rounded image $\Gamma$ at physical
scale $\rho$ multiply the input on each independent
physical argument by
$$
 1-\psi_\rho*1_{\{\operatorname{dist}(\cdot,\Gamma)\le3\rho/2\}},
$$
where $\psi_\rho$ is a nonnegative periodic smooth
bump of integral one supported in radius $\rho/4$.
The plateau contains the $\rho$ tube and derivatives
cost $C_l\rho^{-l}$ independently of the number of
turns. Same-anchor matched rays cancel and need
no tube. For a fixed nonaxial representative of
the graph with some point at distance greater than
$\rho/8$ from the active rays use a subinterval
of fixed length outside a smaller tube. Remove
neighborhoods of intersections and ends with the
other fixed representatives after collinear subdivision.
A surviving subinterval has $c a^{-1/4}$ distinct
transverse lines by [the graph estimate](graph.md).
It has a private stretch avoiding the polynomial
straight list. Average the whole representative
by [the first length](intervals.md). The remaining
fixed representatives stay within $\rho/4$ of the
active rays on the cutoff tail.

On each such fundamental variable project the Borel
test in Haar two-norm to the span of one and products
of at most $k'$ adjoint entries there, with $k'$
including the fixed lift multiplicities. This space
is finite dimensional and invariant under translations
on both sides and inversion. A fixed orthonormal
basis gives a bounded supremum-norm map on Borel
sections by integrating their entries. Indeed choose
one interior straight run as above free of all other
fixed observations and protected products. Each
additional monotone path meets its line in a single
interval on each lift. Split at the bounded number
of these endpoints, leaving a piece of length at
least $c a^{-3/4}$. After the long comparison on
that shared piece all the additional entries are
in the indicated span in the full observed variable.
Orthogonality makes the projection exact there,
including tests sensitive to the center. Use the
long comparison both before and after projection.
Only these fixed-dimensional projection bases need
be expanded. Apply the preceding tensor reduction
to the extra adjoint entries. All new short
arguments have the required gap from the physical
positions, with a smaller fixed margin. The retained
Borel arguments on the protected straight readings
were never differentiated.

## One mismatched scalar ray

Use $m_0=\lceil a^{-1/4}\rceil$ ticks here, and a
polynomial $D_*\ge\lceil y^6\rceil$ covering the
private stretches. Fix the other independent ray
positions. If the matched product is not the
identity at a common anchor, one adjoint has a
private interval except on a set of common sites
of fine volume at most
$$
                          C(1+y)^C a^{9/4}.                        \tag{2}
$$
Here fine volume assigns $a^4$ per site.
For detail, exclude displacements with fewer than
two components larger than $100a m_0 D_*$.
They cost $C(a m_0 D_*)^3$. Take a large axis
for the runs and another for separation of the
middle lines. On each tick between $m_0/4$ and
$3m_0/4$, the three transverse positions are
affine in the common endpoint, with coefficients
$k/m_0$ or $(k-1)/m_0$ up to rounding. A given
parallel run of a fixed other ray or polygon
therefore excludes volume $C(a(1+D_*))^3$ per
tick, with at most $C m_0^2$ pairs. This costs
$C(1+y)^C a^{5/2}$. Even after choosing the
site, only polynomially many distinct middle
lines can be obstructed by the other straight
families and local stencils. For the second ray
of the **same** pair the equal tick cannot
obstruct the run: the two points are separated
by a fixed positive fraction of the distance
between the two anchors, while the individual
step lengths tend to zero. For unequal ticks
$k,k'$ the affine coefficients in the three
transverse differences have modulus
$|k-k'|/m_0$. The excluded volume for fixed $k$
sums to at most
$$
 C(a m_0(1+D_*))^3
 \sum_{\substack{l\in\mathbb Z\setminus\{0\}\\\mathrm{tick\ offsets}}}
                      |l|^{-3}
 \le 3C(a m_0(1+D_*))^3 .
$$
To prevent a private interval at least half the
middle ticks must be obstructed eventually.
Average this bound over the ticks and multiply
by two, proving (2) as in
[the common-site test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_local_ward_count_dec28.md).
For a grid partner of unit counting two-norm
the cost is at most $C(1+y)^C a^{9/8}$ by
Schwarz on the same site. For the other bounded
columns the volume estimate itself suffices.
The estimate uses a common lift for both anchors,
with actual transitions on passage to a chart.
