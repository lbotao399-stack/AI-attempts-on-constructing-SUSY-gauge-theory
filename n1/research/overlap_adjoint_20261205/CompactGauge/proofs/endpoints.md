# Transported elementary fields in composite tests

## Six runs and the test ball

Use $a=1/(32\cdot3^j)$, $b=3^j$, $N=32\cdot3^{2j}$,
$\alpha=\log(1/a)$, $g_0^{-2}=K\alpha$ on each block with fixed
positive $K$, $\alpha^{-1/8}\le m\le1$. The lower end reaches
vanishing lattice mass with diverging physical mass. Use the original
[probability and orientation](finite.md) at every step. Take positive
physical grid edges of length $ab=1/32$, and arbitrary bounded Borel
readings $h$ on a finite list, sharing reversed, repeated and
subdivided products. Use a compact lift with its spin signs, retaining
the component frames of [paths.md](paths.md) on the entire lift.

For coordinates $(x,y,z,t)$ relative to the lower cell corner in
fine units put $P=\lceil\alpha^{14}\rceil$. Run to the site in
directions $2,3,1,4,1,4$ with lengths

$$
 y,\quad z,\quad(x-P)_+,\quad(t-P)_+,\quad
                         \min(x,P),\quad\min(t,P).
$$

Write $R_v$ for the adjoint matrix transporting back to the corner,
with the spin transition for an odd row. This grid specifies inserted
tests. The [descending mean](block.md) is still used for blocking.
Take the elementary fields

$$
 a^{3/2}R_v(D_m\lambda)_v,\qquad a^{5/2}R_v\lambda_v,\qquad
 a^2 R_v Y_p(v),\qquad Y_p=F_p/g_0
$$

in both chiralities and all six planes. Sum independent positions
against compact joint smooth $\Phi$, with [the whole equation
correction](spectral.md). For $n$ positions, $k$ equations,
$Q$ other gluino slots, total stencil order $H$, and $r$ marked
breakings a sufficient ball throughout the elementary and product
estimates is

$$
 \|\Phi\|_{C^M}\le1,\qquad M=128(n+k+Q+H+3r+1)^2,\qquad
 \|h\|_\infty\le1 .
$$

Use a fixed enlarged compact for jets. Any fixed number of additional
test derivatives can be included by increasing $H$ by that number.
To pass bounds for separate smooth factors to this ball, extend by
cutoffs and Fourier expand as in [spectral.md](spectral.md).
If the total derivative cost before expansion is $s$, frequencies
in shell $J$ cost at most $C(1+J)^{4n-1+s-M}$. In particular the
bound covers $s\le 16(n+k+Q+H+3r+1)$ and a doubled list for
second moments. Fixed cell indicators are kept on the same arguments.

## One local polynomial

For every undivided word after equation hits, the ordered covariance
at positive mass is $-D_m^{-1}C^{-1}$. For contact kernels put
$Q'=D_m^{[\lceil\alpha^2\rceil]}$ and use

$$
 U=-(Q')^*\sum_{\substack{0\le l<\lceil\alpha^3\rceil\\
                          \mathrm{geometric\ series}}}
                 (1-Q'(Q')^*)^l C^{-1},\qquad K=(U-U^T)/2 .
$$

Its endpoints and links lie within $C\alpha^5$ of the anchor. The
tail of the inverse series costs $m^{-2}e^{-m^2\lceil\alpha^3\rceil}$,
and telescoping the finitely many factors costs
$C\alpha^6 e^{-c\alpha^2}$. Antisymmetrization preserves the error.
At fixed order all physical powers and site sums cost $e^{C\alpha}$.
Thus in estimates we may also replace residual contractions by $K$
with error smaller than any power of $a$. For a fixed number of
ordered link derivatives, the binomial expansion of the sign has
a polynomial in its degree times a geometric tail. All touched
links and both endpoints lie in a ball of twice the degree plus one
about any mark. Summing the entries costs another fixed polynomial.
Consequently a marked kernel has a summable exponential envelope in
the diameter with the first mark fixed. These bounds include contact
derivatives. Apply the [margin estimates](gluing.md) and
[central estimates](neutral.md) for any additional log factors.
All substitutions for bounds follow exact equation hits on the
physical integral. The generating polynomial, before any conditional
division, uses the signed minors also at singular fields.

## Placement of semisimple endpoints

In local component frames the simple adjoint transport splits into
blocks. A Haar interval has first moment zero on each such block
and for a single simple ideal of dimension $d_i$ its second moment
is

$$
 \int \operatorname{Ad}(u)_{jk}\operatorname{Ad}(u)_{ln}\,du
       =\delta_{jl}\delta_{kn}/d_i .
$$

These are orthonormal metric components. Indeed averaging is
orthogonal projection to the invariants, spanned in the tensor
square by the metric by simplicity of the complexified ideal.
Between distinct factors it is zero. Restore the component action
at the corner. In particular two occurrences with the same path
are projected together.

Consider $l$ semisimple endpoints of weight $a^2$ with one transport
each. Allow finitely many extra fixed paths of length $O(b)$,
grid observations and local factors in balls of radius $C\alpha^6$
of polynomial joint moments. A private interval of at least
$\lceil\alpha^{11}\rceil+2$ bonds kills a single occurrence to
negligible error by [neutral.md](neutral.md). Put
$A=\lceil\alpha^{12}\rceil$. Unless within $2A$ of another
endpoint's path, a fixed path or a grid line, the last $A$ bonds
contain a private run of length at least $A/6$ before removing
the local balls. The start is on the grid. A fixed number of
balls can be avoided in the remaining length.

Draw an arrow to a witness path or fixed sink. For $c$ directed
cycles on altogether $v$ vertices, each cycle has at least two
vertices. By coordinate monotonicity an endpoint coordinate is
no larger than its successor's coordinate plus $2A$. Thus a cycle
lies within $2lA$ of its first site. Choose that site in $O(b^4)$
ways and the others at polynomial cost in $\alpha$. Every remaining
incoming endpoint has at most $C b(1+A)^4$ positions. The total
including the weights is at most

$$
 C\alpha^D b^{4c+l-v-2l}
       = C\alpha^D b^{-(l-v)-2(v-2c)} .
$$

Here $D$ can change with the fixed order. This covers all placements
by finitely many graphs. Only unions of two-cycles can survive.

For leading pairs in the absence of extra paths exclude anchors
within $10(l+1)P$ of a cell face, or whose two transverse $y,z$
coordinates together are within that distance of another pair's
or a grid pair. These exclusions lose a free lattice power.
Both last runs have length $P$. If the two transverse labels
differ, their final lines are disjoint. If $x$ differs the last
time run of the larger $x$ is beyond the other path. At equal $x$
and different $t$ the last $x$ runs are at distinct positive
times separate from the early $x$ runs at time zero. Each supplies
a private segment after avoiding the local balls. Thus only exact
coincidence survives. Project its pair together on a common last
time interval. All other earlier factors cancel in the second
moment. The leading assignment is unique on these placements.
Restore the exclusions after the projection. Grid products are
now evaluated on their own private intervals by the same rule.
The full joint law is the component graph of paths.md.

## What remains on the grid

For two semisimple curvature endpoints the remaining scalar in
a given simple block is $Y_p\cdot Y_q/d_i$. Its $a^4$ sums against
smooth tests converge to $\kappa\delta_{pq}$ times the integral.
For a block carried to different copies by component transport,
apply the good-box Gaussian argument of [planes.md](planes.md)
to **each** copy simultaneously in the box frames. The comparison
applies to each coordinate subset, since the Gaussian color laws
are identical and independent and the tree fixing includes its
root rotation. Equivalently bound the maximum of the absolute
empirical errors over the finite permutations. Moving to a common
component frame permutes these copies constantly on each box,
and inner rotations preserve dots. Boxes near cell faces cost
$O(\alpha a L)$ in the weighted sum. On the good event each
absolute sum is bounded by the energy. On its complement a fixed
power of $\alpha$ times its probability vanishes. Hence products
of the sums converge by telescoping in every fixed moment. This
argument applies to fixed translates of a finite collection of
local clovers as well, with the corresponding Fourier phases
in the Gaussian curl covariance. For fixed short returns use
flat transport in a tree frame up to a vanishing error. On a
good box this follows by the tree angle bound. The omitted
fixed layers use the same face tilt with bounded extra multiplicity.
In the periodic symbol the clover rows then have entries
$\cos(t_\mu/2)\cos(t_\nu/2)$ times the curl projection, with one
such factor per row.

In the central part $R_v$ is just the component transport.
For every compactly supported elementary curvature use instead
[the Maxwell covariance](neutral.md) in the common frame with
the indicated corner rotations. Its smooth smeared products have
bounded moments at every fixed order. At fixed local placements
one can first sum these central smears by Hölder, with the other
local factors and paths held at their actual values. For products
with terminal observations or a Haar replacement depending on
the central links, expand the smears before replacing a long interval,
avoiding every local insertion. The full expansion costs a fixed
power of $1/a$ against the smaller-than-every-power error.
Equivalently for simple projections one can rotate the simple
variables alone. The component and central cochains are held
fixed and the simple conditional law has [its own estimate](gluing.md)
and the same product contraction. Indeed in a fixed twist the
conditional factors vary only on the simple coordinates, and
the rough witnesses and local trace estimates used in the long
interval proof hold there separately. At the final terminal
projection multiply the lifted independent Haar variables and
push down to the physical cosets. There is no product of independent
component averages in a common cell.

Thus the elementary mixed equation hits identify their sites with
$-C^{-1}$ in field order and cancel identical paths. Unmatched
ordinary slots occur in pairs on the local covariance range,
costing $C\alpha^D a$ per pair by $a^5$ and a single free site.
Their transports can be held as additional fixed paths. All
remaining curvature moments are the sum over pairings with the
white coefficient $\kappa$ on each simple copy and the exact-form
covariance on the center. The two types have zero cross covariance.
For the central result after the simple empirical replacements
use the uniform conditional central estimates or telescope in
the original probability by Hölder. This proves the asserted
limits and bounds with terminal readings. No property of a
central direction is inferred from vanishing of a simple Haar
average.

