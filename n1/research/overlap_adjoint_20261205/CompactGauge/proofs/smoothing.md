# Long products with the entire auxiliary output retained

## Conditional charts

Use a single simple copy in a chart of [the sector sum](sectors.md),
retaining every other copy. In a long first-level ordered
product choose bonds with separation $d_j$ greater than twice
the largest first-step inspection diameter at $j=J_N$,
including the potential alternatives and the following
neighborhoods. Hold the complementary fine links, the first
auxiliary field, later fields and reference instructions
fixed. Call this collection $D$. Omit data recomputed from
a selected bond. The gauge part of $d\mu$ is conditionally
a product on these bonds wherever its marginal has positive
mass. Indeed each face, each likelihood and each choice
probability sees at most one such bond. The occupied state
remains inside the integral.

Use the first staple $V_1$ as origin for a selected bond
$V_e=\exp(v)V_1$ in the faithful metric, trivializing the
local correction. Test at $V_e=V_1$ all six staples, the
plaquettes in the enlarged determining sets and each
possible discrepancy from the predictor, with small chord
threshold $\delta_j$. These tests depend on $D$ alone.
Also restrict $|v|\le r_j$. First choose $r_j$ sufficiently
small, then $\delta_j$ smaller at the fixed geometry.
Sorting gives $C'_j\delta_j$ errors in a lifted axial
chart at the center. The smooth minimizing predictor,
the tag choices there and the positive collar stay on
their regular branches throughout the ball by
[the local inputs](history.md). In particular the good
choice likelihood is constant. If a restriction fails
there is a flag or actual first noise event in the
enlargement. Indeed without flags replacing the bond by
the first staple changes nearby plaquettes and predictors
by at most $C'_j t_N$, so one may use noise threshold
$\delta_j/3$ after delay.

Normalize the successful conditional law on this ball,
keeping its mass as an outside factor. For
$\beta=\beta_{\rm bare}$, $d$ now the dimension of this
simple copy, its Lebesgue density $p$ satisfies

$$
\begin{aligned}
 c'_j\beta\,1&\le(-\log p)''\le C'_j\beta\,1,\qquad
 |v_*|<r_j/2,\\
 p&\le C'_j\beta^{d/2},\qquad
 p\ge c'_j\beta^{d/2}\quad (|v-v_*|\le c'_j/\sqrt\beta).
\end{aligned}
$$

The six Wilson Hessians divided by $\beta$ are identity
at zero discrepancy. The collar and coordinate density
have bounded derivatives here. In each additional
squared-chord likelihood the first derivative squared
is positive semidefinite and the other Hessian term
is bounded by $C'_j\beta(\delta_j+r_j)$. The gradient
at zero costs $C'_j(1+\beta\delta_j)$. This proves the
curvature bounds and existence of the interior minimizer
$v_*$. Normalize by Gaussian comparison on the concentric
ball at that minimum. The conclusion uses
$\beta_N=\beta+2l\kappa$ and the chosen positive noise
stiffness. Include $d_j$, chart inverse radii and the
finite derivative bounds in the delayed lists.

## Two estimates on a convolution

Insert arbitrary fixed multipliers and inverses between
$n$ such independent group steps. Translations and inversion
preserve the bounds in Haar coordinates. For a Haar-mean-zero
Borel test $f$ of norm at most one with values in the dual
output Hilbert space, let $f_n(u)$ be its average on the
product followed by $u$. The mean remains zero and

$$
\begin{aligned}
 \|f_n\|_\infty&\le C'_j\beta^{d/4}e^{-c'_j(n-1)/\beta},\\
 \|f_n(u)-f_n(u')\|&\le C'_j\sqrt{\beta/n}\,
           \operatorname{dist}(u,u')+C'_j e^{-c'_j n}.
\end{aligned}
$$

For the first use the translation variance proof in
[the long-segment calculation](paths.md) on the connected
simple copy. Specifically the ball of radius
$g=c'_j/\sqrt\beta$ in the density lower bound gives
a lower bound $c'_j$ times the ball average of squared
translation differences at radius $g/2$ for the decrease
in squared two-norm. Intersect two translated balls to
obtain this average. Any translation by distance $g/4$
is bounded by the same average times a fixed constant
by splitting it into two displacements through an
intermediate point of the ball. Every translation is
a product of at most $C/g$ such translations by compact
connectedness. Telescope and integrate to obtain the
decrease $c'_j\beta^{-1}$ on the mean-zero space. Start
the density convolution with two-norm at most
$C'_j\beta^{d/4}$ and pair against the bounded test.

For the second split off a translated normalized square
bump of radius $c'_j/\sqrt\beta$ with probability
$\zeta_j>0$ in each factor. Its squared log-gradient
integral is at most $C'_j\beta$, by differentiating the
square and scaling coordinates. The number of such
factors is at least $\zeta_j n/2$ except with probability
$C'_j e^{-c'_j n}$ by exponential Markov. Fix a successful
choice. A right variation $u\exp(vX)$ of unit speed
can be absorbed at any selected bump factor by right
translation with generator $\operatorname{Ad}_{\rm suffix}X$
including $u$. Differentiate that translated density in
one-norm. Its negative logarithmic derivative has conditional
mean zero given the later factors and second moment
at most $C'_j\beta$. These scalar scores for distinct
positions are orthogonal, since the later one is measurable
on the suffix. Average the derivative identities before
Schwarz. This gives $C'_j\sqrt{\beta/n}$. Integrate the
derivative along a geodesic and pay the excluded choices
only once. The argument uses no derivative of the Borel test.

## One differentiated bond per segment

Choose $M=\lceil C'_1\beta\log\beta\rceil$ selected bonds
on a segment, with $C'_1$ chosen at the incoming index.
First take successful restrictions throughout. Telescope
$f$ by averaging the factors in order. For the $i$th
difference $f_{i-1}(g_i u_i)-f_i(u_i)$ against the ket,
use half the integrated product of the two differences
of test and ket on copies $v,v'$. Integrate the latter
derivative at $w=v+l z$ with $z=v'-v$, $0\le l\le1$.
The transformation has Jacobian one. Strong convexity gives

$$
 p(w-lz)p(w+(1-l)z)\le
 p(w)p(w+(1-2l)z)e^{-c'_j\beta l(1-l)|z|^2}.
$$

Keep the original two ball restrictions. After removing
$p(w)$, the remaining integral weighted by $|z|^h$ is at
most $C'_j\beta^{-h/2}$ for $h=1,2$. On $1/4\le l\le3/4$
use the density supremum and the Gaussian integral. On
the two outer quarters change to $w'=w+(1-2l)z$ with
Jacobian cost $2^d$. At $r=|w'-w|$ integrate the upper
bound $C'_j r^h\min(1,1/(\beta r^2))$ against $p(w')$.
This estimate is uniform up to the chart boundary.

Thus the first difference costs $C'_j\beta^{-1/2}$ times
one chart derivative, and for $i\ge2$ the second convolution
inequality gives the cost

$$
 C'_j\left((\beta(i-1))^{-1/2}
                +\beta^{-1/2} e^{-c'_j(i-1)}\right).
$$

Sum over positions and directions to get
$C'_j(1+\sqrt{\log\beta})$. At every fixed choice of
earlier variables these coefficient tests have zero Haar
mean in the remaining suffix. Indeed they are integrals
of differences of translations of a Haar-centered test
with kernels independent of that suffix. This permits
iteration with the differentiated ket, without derivatives
on a later coefficient. Bound the final average by the
first convolution inequality.

Take $b'$ segments separated by $30H$ and at that distance
from $I$ in either range of [the bond estimate](bonds.md)
with $m+b'$ in the indicated count range. Split each
segment into success and failure. Hold failed factors as
part of the product. Restore all chart masses before
estimating derivatives on the actual history. At each
failed segment choose at most one event from $C'_j M$
possible probes, dropping the remaining tests for the
absolute estimate. The segment neighborhoods still obey
the required separation. The total price per segment,
including the case with no derivative, is at most

$$
 C'_j\beta^{d/4}e^{-c'_j(M-1)/\beta}
 +C'_j(1+\sqrt{\log\beta})y^{-1/16}
 +C'_j M e^{-c'_j S_y^2}\le y^{-1/32}.
$$

Here $c'_j$ in the exponential can be decreased and
$C'_1$ increased before delay. With the vector measure
$d\rho_{I,s}=T_{I,s}\,d\mu/\mathcal Z_{\rm ref}$ and the
whole traversed product $W$, duality now gives

$$
 \|(W,D)_*\rho_{I,s}-dg\otimes D_*\rho_{I,s}\|_{\rm TV}
 \le 2K_s'[C(1+m)^{13/100}y^{2\epsilon}]^m y^{-b'/32}.
$$

Subtract the group mean of a unit test and divide by two.
Here $dg$ is probability Haar in the prescribed connected
factor and frame. The estimate retains arbitrary functions
of $D$, including every unselected bond. It applies with
a whole product observed repeatedly by viewing it once
as an argument. It does not declare two uses independent.

## Lengths used below

In fixed lifts of length at most one circuit take

$$
 h_*=\lceil y(\log y)^{3/2}\rceil .
$$

For $m=0$ any $b'\le C(1+\log y)^{1/5}$ fits a straight
private interval of length $h_*$ in the second range.
Indeed the used length is at most
$C b'(M d_j+100\sqrt y)$ and the index constants including
their fixed products are below $(1+\log\log y)^{1/10}$
by delay. The same proof applies to a subinterval of
a longer private run and to any chosen number of copies
of the link product. In particular for an error $y^{-A}$
use $b'\ge32(A+1)$ in this range. On $r$ disjoint products
the cost is at most $2r K'_s y^{-A}$ by replacing them
successively and projecting.

For $1\le m\le a^{-1/10^6}$ use instead
$b'=\lceil400m\log(1/a)/\log y\rceil$ in the first range.
The needed length is at most
$C b'(M d_j+300 a^{-1/100})<a^{-1/50}$ eventually.
On a coordinate-monotone part of a lifted path use at
most four times the separation length, by maximum distance.
A single occurrence in a simple adjoint has zero Haar mean,
so this gives $2y^{-b'/32}\le a^{8m}$. A simple adjoint
transport through a diagram or an inverse has the same
zero mean. The spin signs remain fixed outside the Haar
draw.
