# Compact link observations on the central current series

## Conditioning on the measured edges

Take the same physical side, cap, masses, tests and counterterms
as in [the path and cycle proof](free_graph.md). At a fixed
period put $\alpha=1+\log n$. Use any finite collection of
paths with total length at most $C_{D_0} n(1+\alpha^9)$, and
allow $k$ additional stencils of boundedly many straight
runs each of length at most $C n$. This includes the entire
measured grid down to physical width $\alpha^{-3}$ up to
a fixed factor. The grid has at most $C_{D_0}\alpha^{12}$
links there, each of fine length at most $C n\alpha^{-3}$
at its finest rounding. Coarser aligned graphs are functions
of this one. A fixed positive resolution and a finite list
of physical polygons are covered too. For a sum of observation
stencils expand the positions before applying this estimate,
paying the sum of their absolute smearing weights.
Keep arbitrary bounded Borel multipliers on the **joint**
links so obtained. Repeated links are read once.

Use the zero sheet in [the harmonic decomposition](toral.md).
For $[C_T]=0$ remove the fixed correction by translation
also in the observations. In the Gaussian comparison let
$\xi$ be standard real normal on **all** link coordinates.
Let $L$ be the scalar link Laplacian in the flat bundle
with eigenvalue $K(p)$, replaced by one on its kernel.
Set
$$
 A=L^{-1/2}\xi,\qquad T=d_1 L^{-1/2},\qquad
 Y=T\xi,\qquad TT^*=P .
$$
For the links use $g_0 A$ modulo the period lattice plus an
independent Haar draw on the flat kernel, translating back
by the given correction. This gives exactly the required
conditional probability on every fiber, since $d_1 A=Y$.
No inverse on gauge gradients occurs. Include the full
vertex frames separately.

Let $R$ here restrict to the $m_W$ distinct real observed
link coordinates, $B_W=R L^{-1/2}$. Then
$B_W B_W^*\ge1/16$, by $L\le16$. For
$H=T B_W^*(B_W B_W^*)^{-1/2}$ condition on the standard
Gaussian $z=(B_W B_W^*)^{-1/2}B_W\xi$.
By orthogonal decomposition the conditional mean of $Y$
is $Hz$, and its conditional covariance is $P-HH^*$.
This is a stronger observation than the group products
and poses no regularity requirement on their multipliers.

For any one of the bounded local maps $M$ from curvature to
spin, with the physical profiles and fixed offsets, one has
$$
 \begin{aligned}
 \|H\|&\le1,\qquad
 \|S M H\|_{\rm HS}^2+\|S^* M H\|_{\rm HS}^2
   \le C_{D_0}a^2(1+\log n)m_W,\\
 \|H^* f\|^2&\le C_{D_0} a^2 m_W
            \qquad (|f(x)|\le C_B a^2).
 \end{aligned}                                                     \tag{1}
$$
The first bound is the projection formula. To see the others
before the last matrix of norm at most four, the columns of
$d_1 L^{-1} R^*$ decay in lattice units as
$C(1+\operatorname{dist})^{-3}$ by the frequency proof
of [the edge estimates](free.md). Here distance is the shortest
lifted distance. The entries of $S$ and its adjoint cost
$C a(1+\operatorname{dist})^{-3}$. Two such powers convolve
to at most $C(1+\operatorname{dist})^{-2}$. At distance $u$
take the two half-balls with one reciprocal cube bounded by
$C/(1+u)^3$ and the other summing to $C(1+u)$. On the
complement sum the shell of size $u$ and then the larger
dyadic shells with cost $C/(1+u)^2$ in total. The squared
result sums logarithmically. For the linear profile the
column absolute sum is at most $C n$, so its pairing costs
$C n a^2$. This proves (1) including all wire overlaps.

## The conditional series

In a fixed conditional moment compute the same paths and
cycles with covariance $P-HH^*$ and extra endpoints $Hz$.
For comparison use the unconditioned current series times
the complete Gaussian graph law. Put
$$
 \epsilon_W=C_{D_0} a\sqrt{(1+\log n)m_W},\qquad
 \epsilon_W^2\le C'_{D_0}a(1+\alpha^{10}+k\alpha).
$$
The following bounds are for the sums of coefficient norms
after multiplication by any test of the links of supremum one.

* An open path with one new end and a spin edge costs
  $C_B^v\epsilon_W\sqrt p$ times the other endpoint norm
  in Gaussian $L^p(z)$, $p\ge2$. This is (1) on the first
  spin edge and the operator bound on the remaining path.
  With only a curvature smear use the last estimate in (1).
  A replacement $-HH^*$ in an existing path has one such
  factor in norm without $\sqrt p$. These estimates also
  allow equation endpoints by the qualification below.
* In a cycle with at least two spin edges and a replaced
  curvature, cut at that replacement. On the two adjacent
  spin edges take Hilbert–Schmidt bounds in (1), all others
  in operator norm. Thus the trace costs at most
  $C_B^v\epsilon_W^2$. A path with two $Hz$ ends gives
  $z^T U z$, where $U$ has operator norm at most $C_B^v$
  and Hilbert–Schmidt norm at most $C_B^v\epsilon_W$.
  With at least two spin edges its trace has the same bound
  as the cut cycle.
* With exactly one spin edge between two current vertices
  the trace of $U$ need not be small by that argument.
  Its **negative** occurs with the identical ordering and
  multiplicity from the replacement $-HH^*$ in the two-edge
  cycle. Together they give $z^T U z-\operatorname{tr}U$.
  The numerical Taylor counterterm is identical in the
  conditional and reference expansions. The cancellation
  is made before taking absolute values.

For an equation or an end with a prescribed delta at an
adjacent vertex the spin edge may be replaced by identity.
At a current hit this leaves $H^* f$ with the profile of
that end times the current profile. At fixed bounded physical
profiles this is the second line of (1). For arbitrary
two-norm data instead use $\|H^* f\|\le\|f\|$. This bounded
end contributes to the uniform estimate without a vanishing
error. It need not decorrelate from the observed links.
There are at most two ends on a path. A path between two
new curvature ends with no ordinary endpoint always contains
a genuine spin edge. A memory of an equation contact never
replaces that internal spin edge.

For the quadratic term use real and imaginary symmetric
parts. A real eigenvalue $u$ contributes
$-tu-\log(1-2tu)/2$ to the log moment generating function
of the centered variable. For $|t|\le1/(4\|U\|)$ their sum
is bounded by $C t^2\|U\|_{\rm HS}^2$. Applying the exponential
bound at the lesser of this endpoint and the quadratic
optimum and integrating the resulting two tails proves
$$
 \|z^T U z-\operatorname{tr}U\|_p
 \le C(\sqrt p\,\|U\|_{\rm HS}+p\|U\|).
$$
For the difference one can use $C p\|U\|_{\rm HS}$ on one
distinguished path, since operator norm is at most that norm.

Here are details of summation. The connected sums are
exponentiated with their original signs in the commuting
even algebra of tagged words. Paths and cycles give the
exponential because their vertex sets are disjoint, the
positions are labeled and each unused ordering contributes
the same value after moving the tags. Thus the cancellation
for the two-edge component occurs **inside** that exponent.
Absolute weighted coefficient norms are submultiplicative.
With total bivalent radius $r$ the quadratic part in $z$
has centered $p$-norm bounded by $C_B r^2(p+\sqrt p\,\epsilon_W)$,
after summing lengths, by the factorial count of
[the cycle proof](free_graph.md). The scalar change costs
$C_{B,R}(1+\epsilon_W^2)$. The linear part costs at most
$C_{B,R}(1+\epsilon_W)\sqrt p$. For the latter two
bounds $R$ includes the fixed elementary budgets.
The same estimates apply with an absolute coefficient
sum **inside** the $p$-norm by the triangle inequality.
For $r$ sufficiently small the exponential of twice
the resulting random norm has mean at most
$$
 C_{B,R}\exp[C_{B,R}\epsilon_W^2].
$$
Indeed the $l$-th exponential term is bounded by
$(c l+C(1+\epsilon_W)\sqrt l)^l/l!$ with $2ec<1$
after decreasing $r$. Use the two terms separately
with a factor $2^l$, and
$l^{l/2}/l!\le e^{l/2}/\sqrt{l!}$ followed by Schwarz
with weights $2^{-l}$. The finitely many spin-origin
slots obey the same estimate by keeping them as extra
distinguished ends. This takes a smaller fixed radius
and a factor depending on the fixed period when there
are such slots.

For the difference, telescope the exponential once
and apply Schwarz, using the smaller Hilbert–Schmidt
bound on the distinguished path. With the bounded
physical profiles this gives
$$
 C_{B,R}(\epsilon_W+\epsilon_W^2)\exp[C_{B,R}\epsilon_W^2].
                                                                    \tag{2}
$$
The same bound applies when the only unbounded-profile
ends must meet a spin line first. For unrestricted equation
data keep the exact conditional expression with its bounded
cost. A fixed two-norm limit of those data can be handled
by approximation, since a distinguished endpoint difference
costs its two-norm uniformly. Thus (2) never asserts that
each possible cutoff-dependent test becomes independent.
For the gauge stencil exponential of sum of radii $R_g$,
the term with $k$ stencils has absolute position and label
weight at most $(C_B R_g)^k/k!$. By (1)–(2), for large $n$
at each fixed period, the factor depending on $k$ is
bounded by $e^k$ times a polynomial in $1+k$, and the
error after summing is at most $C_{B,R,R_g,D_0}a^{1/3}$.
The leading bound at $r_A=r$ has no period factor after
the onset. This proves variation on the actual link arguments,
including arbitrary joint bounded tests.

## Returning to the original density at every degree

A fixed-degree polynomial comparison alone cannot be summed
at a fixed positive radius. We give the estimates for the
entire series on the specified line $g_0=\exp[-\log^2(1/a)]$.
In comparing on a zero sheet keep the Gaussian link map
with **the original $g_0$** in every observed link. Only
the density ratio, and if needed the clover in a current,
are expanded. In particular no derivative of a Borel
multiplier occurs.

In the Gaussian integral the factor on a face of coordinate
$Y_p$ at expansion parameter $t$ is
$$
 \frac{w(\exp(tY_p))}{w(1)}
  \exp\left[\frac{|Y_p|^2}{2}
       -\frac{2}{t^2}\{l-\operatorname{Re}
                          \operatorname{tr} L(\exp(tY_p))\}\right].
                                                                    \tag{3}
$$
The value at zero is one. In these units the quadratic
term cancels, because the kinetic metric is minus twice
the real trace. For a clover use the actual projected
skew difference divided by $8t$, summed over its four
faces. Its constant term is the linear average already
used. Keep the individual pair subtractions and the
numerical cycle terms of [the original prescription](free_graph.md)
fixed. They depend on geometry and mass, not $t$.
The simple factor law is not varied either.

On $\|\xi\|\le g_0^{-1/5}$ and $0\le t\le g_0$ the logarithm
of the complete product in (3) is bounded in modulus by
$C t^2(\|\xi\|^4+\|\xi\|^2)$ by Taylor expansion, inversion
and $\|T\|\le1$. The following two estimates hold with a
finite constant $C$ enlarged a fixed number of times.
For the first, take the absolute sum of numerical coefficients
in monomials in the entries of $Y$. An exponent $j$ refers
to the coefficient of $t^j$.

1. For $j\ge1$ the product has degree at most $4j$ in $Y$
   and coefficient sum at most
   $[C(1+n)^C(1+j)^C]^j$. An altered current factor at
   order $l'>0$ has one spin slot and at most $l'+1$
   curvature coordinates at the specified offsets, with
   coefficient cost at most $C^{1+l'}$. At order $j$ there
   are at most $j$ such alterations.
2. For the Taylor remainder at order $J-1$ use the same
   bound with $j=J$, multiplied by $g_0^J(1+\|\xi\|)^{C J}$
   and a crude bound on the remaining insertion. The
   assertion concerns the real segment, without analytic
   continuation of the compact bump.

Here are details. If $u>0$, the circle of radius $u/2$
about $u$ gives the derivative bound
$j!(2/u)^j e^{-c/u}$ for $\exp(-1/u)$, hence
$C^{j+1}(j!)^2$. On the compact group a chord-square
argument changes by at most $C|z|\|Y_p\|$ on a complex
line with $|z|\|Y_p\|\le c$. The real trace is continued
by the half sum of the representation and its inverse.
Using the preceding circle with the margin to the cutoff
gives the same bound times $\|Y_p\|^j$ for the shifted bump,
also after convolution and at the flat endpoint by smoothness.
For the Wilson exponent use the series beginning with the
fourth power before dividing by $t^2$. A positive derivative
of order $l'$ divided by its factorial costs at most
$C^{l'+1}(1+|Y_p|)^{l'+2}$. The skew exponential divided by
$t$ has the corresponding bound with exponent $l'+1$.
An order-$j$ derivative distributes at most $j$ positive
orders among at most $6n^4$ faces and among the selected
vertices. Values of undifferentiated bumps divided by their
identity value are at most one. The undifferentiated
exponential costs at most a fixed constant on this ball.
For the coefficient sum of homogeneous polynomials use
polarization in the fixed real color space, costing at
most $C^j j^j$. Counting ordered derivatives and active
faces by $(C(1+n)^4(1+j))^{Cj}$ gives the two bounds.

At order $j>0$, after expanding only these factors, treat
each extra $Y$ and each altered spin as an additional
distinguished linear end. Each has unit counting norm up
to a fixed color constant. Fix its position before applying
the conditional estimate. Give the at most $Cj$ extra
labels radii $1/(1+Cj)$ each and then extract them, at cost
$(1+Cj)^{Cj}$. A selected nonlinear vertex no longer
participates in another cycle subtraction. The unchanged
vertices have exactly the previous disjoint collection rule.
For choosing $l'$ distinct altered labels use their summed
radii to the $l'$-th power divided by $l'!$. Their site
sums cost at most $n^{4l'}$ times fixed stencil factors.
The new ends may require the bounded, nondecoupled version
of the conditional estimate. After summing
over the gauge budgets too, the full absolute integrated
coefficient of order $j$ costs at most
$$
 C_{B,D_0,R,R_g}\,[C(1+n)^C(1+j)^C]^j .
                                                                    \tag{4}
$$
For curvature labels with elementary smears the same
expansion works. For raw central spin contacts, noise
and equations first use the polynomial contact formulas.
They introduce no $t$ derivatives. Component projections
are norm contractions in the invariant Euclidean frames.

We specify the crude bound for taking the remainder, cutting
the Gaussian integrals and discarding other sheets. For a
fixed value of $Y$ integrate the spin polynomial, keeping
any omitted spin slots explicitly. Each current is now a
linear spin row of norm at most $C_B\|Y\|$ since
$|\sin u|\le |u|$ and the clover has fixed overlap. Connected
spin paths have these or the fixed elementary ends. The
bilinear vertex between two consecutive lines is a bounded
multiplier. On a spin cycle one can pay the dimension
$4r n^4$ times the product of operator norms rather than a
trace-ideal estimate. The resulting length sum converges
for small radius by the same counting. The numerical
subtractions have at most eight vertices and finitely many
jets. Bounding their finite position sums by the number of
terms times maximum entry costs a fixed power of $1+n$.
The full absolute sum is therefore bounded by
$$
 \exp\{C(1+n)^{C_0}+\epsilon\|Y\|^2\},
                                                                    \tag{5}
$$
with some fixed $C_0$ and $\epsilon>0$ as small as desired
by decreasing the bivalent radius, using Young's inequality
on the linear terms. The same estimate holds with distinguished
spin ends extracted at the cost above. Use the local spin
operator bound, so the radius does not shrink with growing
period. The fixed number of omitted spin slots can be paid
by a polynomial, included in (5). In these estimates $r$
in $4r n^4$ is the torus rank.

Choose $\epsilon$ below one quarter of the smaller of the
compact quadratic bound of [the sheets](toral.md) and $1/2$.
Nonzero harmonic sheets, and the exterior of the Gaussian
cut on the zero sheet, then contribute at most
$$
 \exp\{C'(1+n)^{C_0+4}-c g_0^{-2/5}\}
$$
in Gaussian vacuum units. On the zero sheet the same tail
estimate for the full $\xi$ follows by splitting off the
orthogonal complement of the range of $T^*$, which does not
enter the density. The estimate is unchanged at a fixed
period if multiplied by $\exp(C n^4(1+\log n))$ for the
remaining simple vacuum comparison. For nonzero sheets
the stronger term $-c\|h+\xi_{\rm harm}\|^2/g_0^2$ is
available and is summed first over the harmonic lattice.
The part of every Taylor polynomial outside the cut is
bounded by the same Gaussian tail after paying
$\exp(C J\log(2+n+J))$ for a polynomial of order $J$.
Indeed a fixed fraction of the Gaussian absorbs
$(1+\|\xi\|)^{C J}$ at this cost by optimizing the radial
variable. The absolute remainder using (5) and the derivative
estimate in item 2 thus costs at most
$$
 g_0^J\exp\{C(1+n)^{C_0+4}+C J\log(2+n+J)\}.
$$
Choose the integer $J=\lceil(1+n)^{C_0+6}\rceil$, increasing
$C_0$ to an integer if necessary. The remainder is at most
$g_0^{J/2}$ past a fixed-period onset. For $1\le j<J$,
(4) multiplied by $g_0^j$ is bounded by a fixed multiple
of $g_0^{j/2}$. Summing gives $C_{B,D_0,R,R_g}g_0^{1/2}$,
with a harmless fixed power of $n$ also allowed. This is
the required passage at all source degrees, including
unsmoothed microscopic clovers. At order zero the full
coefficient estimate is the Gaussian one, with the actual
bounded link observations.

Finally include the covolume, nonzero-mode determinant and
zero-spin calculation of [the toral sheets](toral.md).
If $r_A<r$ the weight relative to the ordinary component
is bounded by $C_{D_0}g_0^{3(r-r_A)}$ for the full joint
radius. The constant absorbs fixed powers of $D_0$ from
the finitely many spin origins. If $r_A=r$ and the class
is zero, use the ordinary four-cut result with its full
translated graph law. These estimates divide by the
untwisted reference and then the **common** vacuum as
in [the exact count](count.md). There is no inversion
on a suppressed sheet. The conditional simple measures
must be bounded in those same units before using the
suppression. Their proof is separate.
