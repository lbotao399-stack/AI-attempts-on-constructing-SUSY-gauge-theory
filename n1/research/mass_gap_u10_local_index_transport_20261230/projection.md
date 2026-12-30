# A bundle from local averages of transport

Use [the notation of the theorem](statement.md). This step
uses the fundamental representation. Its invariant
antiunitary is $J(z_1,z_2)=(-\overline z_2,\overline z_1)$.
A quaternionic line has complex dimension two.

## The averaging operator

Take a real smooth bump $w$ supported in the unit Euclidean
ball with $\int w^2=1$. Let $w_{x,s}(u)=s^{-2}w((u-x)/s)$
in a local lift. For measurable reversible $SU(2)$ transports,
define the operator $K_{x,s}$ on the fixed Hilbert space
$L^2(\mathbb T^4;\mathbb C^2)$ by the kernel

$$
 K_{x,s}(u,v)=w_{x,s}(u)T(u,v)w_{x,s}(v).
$$

It is self-adjoint, compact, commutes with $J$ and has
Hilbert–Schmidt norm squared two. Measurable changes of
site frames act by one unitary conjugation, independent
of the parameters. For smooth bundle transports we may
use the Hilbert space of square integrable sections or any
measurable choice of frames. A connection on a bounded patch
suffices if the full paths in use lie inside. Extend the
localized kernels by zero.

With $U,V,W$ sampled independently with density $w_{x,s}^2$,

$$
 \|K^2-K\|_{\rm HS}^2
 \le 2\,\mathbb E\,\|T(U,W)T(W,V)-T(U,V)\|_{\rm op}^2
 \le 4\,\mathbb E\,\|1-T(U,W)T(W,V)T(V,U)\|_{\rm op}.
 \tag{1}
$$

This follows by integrating the kernel product in the
middle variable and applying Jensen. Fix a small universal
bound on the expectation so that $\|K^2-K\|_{\rm HS}<1/100$.
Then each eigenvalue is either within $1/20$ of zero or
within $1/20$ of one. On the first cluster the sum of the
squares is bounded by $(20/19)^2/10^4$, by the same defect
estimate. The sum of all the squares is two, so **exactly
two** eigenvalues lie in the second cluster. Denote by
$P(T,x,s)$ the spectral projection for eigenvalues above
$1/2$. It is a quaternionic line.

The kernels are smooth in $x,s>0$ in Hilbert–Schmidt norm
by differentiation of the bumps. First derivatives are
bounded by $C_w/s$. A fixed circle around one in the
resolvent formula gives the same bounds for $P$ in the
region of the gap. On this region $P$ also depends
uniformly continuously on $K$ in operator norm.
In particular the following facts will be used.

* If $s(x)$ is continuous and positive and (1) gives
  the gap everywhere, $P(T,x,s(x))$ is a continuous
  complex rank-two bundle with structure group $Sp(1)$.
  A continuous variation of the radius retaining the
  gap produces an isomorphism of the endpoint bundles.
  Over a parameter interval such an isomorphism can be
  obtained by a sufficiently fine subdivision and polar
  projection from one range onto the next. Its homotopy
  class is unchanged by refinement. If the path is constant
  on a set, use the identity there.
* On any fixed range $s_*\le s\le s^*$, $s_*>0$,
  convergence of the transports in local $L^1(du\,dv)$
  implies uniform closeness of the operators. Indeed
  the squared Hilbert–Schmidt difference is bounded by
  $4\|w\|_\infty^4s_*^{-8}$ times the $L^1$ difference
  on a box covering the support. For projections of
  norm distance less than one use the polar identification
  of the ranges. Such identifications are continuous on
  a whole homotopy when that distance bound holds along it.
* Suppose all radii are bounded below by a fixed $s_*$,
  with a fixed Lipschitz bound. Then $|c_2[P]|\le C D^4$,
  where $c_2[P]$ denotes evaluation on the fundamental
  class. Smooth the radius uniformly with the same derivative
  bound and within the spectral gap. This gives a homotopic
  bundle. The connection $P\,d$ has curvature $P\,dP\wedge dP$
  on the range. Its norm is bounded by $C/s_*^2$.
  The trace is in rank two, independent of the dimension
  of the ambient Hilbert space. Chern–Weil and integration
  give the asserted bound.

## Estimating triangle errors

For a lattice, the three coordinate polygons in (1) can
be contracted by interchanging different axes and cancelling
segments on the same line. There are a bounded number of
rectangles, independent of the mesh. Each rectangle uses
two varying coordinates and two transverse coordinates
taken from the three endpoints. It sweeps each oriented
face at most once per interchange. A product of transported
unitary errors is bounded in chord distance by the sum of
their chord distances. A particular plaquette is charged
with probability at most $C_w(h/s)^2$ if $h\le s$.
Indeed its two transverse coordinates must coincide with
two specified rounded endpoint coordinates. They can come
from one point, in which case use its bounded two-coordinate
density. There are only finitely many choices of coordinate
orders and endpoints. The estimate uses the unrestricted
density on each choice.

For a ball $B(x,cs)$ with one fixed geometric constant
$c$ large enough to include the complete rectangles and
mesh cells, (1) is therefore controlled by a constant
times

$$
 \left(\frac h s\right)^2\sum_{p\in B(x,cs)}(a_p+b_p).
 \tag{2}
$$

Write $\mu_h$ for the measure that distributes
$\frac12\sum_I a_{v,I}^2$ uniformly over the cell at $v$.
By Cauchy–Schwarz the contribution of the $a_p$ is at
most $C\sqrt{\mu_h(B(x,cs))}$, enlarging $c$ once to
include whole cells. The $b_p$ cost at most $Ce/s^2$
on a patch of the size in the theorem. This last estimate
is used **only with a fixed positive lower bound on $s$**.

For smooth connections the corresponding bound is

$$
 C s^{-2}\int_{B(x,cs)} |F|
 \ \le\ C'\left(\int_{B(x,cs)}|F|^2\right)^{1/2}.
 \tag{3}
$$

Use the rectangle holonomy inequality with the integral
of the curvature norm over its interior. It follows in
axial gauge on the rectangle by integrating the transverse
derivative of the transport. The two transverse coordinates
in (1) have density at most $C/s^2$. Here and below the
smooth action is
$\mathcal E=\frac14\int-\operatorname{Tr}_{\bf2}F\wedge *F
=\frac12\sum_{i<j}\int\|F_{ij}\|_{\rm op}^2$.
All unnamed constants in smallness tests can absorb this
norm convention. The topological action threshold uses
exactly $\mathcal E$.

## Recovering a smooth bundle

For a fixed smooth connection on a compact region, the
averaged projections for sufficiently small $s$ recover
the original bundle. Embed the fiber at $x$ by
$\xi\mapsto w_{x,s}(u)T_{\rm straight}(u,x)\xi$.
This is an isometry, continuous in $x$ in local
trivializations. The kernel of the projection onto its
range differs from $K_{x,s}$ by $O(s^2\sup|F|)$ in
Hilbert–Schmidt norm. The extra loop consists of two
straight segments and a coordinate polygon, and bounds
a surface of area $O(s^2)$. Polar projection gives the
isomorphism. This identification is consistent up to
homotopy at still smaller radii by the same construction.

In particular, on a region where all the balls in
(3) for $0<s\le s(x)$ have sufficiently small action,
shrink to one small positive radius and apply the
identification. This argument is local. On a collar where
two connections are identified, use common radii and
paths inside the collar. No uniform bound on the pointwise
curvature of a sequence of smooth comparisons is needed
for this last, individual shrinking step.
