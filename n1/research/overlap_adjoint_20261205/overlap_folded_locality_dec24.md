# Changing the observation length of a centered density

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 at C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the iteration domains](overlap_folded_iteration_dec24.md)
and [the two derivative estimate](overlap_folded_pair_dec24.md)
at **de35bd598a40ecf014d247cadec9ebd8de7cbaf7**.
The scale of a local term must change when a longer evolution
is applied to it. We establish the spatial estimates for this step.

## 1. Local expressions on one polynomial torus

Use a single auxiliary torus of integral side between $\beta^4$
and $\beta^6$, with periodic gauge and spatial spin and antiperiodic
time spin. Its sites are translated with the spin seam restored by
site signs. Write $d$ for a dyadic length through $\beta^{4/5}$.
All depth bounds in this note are fixed independently of $\beta$.
Use the heat domain [(1)](overlap_folded_heat_dec24.md) with
$R=d$, $1\le a\le d$ and
$q=c_0/(\sqrt d\,\ell^P)$, with fixed $P\ge 4$.
As before, take successively smaller $c_0$ as needed.
Powers of $\ell$ in estimates may depend on the fixed depth.
We write $O_M(\beta^{-M})$ for an error bounded as indicated
for **every** fixed $M>0$.

At a site $x$ start with
$$
 G_x=\operatorname{tr}_{\rm spin,color}
                   (L_d-L_{d,\mathrm f})(x,x),                    \tag{1}
$$
using [the band integral (1)](overlap_folded_bands_dec24.md)
on the auxiliary torus. Allow the following operations on such
families, on strictly smaller domains when necessary.

* Compose with $\Phi_t$ for $0\le t\le C r^2$, and integrate
  over the intervals of iteration §1, or use a single such time.
  Increase the length to $k=\max(d,r)$.
* Apply $\Delta_{\rm Haar}+B\cdot\nabla$ at length $k$,
  using [force (1)](overlap_folded_force_dec24.md) through $k$.
* At each bond $e$ starting at $x$, form the scalar product of
  $B_{h,e}$ with $\partial_e\sum_{y\ {\rm sites}} G_y$, using the three axes
  in that product, and sum over the four directions at $x$.
  Here the input family may already have been integrated.
  Use length $\max(d,h)$ for this output if the input length is $d$.
* Subtract field-independent constants, take fixed linear combinations
  and multiply by bounded coefficients. Constants used below have
  polynomial bounds.

These are auxiliary expressions. Their use near a boundary of a
patch in the original integral will require separate estimates.
In these operations a family at the smaller length is evaluated
on the larger length domain. This is legitimate by restriction
of the runs and use of the smaller initial smoothing length
$\min(a,d)$. The heat bound [(2)](overlap_folded_heat_dec24.md)
puts the evolved field there as well. All scalars are gauge
invariant as germs and all gradients transform by the adjoint
at the bond start. For the flow this follows by removal of
the site velocities. For the forces and contracted derivatives
use the invariant product metric. In complex charts this is
the bilinear continuation, including for the Haar Hessian.
Infinitesimal invariance extends by holomorphic uniqueness from
the real domain and gives invariance along complex gauge paths
in the chart. All the scalar values and components are real
on real links.

For any resulting expression at length $d$, values and fixed
derivatives are at most polynomial in $\beta$. More precisely,
for $j\ge1$, axes at bonds $e_1,\ldots,e_j$ and graph distance
using their starts, one has
$$
 |\partial_{e_1}\cdots\partial_{e_j}G_x|
 \le C_j\beta^{C_j}
     \exp\left[-c_j\max_i\operatorname{dist}(x,e_i)/(d\ell)\right].
                                                                    \tag{2}
$$
The operators in (2) may instead be logarithm derivatives.
The constants are uniform for all choices of lengths through
a fixed depth. The same statement applies to derivatives of
a force at a fixed bond, with that bond in place of $x$.

Here are details of the locality argument. For (1) the
fixed Wilson contours, the two inverses at each band height
and their conjugated bounds are those in
[local bands §§1–2](overlap_folded_bands_dec24.md).
In particular the resolvent norm is at most $C d\ell$ on the
complex domain, so conjugation at exponent $c/(d\ell)$ costs
a bounded factor in this majorant. At length one use the fixed
outer contour there. Each differentiated product is a sum
of chains starting and ending at $x$ with fixed-range insertions
at the differentiated bonds. Derivatives hitting the same hop
have the same bond. The block estimate for each inverse follows
by conjugating with the distance to its input. The product of
the decays controls the largest distance in (2) by the triangle
inequality. Summing even with the full polynomial number of
choices for all intermediate sites proves (2). Summing the
derivative of (1) over the anchor also gives the version for
$B_{d,e}$, since each other differentiated bond is connected
to $e$ through the anchor. The collar has fixed range.

The derivative of the reference heat equation has the
kernel [heat (6)](overlap_folded_heat_dec24.md). For each
higher derivative use variation of constants with this same
kernel and the higher derivatives of the right hand side,
which have bounded entries and fixed range. Inductively the
inputs are connected to the output by finitely many propagators
and fixed shifts. The integrated time volume is polynomial.
This proves (2) for the heat substitution, with $r$ in
place of $d$ for its own kernel. The frame need not be
removed to differentiate an invariant scalar. Differentiating
the other operations by the product rule keeps a connection
to the output anchor. For example the sum over $y$ in the third
operation contains a derivative at $e$ as well as any new
derivative on that factor, so their distances are controlled
through $y$. All index counts on this torus are polynomial.
Reducing the decay constant by a fixed factor per operation
suffices. This proves (2) for the full list, with no sum
over the original exponential period.

In particular two fields in the length-$d$ domain at smoothing
one which agree in the logarithmic frame up to distance
$d\ell^4$ from $x$ give the same $G_x$ up to $O_M(\beta^{-M})$.
Interpolate their logarithms along the line segment, which
stays in the domain by convexity. Apply (2) to the derivative.
This applies also to fixed derivatives of $G_x$ on common
bonds, with the same choice of axes.

## 2. Comparison in unrelated real frames

Suppose only that two real fields in those smaller domains
agree up to a site gauge on a cube containing the box of
coordinate radius $2d\ell^4$ at $x$. Then the same conclusion
holds, transporting the differentiated axes by that gauge on
the common box.

In fact for a run $I$ of length $j\le d$ the ordered product
in either frame satisfies
$$
             |U_I-1|\le C q\sqrt j .                               \tag{3}
$$
Write $U_I-1$ as the sum of the single-bond deviations and
all products of deviations of the two children in the
successive halving of the run. Under the inductive bound
$2q\sqrt i$ on shorter runs, the errors from the products
and the single-bond logarithm remainders together cost at
most $C q^2 j(1+\log j)$. This is at most $q\sqrt j$ on
our domains. Increasing the constant treats a fixed multiple
of $q$. If $g$ is the local site gauge, (3) gives
$|g_z-g_{z'}|\le Cq\sqrt j$ on every such run in the box,
by transporting along the two products.

Extend $g$ periodically by clamping each coordinate to that
box on the interior lift, returning from the upper endpoint
to the lower endpoint on a distant interval by unit steps
and using stationary steps on the remaining sites.
The extension agrees on the box. A run through $d$ now joins
images on one axis at distance at most its length. In the
transformed field all products through $d$ satisfy (3).
Their logarithm sums satisfy the domain bounds by the reverse
halving calculation of [segment frames §3](overlap_path_frames_dec20.md).
First and second differences at smoothing one cost bounded
shifts. The enlarged constant in the domain is fixed.
Gauge covariance for the two real representatives follows
also directly from the real equations, regardless of the
choice of logarithms along a gauge path. Now interpolate as
after (2). All of these estimates permit boxes of any fixed
larger multiple of $d\ell^4$.

## 3. A smooth input of longer length

Suppose $G_x(1)=0$ and on the length-$d$ domains
$$
               |G_x|\le A_0 d^{-4}w_d(a),
                  \qquad w_d(a)=1+\sqrt d/a .                     \tag{4}
$$
Allow $A_0$ and $1/A_0$ at most polynomial in $\beta$ for the
majorants used here. If $d\le r\le\beta^{4/5}$ and in one
complex frame the input logarithms $X$ satisfy
$$
 \|\partial^j X\|_\infty\le c_1\ell^{-P}r^{-1-j},\qquad 0\le j\le2 ,
$$
then
$$
                    |G_x(\exp X)|\le C\ell^C A_0 r^{-4}.           \tag{5}
$$
One may use any fixed multiple of $c_1$ by taking it small.
If $r\le d\ell^8$, apply (4) at $a=d$ directly. For
$r>d\ell^8$ first remove the four values $X_\mu(x)$ at the
anchor, where $\mu$ runs over coordinate axes. Use the site
gauge
$$
       g_z=\exp\left(\rho(z)
                  \sum_{\mu\ {\rm axes}} (z-x)_\mu X_\mu(x)\right),
       \qquad U_{z,\mu}\longmapsto g_z U_{z,\mu}g_{z+\hat\mu}^{-1}.
$$
Take a fixed smooth cutoff equal to one on the coordinate
box of radius $4d\ell^4$ and zero outside twice that box,
rescaled from a fixed function, with $\rho$ its restriction
to sites. The exponent has size $C d\ell^4/r$ and first
difference at most $C c_1\ell^{-P}/r$. Along the entire path
scaling the exponent from zero to one, the transformed
logarithms have supremum at most $C c_1\ell^{-P}/r$ by the
local analytic series. Thus the path stays in the domain
at smoothing one using runs of length at most $d$.

In the inner box write $H_\mu$ for the transformed logarithm.
There
$$
 \|H\|_\infty\le C c_1\ell^{-P}d\ell^4/r^2,\qquad
 \|\partial H\|_\infty\le C c_1\ell^{-P}/r^2,\qquad
 \|\partial^2 H\|_\infty\le C c_1\ell^{-P}/r^3 .
$$
Indeed with $Y$ the affine exponent at $z$, the local function
is $\log(e^Y e^{X_\mu(z)}e^{-Y-X_\mu(x)})$.
Its linear part is the increment $X_\mu(z)-X_\mu(x)$.
Every higher term contains a link logarithm or $X_\mu(x)$,
since the function vanishes when these two entries vanish.
Apply the shifted product rule, using zero second difference
of $Y$, to obtain all three bounds. Multiply $H$ by a second
cutoff equal to one on the box of radius $2d\ell^4$ and
supported in the inner box. The resulting array on the full
torus satisfies the length-$d$, smoothing-$d$ inequalities
with ratio at most
$$
                   C\ell^4(d/r)^2
$$
to the allowed size. For the runs use $\sqrt d$ times its
supremum. For the differences use the cutoff derivative
bounds $C_j(d\ell^4)^{-j}$. By (2) changing the exterior
this way costs $O_M(\beta^{-M})$. At the zero array the
linear term of $G_x$ vanishes by invariance under global color
rotation. Scale this last array on its complex line to the
full radius and apply (4) at $a=d$. The square of the ratio
proves (5). This calculation uses a local gauge on the
**smoothed** field only.

## 4. Directional derivatives on the longer length

In a smaller smooth ball of §3 use the translated chart
$G_x(\exp Y\exp X)$. The estimate (5) and Cauchy give, for
a fixed number of slots, one factor
$$
       C\ell^C \max_{0\le j\le2}r^{1+j}
                                  \|\partial^j Y_i\|_\infty        \tag{6}
$$
per slot on its right hand side. The local analytic chart
maps these balls into those of §3 by the shifted product rule.
The same estimates hold with an extra translated variation
of the base, by using a second exponential before $\exp X$.

In any one slot, when **summing the absolute values over $x$**,
the factor (6) can be replaced by
$$
              C\ell^C r\sum_{\substack{0\le j\le 6\\{\rm difference\ orders}}} r^j\|\partial^j Y_i\|_1,       \tag{7}
$$
where the norm is the counting sum over bonds and components
and all choices of differences of the stated order are included.
To see this, multiply that slot by a translated smooth cutoff
equal to one on the coordinate box of radius $2r\ell^4$ at
$x$ and zero outside twice the radius. By (2) the error after
summing is bounded by $O_M(\beta^{-M})$ times the product
of the slot supremum norms. Bound (6) for the cut slot by
the local maxima in this enlarged box with a fixed extra
margin for the differences. For a scalar array $f$ on an
integer interval of length $n$, at each point
$$
             |f(i)|\le n^{-1}\sum_{k\ {\rm sites}} |f(k)|
                         +\sum_{k\ {\rm internal\ bonds}}|\partial f(k)|.
$$
Iterate in the four coordinates with side comparable to $r$,
applying each step to the arrays before taking absolute values
of their differences. On a box of that length this gives
$r^{-4}$ times the sum of $C r^j\|\partial^j f\|_1$ on the
box for $0\le j\le4$. Enlarge each local maximum box by $2r$,
so every required smaller box lies inside it. A bond belongs
to at most $C(r\ell^4)^4$ such enlarged boxes as $x$ varies.
This proves (7) including cutoffs. For random slots the proof
also works in probability second norm, using the sum of the
component second norms in (7), and the second norm of (6)
on a paired slot by Cauchy–Schwarz. No global maximum of
a random field on the physical torus enters this estimate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
