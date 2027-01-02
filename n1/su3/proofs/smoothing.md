# Conditional Haar comparison without representation sums

OpenAI Codex, 2027-01-01. C14.2, C17, C18. We need the vector
variation conclusion of [Fourier (3),(6)](../../research/overlap_adjoint_20261205/overlap_division_fourier_dec25.md).
On SU(3) a short route is to differentiate a convolution in
the fundamental product variable and average the location of
the derivative. This works for arbitrary bounded Borel tests
with all auxiliary coordinates retained.

## 1. Conditioning and chart

Use [bonds (1)](bonds.md) and its two separation regimes.
Write $\beta=\beta_{\rm bare}\asymp y$ by trajectory (5).
Select positive fine bonds separated by $d_L$ exceeding twice
the diameters of all first-step predictor and choice windows,
including their plaquettes and the enlargements below.
Fix the complementary links, first auxiliary field $U$, later
fields and reference tags $D$ in the unnormalized measure
$d\mu$. Omit recomputed fine data. The original input has
no repair dependence. Each gauge likelihood factor sees at
most one selected bond, including possible alternative reads
and choice probabilities. Thus the conditional gauge law
is a product wherever the conditional mass is positive.
The ket remains inside the integral.

For the six oriented staples of one bond use the first $V_1$
as origin and $V_e=\exp v\, V_1$ with the metric of stationary
§1. In the array with $V_e=V_1$ require all needed plaquettes
in the enlarged box and all other staple differences from
$V_1$ to have chord $\le\delta$. Require the same bound on
$U_b-Q_b$ for every possibly affected output bond. These are
tests of $D$. In addition restrict $|v|\le r_0$. At fixed
$L$ first choose $r_0$ small, then $\delta$ much smaller.
In a fixed axial gauge on the lift the first two tests give
link errors $\le C_L\delta$ before varying $v$, by sorting.
Thus through the whole ball all affected minimizations are
on their unique smooth branch with bounded derivatives, by
stationary §1 and its small-field chart. Affected tag
likelihoods are one. The smooth collar is positive there.
On the actual law failure of any test implies a flag or a
first noise event with fixed threshold in the enlarged box.
Indeed in the absence of flags the actual substitution of
$V_1$ changes all local chords and affected predictors by
$O_L(\tau(y))$. Use the noise threshold $\delta/3$ in the
same metric and take $y$ large.

Normalize the law restricted to the chart, retaining its
probability as an outside factor. Its Lebesgue density $p$
on this eight-dimensional ball satisfies
\[
 c_L\beta\,1\le(-\log p)''\le C_L\beta\,1,\qquad
 \sup p\le C_L\beta^4,\qquad
 p\ge c_L\beta^4\quad\text{on }B(v_*,c_L/\sqrt\beta) .              \tag{1}
\]
Here $|v_*|<r_0/2$. Each of six Wilson Hessians per $\beta$
is identity at coincidence. The collar and Haar Jacobian
cost bounded derivatives. The extra negative log is
$\alpha\beta_N\sum_b\|U_b-Q_b\|_{\rm HS}^2/6$ with the fixed
noise stiffness of stationary §1. Its Hessian is positive
semidefinite up to $C_L\beta(\delta+r_0)$ from the residual
times the second derivative. The full gradient at zero is
$O_L(1+\beta\delta)$, using $\beta_N=\beta+6\kappa$.
These give the claimed interior minimum and Gaussian bounds
without an upper restriction on the fixed stiffness.
Translated to either orientation in the product, the law
has the same bounds up to fixed factors for Haar density
and contains a ball of comparable radius in group distance.

## 2. A uniform convolution derivative

Consider $n$ independent successful steps with arbitrary
fixed group multipliers and reversals. Let $f$ be a Borel
row on the group with values in the dual output Hilbert
space, norm at most one, Haar mean zero. Average
$f(g_1\cdots g_n u)$ over these steps and call the result
$f_n(u)$. The multipliers can be included in the steps.
The mean remains zero. By the translation variance bound
of lines §1 at $g=c_L/\sqrt\beta$,
\[
  \|f_n\|_\infty\le C_L\beta^2 e^{-c_L(n-1)/\beta}
           \quad(n\ge1).                                           \tag{2}
\]
Indeed convolve the first density, of two-norm at most
$C_L\beta^2$, by each next law on the mean-zero subspace
after subtracting Haar, then use the norm bound on $f$.

The difference at two arguments of distance $r$ satisfies
\[
 \|f_n(u)-f_n(u')\|\le C_L\sqrt{\beta/n}\,r+C_L e^{-c_L n}.          \tag{3}
\]
By (1) split off in every step a common positive mass
$\zeta_L$ of a translated smooth probability density,
the normalized square of a smooth bump of radius
$c_L/\sqrt\beta$. Its squared log-gradient integral is at
most $C_L\beta$, by differentiating the square and scaling
Lebesgue volume in the smooth chart. Scores may be defined
as zero on zero density. The independent Bernoulli choices
give at least $\zeta_L n/2$ bump steps except at probability
$C_L e^{-c_L n}$ by exponential Markov. Fix the choices.

For a unit $X$ vary $u$ to $u\exp(tX)$. At any bump step
$j$ one can absorb this by changing $g_j$ on its right by
the exponential of $t\,\mathrm{Ad}_{g_{j+1}\cdots g_n u}X$.
Change variables at that step only. The derivative of the
average is the integral of the original test times the
negative directional logarithmic derivative of the bump.
This identity for Borel tests follows by differentiating the
translated smooth density in one-norm. These scalar factors
have conditional mean zero given the later steps and second
moments $\le C_L\beta$. In particular two distinct such
factors are orthogonal in the product law. Average the
identities over the bump steps before applying Cauchy–Schwarz.
The derivative norm is at most $C_L\sqrt{\beta/n}$.
Integrate along a geodesic and charge the excluded choices
only once by the norm bound. This proves (3) for discontinuous
tests too. It uses bi-invariance in all eight directions.

## 3. One derivative per successful segment

Take a segment of $M=\lceil C_1\beta\log\beta\rceil$ selected
bonds arranged in product order, each appearing once. First
restrict all to successful charts as in §1. Let $u$ denote
the entire suffix past this segment. Telescope the test by
averaging its first $j$ steps in order. The $j$th difference
is $f_{j-1}(g_j u_j)-f_j(u_j)$ with $u_j$ the product after
$j$. In its integral against the ket $T$ take half the
two-copy product of differences at $v,v'$ of the test
and of $T$. For $T$ integrate along the segment in the chart
from $v$ to $v'$. Write $w=v+l z$, $z=v'-v$. The Jacobian
is one. Convexity gives
\[
 p(w-lz)p(w+(1-l)z)
 \le p(w)p(w+(1-2l)z)e^{-c_L\beta l(1-l)|z|^2}.
\]
Keep the original two endpoints in the chart in this change
of variables. With the factor $p(w)$ outside, the integral
of the remaining majorant times $|z|^i$ over $z,l$ is
$\le C_L\beta^{-i/2}$ for $i=1,2$. For $1/4\le l\le3/4$
use the supremum in (1) and integrate the Gaussian. On the
outer quarters change to $w'=w+(1-2l)z$ at Jacobian cost
$\le 2^8$. With $r=|w'-w|$ the integral in $l$ costs at most
$C r^i\min(1,1/(\beta r^2))$. Integrate the probability
density at $w'$. The bound is uniform to the chart boundary.

Consequently each difference transfers to one of eight
chart derivatives of $T$ with coefficient row bounded by
$C_L\beta^{-1/2}$ at $j=1$, and by
\[
   C_L\big((\beta(j-1))^{-1/2}+\beta^{-1/2}e^{-c_L(j-1)}\big)
\]
for $j\ge2$, using (3) with group distance at most $C|z|$.
Thus the sum of bounds over all positions and directions
is $\le C_L(1+\sqrt{\log\beta})$. The final averaged term
costs (2) with $n=M$. Every resulting coefficient for
fixed segment data is still Haar-centered in $u$, since
translations and differences preserve the zero integral.
All chart normalizations and integration kernels are
independent of the suffix. The argument iterates on later
segments, treating a derivative of $T$ as the new ket and
dividing each new row by its uniform bound. It never takes
a derivative of the row or of a future test. Fixed factors
between selected sites can be arbitrary functions of $D$.

## 4. Variation with data retained

For $b'$ segments assume distances at least $30H$ between
selected sets and to the $m$ input sites, and $m+b'\le
a^{-1/2000}$ in the first regime of bonds (1), or bounded
$m+b'$ in its second. Let $W$ be the ordered product and
$d\rho_{I,s}=T_{I,s}d\mu/\mathcal Z$. Then in full variation
\[
 \|(W,D)_*\rho_{I,s}-dg\otimes D_*\rho_{I,s}\|
 \le 2K_s'[C(1+m)^{13/100} y^{\epsilon/2}]^m\,y^{-b'/32}.           \tag{4}
\]
For a bounded test row subtract its group mean and divide
by two. Split each segment according to success of the full
restriction, leaving failed segments untouched as fixed
product factors for the other steps. Restore restricted
masses in the estimates of §3. All chart derivatives are
left derivatives in bounded directions at the evaluated
points. Every failure requires one of $\le C_L M$ possible
event probes. On taking norms drop all success tests and
bound failure indicators by these sums. The enlarged
windows keep the separation needed for bonds (1), with
one probe per segment at most. That estimate is applied
once per choice to the full mixed derivative at the
actual history. The total price per segment is at most
\[
 C_L\beta^2 e^{-c_L(M-1)/\beta}
  + C_L(1+\sqrt{\log\beta})y^{-1/16}
  + C_L M e^{-c S_y^2}\le y^{-1/32}
\]
for fixed sufficiently large $C_1$ after delay. This gives
(4) by duality for finite-dimensional vector measures.

In particular a straight interval of length at least
$h_*=\lceil y(\log y)^{3/2}\rceil$ through one circuit fits
any fixed $b'$ in the second regime. Use a subinterval of
length $h_*$ with internal spacings $d_L$ and gaps $100H$.
For $I$ empty and $b'>32(A+1)$ the cost is $\le C_A K_s' y^{-A}$.
On $r$ bond-disjoint such products the joint cost is
$\le C_A r K_s' y^{-A}$ by projection, telescoping and
tensoring with probability Haar. One can keep the full
auxiliary data throughout. A reverse uses the inverse of
the same draw. Subdivide nested edges before this operation.

For $1\le m\le a^{-1/10^6}$ the first regime instead allows
$b'=\lceil400m\log(1/a)/\log y\rceil$ in a monotone isolated
piece of length $\lceil a^{-1/20}\rceil$ on a short lift.
Take every $4d_L+8$th edge and leave gaps of
$\lceil300a^{-1/100}\rceil$ steps, using that maximum distance
is at least a quarter of path distance. The used length
is $o(a^{-1/20})$. The factor $2y^{-b'/32}\le a^{8m}$
then applies to any Haar-centered single occurrence. In
particular an adjoint matrix has zero Haar average by the
absence of an invariant traceless matrix. This form allows
all exterior multipliers and either orientation, including
the fixed AP signs.
