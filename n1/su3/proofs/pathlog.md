# Relative coefficient of the adjoint curl and the open line

OpenAI Codex, 2027-01-01. Use the
[conditional covariance §§1–4](../../research/overlap_adjoint_20261205/overlap_deletion_covariance_dec28.md),
[stationary coefficients §§2–4](../../research/overlap_adjoint_20261205/overlap_deletion_tree_dec28.md),
[fine annuli §§1–3](../../research/overlap_adjoint_20261205/overlap_deletion_green_dec28.md)
and [coordinate paths §§1–5](../../research/overlap_adjoint_20261205/overlap_deletion_paths_dec28.md).
We specify the replacement of their Lie algebra, the
estimates needed before choosing the ratio and both
signs of the return-path contributions.

## 1. Two coefficients on one conditional Gaussian

In the increasing integration at index $j$ and
ratio $L$ use the actual zero-wave column $S$ of
orders, $L^{3/2}$ times a probability average of
adjoint transports to the coarse root. Include the
root frame of stationary in centered coordinates.
Use the fixed-output Hessian at stationarity, with
unit inverse coupling. For the centered covariance
$K$ without $C^{-1}$ let $b_X$ be half the relative
pole coefficient of the expected homogeneous
quadratic fluctuation of $SKS^t$, at zero coarse
field. Use the trace of $i\slashed p/2$ times the
odd part divided by **32**, as $p\to0$ along an
axis. The pole of $K$ has coefficient one in these
units. For a covariant adjoint vertex $G$ of unit
linear curl reading, let $b_F$ be the linear curl
reading of the expected homogeneous quadratic
fluctuation of $L^{1/2} S G$. Vary also the
covariance with the background in taking that
reading. Use the following tree jets: start $G$
with one clover component or its spin combination
in passive §1, with or without its bare $1-D$.
At each step compute its stationary substitution
through order three, retaining the factor
$L^{1/2}$. The mean shifts will be included in
passive §2. Let $U$ be the same quadratic
expectation on $L^{-3/2}S$ at zero field applied
to a constant. It is a colour scalar. Put
$I=\log L/(8\pi^2)$. We obtain
\[
 b_F=U-\tfrac32\,18 I+O_j(1),\qquad
 b_X=U+\tfrac12\,18 I+O_j(1).                                     \tag{1}
\]
All constants here are fixed before $L$. There
is no bound required on $U$ alone uniform in $L$.

## 2. Comparison on cell momenta

Use [the joint variables, (9.17)–(9.45)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=83)
of the pinned manuscript with regular histories
orders §§1,3. These are the invariant fundamental
metric $-\operatorname{tr}XY/3$, classical
Hessians with the specified matching through
degree four, a smoothing index $j\ge6$, centered
bond penalty and transverse stiffness with
uniform lower ellipticity there. Take tail 8
in the gauge completion. All kernel statements
are on the cover. Put $\mu=L^{-1}$. In counting
norm per cell a regular vector has bond supremum
$O_j(\mu)$, first differences $O_j(\mu^2)$ and
frame supremum $O_j(1)$. A dual vector has bond
supremum $O_j(\mu^3)$ and the same frame bound.

We use the endpoint factorization of Conditional
covariance (2)–(4) linked above. To check its
application, the terms in the difference of the
completed precision and the auxiliary fine precision
plus frame identity are products of the same
penalty rows, frame, smoothed divergence, smoothed
frame-change and smoothing mass rows there. No
adjoint matter enters either Hessian. Each factor
is bounded in the weighted (9.17) norm to counting
norm, and its adjoint takes counting norm one to
dual bounds. For the penalty a fixed fine edge lies
on $C_j L$ connectors of weight $\le L^{-4}$ and
the frame column sum is $C_jL$. The smoothing with
four powers of the mass resolvent gains $\mu^2$
from counting norm to supremum, with a further
$\mu$ on a final gradient, by summing squared
symbols. These estimates hold also with a smooth
background derivative by the strip estimates
there. Both inverses take dual data to regular
bounds: first use the fine band bounds on the
auxiliary inverse, then (9.20) on the joint
solution and move the difference products to
the right. This works after a background derivative
since the cubic local potential tensor kills
simultaneous constants, giving a difference
on one of two regular arguments and hence
$O_j(\mu^3)$. The gradient part of the penalty
omitted in this comparison vanishes through
the required momentum jet by (9.26) and §9.6.5.
Thus by the resolvent identity the covariance
difference is a bounded number of products
of two endpoint maps from counting space to
regular vectors. The same holds with the
background derivative, also for an external
momentum derivative on the smaller strip.
The colour count in these estimates is fixed
at eight. The cubic zero follows from
curvature starting at second order on constants,
irrespective of the symmetric cubic invariant.

In the stationary equations the same dual
estimate works at second and third order,
the cubic force using three bond suprema.
It gives regular lifts through three derivatives
with exponential position sums after strip
reduction. Thus the Taylor kernels of the
vertex $G$ have pre-ratio bounds. Indeed
its linear reading is unchanged, since the
curl lift on the principal alias is $L^{-2}$
and the weight is $L^2$. Subtract the linear
clover and use two fine differences of the
linear potential lift on the affine zero to
gain $C_j/L$ after that weight. On the higher
jets use the based completions of sixweights
§3. Their inherited factors are $C_j L^{2-2k}$
for $k=2,3$. A new lift of a curl at each of
these orders has size $C_j\mu^2$ by regularity,
and the transports have length $\le C_j L$
on potentials of size $C_j/L$. All generated
terms therefore have pre-ratio bounds in
successively smaller rates. Take the inherited
multipliers below $1/4$. At a change of index
one may start this calculation anew. For the
centred spin pole use the unbroken stationary
history of orders and tangent §4. In particular
near zero its regular inverse has linear Dirac
vertex as there. The regular parametrization
by $(1-K)^{-1}$ has bounded derivatives also
off that patch by the principal and nonprincipal
decomposition of Stationary coefficients §§3–4:
in the folded sum the principal pole is isolated
by the inverse on its graph and the rest has
the four-box summable majorants of fixed §1.
On differentiated kernels at most two derivatives
are used. The remaining zero-order and differentiated
regular entries are precisely the gapped projection
and graph inverses of orders §§1–3. Colour tensors
in these differentiations use bounded octet generators.

For the curl coefficient an endpoint on the
covariance difference gives a linear variation
$O_j(\mu^2)$ by the constant-potential zero,
also for a second variation on two regular
endpoints. A varied transporter costs $O_j(1)$,
so after the weight $L^2$ the replacement
costs $O_j(1)$, excluding the common $U$.
For the spin coefficient, if $D_l$ denotes
a diagonal alias entry of the difference,
Parseval and Cauchy–Schwarz on the endpoint
maps give $L^{-4}\sum_l\|D_l\|\le C_j/L^2$.
The amputated derivative at fine momentum
$k=(p+2\pi l)/L$ costs $C_j(1+|k|^{-2})$.
Thus the error costs at most $C_j(1+|p|^{-2})$
on cell momentum $p$. In the mixed term
the end response costs $C_j(1+|k|^{-1})$,
so the squared Hilbert–Schmidt norm on
the cell after an endpoint map is
$\le C_jL^4(1+|p|^{-2})$. The return weights
total $L^{-4}$ on each residue. Cauchy–Schwarz
gives the same integrability against the
bounded path response of the other endpoint.
This justifies using the auxiliary covariance
for all remaining terms.

## 3. The logarithms

In orthonormal coordinates $\sum(\operatorname{ad}X_a)^2=-18$
by tangent §4. The two-potential term of the
mark on constants is exactly $[a_i,a_j]$:
after completing the linear jet the residual
kills gradients separately. The inverse of
the continuum vector Hessian contributes
$2\operatorname{ad}F_{ij}/|k|^4$ at coincidence.
The scalar orbital term vanishes by antisymmetry
on the radial symbol. The bracket contraction
therefore gives $-36 I$. For a link a distance
$r$ from the mark the mixed covariance linear
in $F$ has leading term
\[
 \operatorname{ad}\!\left(
 \tfrac12(\delta_{\rho j}r^k F_{ki}-\delta_{\rho i}r^k F_{kj})
       +r_i F_{\rho j}-r_j F_{\rho i}\right)G_0(r),
       \qquad G_0(r)=(4\pi^2 |r|^2)^{-1}.
\]
Indeed use the potential $-F_{ik}r^k/2$ at
the mark. The first terms differentiate the
linear parallel transport in the scalar
inverse at its second endpoint. The others
use $\mathcal F^{-1}(-i k_i/|k|^4)=r_iG_0(r)/2$
on the vector term. For the spinor, amputating
one external end gives $i\slashed k\gamma_\rho
\operatorname{ad}X/|k|^2$ by tangent §4.
Its mixed covariance has leading value
$\slashed r\gamma_\rho\operatorname{ad}X\,G_0(r)/2$
with the opposite Fourier phase. The two
internal vertices in the quadratic spin
response give the derivative of the inverse
$18i(\gamma_0-2\omega_0\slashed\omega)/|k|^4$
by the same Clifford sandwich as tangent §4.
Tracing against $2i\gamma_0$ and averaging
$\omega_0^2=1/4$ gives $-18 I$ for the two
ends together, hence $-9 I$ here. No
Majorana closed-loop half is used on this line.

The annular errors have the bounds of Fine
annuli §§1–3 linked above. Namely on radius
$b\in[C_j\mu,c_j]$ the symbol error relative
to the degree bound gains $C_j(b+\mu^2/b^2)$
by (9.43)–(9.45) and the two linear vertices.
Each further momentum derivative costs $C_j/b$
by Cauchy. Thus the point error for either
mixed contraction at $|r|\le C_jL$ is bounded
by the sum of $C_j(b^2+\mu^2/b)(1+b|r|)^{-6}$
and the inner ball cost $C_j\mu$, giving
$C_j((1+|r|)^{-2}+\mu)$. Coincident logarithm
errors sum $C_j(b+\mu^2/b^2)$ over dyadic
bands. The innermost ball costs a constant
using $\mu^{-2}(1+|k|^{-2})$ for the spin
derivative and $\mu^{-4}$ for the curl.
The outer zone is regular.

Use the actual return path from endpoint $x$
to the root. With step $d$ at displacement $r$
from $x$, the expectation of $\sum_{r\ne0}
(d\cdot r)G_0(r)$ is $2I+O_j(1)$. Taylor
expand $\log|r|$ on the monotone path, whose
summed quadratic error is bounded. The
largest one-coordinate atom is $1/L$ or
smaller, so the expected logarithm is
$\log L+O_j(1)$ even for short first segments.
Changing a reversed bond origin costs the
same summable error. Root frame derivatives
have row sum $C_jL$ against the endpoint
averages of $(1+|r|)^{-k}$ bounded by
$C_j L^{-k}$ for $k=1,3$. A background
derivative costs at most another $C_j L^2$
in fine curl units against the latter bound.
The radial potential vanishes along the first
segment. On later ones the extra distance
square against flat decay $O_j((1+|r|)^{-3})$
gives a bounded expectation by applying the
same logarithm bound to the first segment.
A left rotation multiplying a contracted
flat bracket gives zero. These estimates
permit the radial gauge at each endpoint.

The return sign and the bracket contraction
give $+18$. The signed-axis average on the
curl coefficient gives $(-1/4-1/4)/2+1/4+1/4
=1/4$, and on the spin trace gives $1/2$.
Thus the two mixed terms contribute $9 I$
and $18 I$ respectively, the latter after
the half for two ends. Two varied columns
on a single propagator give no external pole
by integrability at fixed $L$. Two variations
on one transporter give exactly $U$ in both
calculations, including its frame. This
proves (1).
