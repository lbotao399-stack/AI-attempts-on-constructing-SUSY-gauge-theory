# Which gluino measurements agree for the two cutoffs?

[Small modes](low-modes.md) · [Separation of the laws](readings.md) · [Physical susceptibility](susceptibility.md) · [Exact checks](check_low_modes.py)

The two gauge laws can give opposite answers to a
[question about their supports](readings.md#why-a-uniform-second-moment-cannot-work).
They give the same limit for the following measurement. Use the
massless adjoint overlap matrix $D$ on $N^4$ matter sites and put

$$
D_m=m+(1-m)D,\qquad 0<|m|\le1 .
$$

[Lean](../formal/overlay/Paper/Valence.lean) proves the finite
inverse estimate. The limits below are written proofs.

The [unequal-time massless bound](time-separation.md) follows by taking
a commutator of this inverse. For [more than one excluded time
slice](time-tail.md), changing the input subspace first avoids division
by a small singular value.

The real mass $m$ occurs **only in the measured inverse**. Both
probabilities still use the massless gluino vacuum. This is the
meaning of a valence mass here. A [rate for ordered paths](moving-times.md#a-rate-for-the-measured-propagator)
uses a single resolvent identity for the Wilson sign.

Count all $12N^4$ singular values of $D$ with multiplicity. Let
$F(s)$ be the expected fraction at most $s$. Write the
[two bounds](low-modes.md#the-sharp-and-smooth-laws) as
$F(s)\le72(15s^2+b)^2$ with

$$
b=
\begin{cases}
 N^{-2}+480t & \text{sharp plaquette radius }t,\\
 N^{-2}+240g\sqrt{1232\log 2+
 (14\log 2+12\log(1/g))/N^4} & \text{smooth weight at }\beta=4/g^2 .
\end{cases}
$$

Use the hypotheses there. At $N\to\infty$, with $t\to0$ or $g\to0$
respectively, take $m\to0$ with $b/|m|\to0$. For instance
$|m|=\sqrt b$ works eventually. In this order of scales we obtain
a common inverse-square trace and convergence in mean square summed
over **all lattice displacements**. A product of two propagators
at one lattice step has a strictly positive limit. Its displacement
in physical units tends to zero. These are ultraviolet tests.

## The inverse with a mass

For a singular value $u$ of $D$ the corresponding eigenvalue of
$(D_m^\dagger D_m)^{-1}$ is

$$
v=\frac1{m^2+(1-m^2)u^2}.
$$

Indeed $D+D^\dagger=2D^\dagger D$ gives
$D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D$. Since $0\le u\le1$,
$v\le m^{-2}$ and $u^2v\le1$ even at a zero. Consequently for $r>0$

$$
\begin{aligned}
\frac{\mathbb E\#\{v\ge r\}}{12N^4}
&\le F(1/\sqrt r)\\
&\le 72(15/r+b)^2
\le\frac{32400}{r^2}+144b^2 .
\end{aligned}
$$

For $a>0$ write $(v-a)_+=\max(v-a,0)$. Integrate the first term on
$r>a$ and the second on $0<r\le m^{-2}$. This gives

$$
\frac{\mathbb E\sum_{v\ {\rm eigenvalues}}(v-a)_+}{12N^4}
\le \frac{32400}{a}+\frac{144b^2}{m^2}.
$$

Now $v\le a+(v-a)_+$ and $a+32400/a=360+(a-180)^2/a$.
Taking $a=180$ gives

$$
\boxed{\frac{\mathbb E\operatorname{Tr}(D_m^\dagger D_m)^{-1}}{12N^4}
\le360+\frac{144b^2}{m^2}.}
$$

[Valence.lean](../formal/overlay/Paper/Valence.lean) proves the tail
inequality and the trace bound at each field. For the smooth bound
before expectation, replace $g$ times the square root in $b$ by
$\sqrt{N^{-4}\sum_{p\ {\rm positive\ fine\ faces}}r_p^2}$
in the [pointwise count](low-modes.md), where $r_p$ is the operator
norm distance of the fine plaquette from one. The
proof checks the inverse by multiplication. There is no inverse
assertion at $m=0$.

## The common trace limit

For lattice momentum $p$ let
$B(p)=\sum_{\mu\ {\rm axes}}(1-\cos p_\mu)-1$ and
$R(p)=\sqrt{B(p)^2+\sum_{\mu\ {\rm axes}}\sin^2p_\mu}$.
Both gauge laws give

$$
\boxed{\lim\frac{\mathbb E\operatorname{Tr}(D_m^\dagger D_m)^{-1}}{12N^4}
=\int_{[-\pi,\pi]^4}\frac{2R(p)}{R(p)+B(p)}\frac{d^4p}{(2\pi)^4}.}
$$

First take a continuous function of $D^\dagger D$. The average trace
here and below is divided by $12N^4$. It suffices to treat polynomials.
Indeed the Bernstein polynomial of degree $n$ for a continuous function
on $[0,1]$ is its expectation at the fraction of successes in $n$
independent Bernoulli trials with success probability equal to the
argument. This fraction has variance at most $1/(4n)$. Uniform
continuity on distances at most $\delta$, and probability at most
$1/(4n\delta^2)$ outside, give uniform approximation.

For a fixed polynomial replace the Wilson sign by its
[finite polynomial expansion](regulator.md). The approximation error
tends to zero in operator norm uniformly in the volume and on both
supports. A difference of $r$th powers is a sum of $r$ products with
one difference in each, so the normalized trace error also tends to
zero uniformly.

At fixed truncation each diagonal entry is now a finite sum over
returning paths with bounded spin coefficients. When $N$ exceeds
their maximum length no path can wind. Sort its signed steps by axis,
then cancel inverse pairs. Each exchange of different axes costs
the distance $a_{ij}$ of a translated adjoint matter
plaquette from one, also for inverse steps. The average over all
starting points of any such cost is at most

$$
4\sqrt{\frac1{N^4}\sum_{p\ {\rm positive\ fine\ faces}}r_p^2}.
$$

This tends to zero in expectation by either curvature estimate,
since there are $96N^4$ fine faces on the sharp support and the
[smooth bound](low-modes.md#the-sharp-and-smooth-laws) controls their sum.
The number of exchanges is fixed before the limit. Hence the
difference from the free normalized trace tends to zero. The free
antiperiodic momentum grid gives the Riemann integral of the function
at $(R(p)+B(p))/(2R(p))$. This also shows why a nontrivial Wilson
line around the torus does not spoil the assertion.

In the inverse trace, replace $v$ by $\min(v,a)$. As $m\to0$
the truncated function converges uniformly on $0\le u\le1$ to
$1/\max(u^2,1/a)$. Indeed the map $x\mapsto1/\max(x,1/a)$
has Lipschitz constant $a^2$, and the squared singular value
changes by at most $m^2$. Apply the continuous case at fixed $a$.
The preceding tail bound leaves at most $32400/a$ in the upper
limit of the error.

At zero momentum choose any value for the integrand. For each
axis $i$, the [free dispersion](large-fields.md#free-pfaffian-without-a-volume-dependent-minimum-eigenvalue)
gives $(R+B)/(2R)\ge (1-\cos p_i)/14\ge p_i^2/(7\pi^2)$.
Thus $28\pi^2/|p|^2$ bounds the integrand for $p\ne0$ and
is integrable in four dimensions. Let $a$ tend to infinity.
This proves the box.

## A matrix element at fixed lattice displacement

Fix $z\in\mathbb Z^4$ and a path of signed unit steps from $0$ to $z$.
Let $T(x,x+z)$ transport from $x+z$ back to $x$ along the translated
path, with the antiperiodic signs and the identity on spin. Its
color action is the adjoint action of the two-link products.
Then $D_m^{-1}(x,x+z)T(x,x+z)^\dagger$ acts at $x$. In the
mean square over sites and the gauge law it tends to
$K(z)\otimes1_3$, where $1_3$ acts on color and

$$
K(z)=\int_{[-\pi,\pi]^4} e^{-\mathrm i p\cdot z}
\left(1-\mathrm i\,\frac{\sum_{\mu\ {\rm axes}}\gamma^\mu\sin p_\mu}{R(p)+B(p)}\right)
\frac{d^4p}{(2\pi)^4}.
$$

Here $p\cdot z$ is the Euclidean scalar product. The matrix in
parentheses is the inverse of the [free overlap symbol](flat-modes.md#a-flat-field-on-both-grids).
To specify the mean square, write $\|M\|_{\rm HS}^2=\operatorname{Tr}M^\dagger M$.
The assertion is

$$
\frac1{12N^4}\mathbb E
\sum_{x\ {\rm matter\ sites}}
\|D_m^{-1}(x,x+z)T(x,x+z)^\dagger-K(z)\otimes1_3\|_{\rm HS}^2
\longrightarrow0.
$$

First replace $D_m^{-1}$ by the continuous matrix function
$\min((D_m^\dagger D_m)^{-1},a)D_m^\dagger$, truncating in its
diagonal basis. In a singular decomposition the squared error
per mode is

$$
\left(\sqrt v-\frac{\min(v,a)}{\sqrt v}\right)^2
=\frac{(v-a)_+^2}{v}\le(v-a)_+ .
$$

The sum of the squared errors of the chosen blocks is no larger
than the sum over all matrix entries. The normalized expectation
therefore costs at most $32400/a+144b^2/m^2$.
For fixed $a$ the clipped function converges in operator norm,
uniformly in the gauge field, to
$1/\max(D^\dagger D,1/a)$ multiplied on the right by $D^\dagger$.
This follows from the mass identity and $\|D_m-D\|\le 2|m|$.
An operator error at most $\epsilon$ costs at most $\epsilon^2$
in the displayed mean square, by summing the squares of the
column norms.

Use the same two polynomial approximations as for the trace. Every
surviving path now ends at $x+z$. Once $N$ exceeds the maximal path
length plus the length of the fixed path, appending the reversed fixed
path gives zero net displacement in $\mathbb Z^4$. Each exchange in
the sorting argument costs at most $a_{ij}$ at a translated site.
Its square averaged over sites is at most

$$
\frac{16}{N^4}\sum_{p\ {\rm positive\ fine\ faces}}r_p^2 .
$$

This tends to zero in expectation. At fixed polynomial degree there
are finitely many terms. Apply the triangle inequality in mean square
and use unitarity of every other factor. All seam signs cancel
around a path of zero net displacement. At the free field each
translated, closed path gives the identity on color. Fourier
integration extracts precisely the coefficient of displacement $z$
since a forward shift has multiplier $e^{\mathrm i p_\mu}$.
Remove the polynomial approximations at fixed $a$. Then remove $a$
using the tail estimate and the square integrability of the free
inverse, proved by the trace integral.

## All displacements at once

Take integer representatives $-N/2\le z_i<N/2$ in each direction.
For every $z$ use a fixed path of unit steps as above. Extend the
transported inverse block by zero outside this box. Then

$$
\boxed{\frac1{12N^4}\mathbb E
\sum_{\substack{x\ {\rm matter\ sites}\\z\in\mathbb Z^4\ {\rm displacements}}}
\|D_m^{-1}(x,x+z)T(x,x+z)^\dagger-K(z)\otimes1_3\|_{\rm HS}^2
\longrightarrow0 .}
$$

Indeed the squared norm of the first term, summed and averaged as
in the box, is exactly the inverse trace above. Each ordered pair of
sites occurs once and the transport is unitary. For the second term
the same squared norm is

$$
\frac14\sum_{z\in\mathbb Z^4\ {\rm displacements}}\|K(z)\|_{\rm HS}^2
=\int_{[-\pi,\pi]^4}\frac{2R(p)}{R(p)+B(p)}\frac{d^4p}{(2\pi)^4}.
$$

For a trigonometric polynomial the equality between the sum of the
squared coefficients and the integral of the square follows by
integrating the exponentials in pairs. The clipped polynomials
used above converge in mean square to the free inverse. Their
coefficient arrays are therefore Cauchy in the sum of squares.
Each coefficient converges to the integral defining $K(z)$, which
proves the equality. The factor $1/4$ comes from the three colors
and the normalization $1/12$.

On any fixed finite set of displacements the squared difference tends
to zero by the preceding calculation. Subtract its two separate
squared norms on this set from their full sums. It follows that the
two tail norms squared have the same limit. The squared difference
on the tail is at most twice the sum of these two squares. Increasing
the finite set to $\mathbb Z^4$ proves the box. The path choices may
even change with $N$ at remote displacements if each fixed path is
eventually unchanged.

## A nonzero test with opposite chiralities

Symmetry gives $K(0)=1$. At a positive unit step $e_i$, the
sine term on axis $i$ is the only term left. For the common
positive coefficient $c$ one obtains

$$
\begin{aligned}
K(e_i)&=-c\,\gamma^i,\qquad K(-e_i)=c\,\gamma^i,\\
c&=\int_{[-\pi,\pi]^4}\frac{\sin^2 p_i}{R(p)+B(p)}\frac{d^4p}{(2\pi)^4}
=\frac14\int_{[-\pi,\pi]^4}(R(p)-B(p))\frac{d^4p}{(2\pi)^4}.
\end{aligned}
$$

The last equality follows by summing over the four axes. Since
$R+B\le14$, strictly on a set of positive measure with nonzero
sine, $c>1/28$. The mean of $B$ is three. The mean of $R^2$
is $1+2\cdot6=13$ by the free dispersion. Cauchy's inequality is
strict for the nonconstant $R$, so $c<(\sqrt{13}-3)/4$.

Let $P_\pm=(1\pm\gamma_5)/2$ act on spin and trivially on color.
Use the reverse path for the second inverse. The transports
cancel in the trace. Cauchy's inequality applied to the two
mean-square convergences gives

$$
\begin{aligned}
&-\frac{\mathbb E}{12N^4}
\sum_{x\ {\rm matter\ sites}}\operatorname{Tr}
 [P_+D_m^{-1}(x,x+e_i)P_-D_m^{-1}(x+e_i,x)]\\
&\qquad\longrightarrow
\frac{c^2}{4}\operatorname{Tr}_{\rm spin}(P_+\gamma^iP_-\gamma^i)
=\frac{c^2}{2}>\frac1{1568}.
\end{aligned}
$$

Indeed $\gamma^iP_-=P_+\gamma^i$, $(\gamma^i)^2=1$ and
$\operatorname{Tr}_{\rm spin}P_+=2$. This test uses a product of
measured inverses. The [actual bilinear pair](chiral-weights.md)
uses an undivided Berezin integral and includes contact terms.
Its [sum over displacements](susceptibility.md) has an unconditional
lower bound from this calculation.

## Which derivative was computed?

With the [charge conjugation matrix](sources.md) $C$ of the lattice
action, the logarithmic derivative of the absolute Pfaffian at each
background is

$$
\frac{1}{12N^4}\frac{d}{dm}\log|\operatorname{Pf}(CD_m)|
=\frac{m}{2(1-m^2)}
 \left(\frac{\operatorname{Tr}(D_m^\dagger D_m)^{-1}}{12N^4}-1\right)
\qquad (0<|m|<1).
$$

Indeed the absolute Pfaffian is the fourth root of
$\det(D_m^\dagger D_m)$, and
$\partial_m[m^2+(1-m^2)u^2]=2m(1-u^2)$.
The expectation of this derivative divided by $m$ thus tends to
one half of the free integral minus one half. There is no derivative
of the gauge probability. The vacuum mass stays
zero. The renormalized physical sources of Step 14 remain open.
