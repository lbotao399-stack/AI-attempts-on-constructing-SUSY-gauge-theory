# A cost forced by the Wilson operator

Take even $n\ge4$ and $s=12n^4$ slots. Put $H=\Gamma X$ for the
Hermitian Wilson kernel, $S=\operatorname{sign} H$ and
$D=(1+\Gamma S)/2$. All pointwise estimates below use an active
field. Write $\|A\|_2^2=\Re\operatorname{tr}(A^\dagger A)$.

## A volume lower bound on the missing spectral weight

The [skew part of $X$](WilsonHops.lean) is a sum of eight signed
unitary spin shifts. [Their supports](Stencil.lean) at a given
site are distinct when $n\ge4$. This includes hops through the
antiperiodic seams. [Orthogonality](OrthogonalSum.lean) therefore gives

$$
 \|X^\dagger-X\|_2^2=8s .
$$

The step would fail at $n=2$, where forward and backward hops
have the same neighbor. The [commutator identity](Chirality.lean)
uses $HS=SH$ to write $X^\dagger-X=A-A^\dagger$ for
$A=H(\Gamma-S)$. Since $\Gamma-S=2\Gamma(1-D)$ and the
original admitted norm bound gives $\|H\|_{\rm op}^2\le199/4$,
[the comparison](Commutator.lean) becomes

$$
 8s\le4\|A\|_2^2\le796\,\|1-D\|_2^2.
$$

Using $D+D^\dagger=2D^\dagger D$ and the spectral decomposition,
[TraceDeficit](TraceDeficit.lean) and [Missing](Missing.lean) prove

$$
 W:=\sum_i(1-\lambda_i)=\|1-D\|_2^2
 \ \ge\ \frac{24}{199}n^4 .
$$

## Successive coefficients

Let $P=P_U$ be the unnormalized [polynomial](contacts.md).
Write $x_i=\lambda_i$, $u_i=1-x_i$, $f_i=x_i+u_iX^2$.
For every spectral slot there is a polynomial $F_i$ with
nonnegative real coefficients satisfying

$$
 f_i F_i=u_i X^2P.
$$

At a zero mode use $F_i=P$ and at a unit mode use $F_i=0$.
For an interior mode $f_i$ divides $P^4$. Its two roots are
distinct, opposite and nonzero. [Both divide $P$](ModeFactor.lean)
in the sense that their two linear factors divide together.
After removal of the quadratic the remaining polynomial still
has the same root and reflection properties, with nonnegative
orientation at one. This proves [positivity of $F_i$](Indicator.lean).
There is no division by $P(0)$.

At $0<m\le1$, $F_i(m)=P(m)u_i m^2/f_i(m)$.
[Logarithmic differentiation](PressureSlope.lean) of the fourth
power on this interval, followed by
[polynomial uniqueness](Modes.lean), gives
$\sum_i F_i=2X P'$. At degree $j+2$ the first identity yields

$$
 u_i [X^j]P
   =x_i[X^{j+2}]F_i+u_i[X^j]F_i
   \le [X^{j+2}]F_i+[X^j]F_i .
$$

[Sum over slots](CoefficientFloor.lean) and use the lower bound
on $W$. With $q=12n^4/199$ and $c_j=[X^j]Z/Z(0)$,
[the integrated inequality](MomentFloor.lean) is

$$
 (q-j)c_j\le (j+2)c_{j+2},
 \qquad B_{j+2}\ge(j+1)(q-j) B_j .
$$

The right inequality uses the real ordered moments
$B_j=j!c_j$. It proves $B_2\ge q$ from $B_0=1$.
[Iteration](Window.lean) gives a product of the displayed
factors. [Every even order up to $q$](WindowParity.lean)
is strictly positive. The odd sequence in that window is
strictly positive if the [two-mode criterion](rank.md) holds.
The implication for odd orders is one way. A first odd order
larger than one can come from a different nullity.

At all sufficiently large physical periods the second moment
alone eventually exceeds $2!\,(a^{-b})^2$ for every integer
$b\le2$ by [VolumeCost](VolumeCost.lean). This statement uses
the unit prefactor convention in the test. Constants depending on
the physical period would change the borderline exponent test.

## A cost for the integrated vacuum

For $0\le t\le m\le1$, each $f_i(m)\le1$ and
$f_i(t)=f_i(m)-(m^2-t^2)u_i$. The elementary exponential bound
therefore gives
$f_i(t)\exp((m^2-t^2)u_i)\le f_i(m)$, including $f_i(t)=0$.
[Multiply the factors](VolumeFactor.lean), take fourth roots
and [integrate](VolumeWeight.lean) with the positive orientation,

$$
 Z(m)\ge\exp\big(6 n^4(m^2-t^2)/199\big)\,Z(t).
$$

In particular $Z(m)/Z(t)\le a^{-k}$ forces
$6L^4(m^2-t^2)/199\le a^4 k\log(1/a)$
by [RateBarrier](RateBarrier.lean). With $t=0$ any
[reference with a polynomial ratio bound](Necessary.lean) must be smaller
than $a^{2-\epsilon}$ eventually for every fixed $\epsilon>0$.
If $m=a\rho\le1$ with $\rho\ge0$ and $\rho^2\ge a$,
[the ratio exceeds every fixed power](FastRatio.lean) of $1/a$.
This conclusion concerns the unnormalized vacuum ratio. It does
not preclude cancellations in a normalized observable.
