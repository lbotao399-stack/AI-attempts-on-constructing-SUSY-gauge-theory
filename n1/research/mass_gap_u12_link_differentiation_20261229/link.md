# Differentiating the physical link integral

## A genuine orbit

Fix the side, parameters and seam. On a chosen bond $e$ use the original
anti-Hermitian colour basis matrix $T_a$, $a=0,1,2$. Set
$$
 g_t(e)=\cos(t)I+\sin(t)T_a,\qquad g_t(k)=I\quad(k\ne e),\qquad U_t=g_t U.
$$
[WardRotor](WardRotor.lean) and [WardAxes](WardAxes.lean) prove the group
law, unitarity, determinant one, the tangent and its nonvanishing at $e$.
In particular the normalization is the one in `colorBasis`, with
$T_a^2=-I$. A conversion to a half-generator rescales the entire derivative.
The other lemmas work for any `LinkRotation` with its stated orbit and
matrix tangent. They never differentiate an ambient unconstrained link.

For a scalar or finite-dimensional read $F$ let $\dot F(U)$ be the
derivative along this orbit at zero. The predicate `Along` in
[WardLinkFlow](WardLinkFlow.lean) requires continuity of $F$ and $\dot F$
at the given point, with actual derivative identities in a neighborhood.
When it holds everywhere, the group law moves each derivative at time $t$
to the derivative at zero at $U_t$. Continuity on the compact link group
bounds the derivative by a constant. Differentiation under product Haar is
then justified by the parametric integral theorem. The integral of $F(U_t)$
is constant by left invariance, hence
$$
 \int \dot F(U)\,dU=0 .
$$
See [WardHaar](WardHaar.lean) and [WardEquations](WardEquations.lean).
Compactness here is at fixed cutoff. The resulting bound can grow with it.

## The support of the gauge density

Let $w$ be `gaugeDensity`. For each plaquette matrix $P$ the factor is
$$
 e^{(\beta/2)\operatorname{Re}\operatorname{tr}P}
 \int_{\mathrm{SU}(2)} b(v)b(P^*v)\,dv .
$$
For the fundamental matrix argument $A$, $b(A)$ is the smooth function
$\exp(-1/s)$ on $s>0$ and zero on $s\leq 0$, with
$s=1-240^2(2-\operatorname{Re}\operatorname{tr} A)$.
The map from group elements to fundamental matrices is understood in this
formula. [WardFiber](WardFiber.lean) differentiates under the compact
auxiliary integral with the second coordinate held fixed.
[WardCollar](WardCollar.lean) applies this to the original bump and
[WardDensity](WardDensity.lean) takes the actual product over positive
plaquettes. The derivative at a zero of $w$ is zero by the minimum
principle. No logarithmic derivative or assumption on $1/w$ enters.

## The original Wilson sign

Let $H$ be the finite Hermitian Wilson matrix, with the prescribed AP seam.
Write $S(H)=I-H^2/256$. The literal definitions are
$$
 P(H)=\frac{H}{16}\sum_{k\ge0}c_k S(H)^k,\qquad
 c_0=1,\qquad c_{k+1}=\frac{k+1/2}{k+1}c_k,\qquad
 D=\frac{I+\Gamma P(H)}2.
$$
The coefficient bound $0\le c_k\le1$ puts the operator power series radius
at least at one in the matrix operator norm. The Banach-algebra series is
analytic for $\|S(H)\|<1$. Composition with the polynomial $S$ proves
real differentiability of the actual expression there. See
[WardSeries](WardSeries.lean) and [WardPolarity](WardPolarity.lean).
This argument works at spectral collisions. It needs no differentiable
choice of eigenvectors.

The admission estimate gives $\|S(H(U))\|\le 1023/1024$ whenever
$w(U)\ne0$. If $\|S(H(U))\|\ge1$, continuity of the Wilson matrix and
the norm gives a neighborhood with $w=0$. On the intervening open set
[WardWilson](WardWilson.lean) establishes `Along` for the actual
adjoint shift, Wilson matrix and overlap. [WardCutoff](WardCutoff.lean)
also obtains continuous representatives on the gauge support by a cutoff
equal to one up through $1023/1024$ and zero from $2047/2048$ on.
This latter device concerns admissibility of the reads. It does not
replace the matrix in the derivative formula.

## Zeros of the two factors

At $w=0$ inside the open ball the product rule and $\dot w=0$ give a
zero weighted response. At the remaining points the whole weighted read
is locally zero. The Gaussian on the open ball is a finite polynomial,
even at a rank change. [WardUndivided](WardUndivided.lean) and
[WardCenteredLink](WardCenteredLink.lean) thus supply an everywhere
defined continuous weighted response and derivative. A **Pfaffian** zero
alone provides no such vanishing of the response. The [exterior calculation](assembly.md)
retains the corresponding minors.
