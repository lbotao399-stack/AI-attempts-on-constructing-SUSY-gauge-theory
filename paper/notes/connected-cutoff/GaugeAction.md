# Exact SU(2) gauge conversion for Step 14

Take the bare gauge factor in [Paper.Flow](../../../formal/overlay/Paper/Flow.lean).
The port defines its action in YM/CF/Vale/Bob.lean. Lines 13 and 14 subtract
the weighted curvature residual from the Wilson energy, then average with
the charge-conjugate field. The two expressions bareRen and bareGauge in
[FlowAction.lean](FlowAction.lean) spell out those right hand sides. The
replay checks the two source file hashes. Its imports include the actual
curvature, Taylor coefficient, clipping, residual, conjugation and transport
definitions. The replay of this component does not import the whole flow.

## Curvature and Taylor coefficient

Write $U=a\,1+i\vec v\cdot\vec\sigma$ in the fundamental representation,
where $a^2+|\vec v|^2=1$. The port price is $s=1-a$ and its chord is the
Hilbert–Schmidt norm of $U-1$ divided by $\sqrt{2}$. For SU(2),

$$
(U-1)^*(U-1)=2-U-U^*=2s\,1,\qquad
\mathrm{chord}(U)^2=\|U-1\|_{\rm op}^2=2s .
$$

The skew part $Y=(U-U^*)/2=i\vec v\cdot\vec\sigma$ already belongs to
the Lie algebra. In the port's physical color norm its coordinate $K$ satisfies

$$
\|K\|^2=-\tfrac12\operatorname{ReTr}Y^2=|\vec v|^2
=1-(1-s)^2=s(2-s).
$$

[CurvatureSU2.lean](CurvatureSU2.lean) proves this globally. The inverse
chart used by WilsonStartup.inK is only needed at zero. Along the ray
$t x$, let $w(t)$ be the recovered price. Then $w(0)=0$ and for sufficiently
small nonzero $t$ one has

$$
t^2\|x\|^2=w(t)(2-w(t)),\qquad
\frac{w(t)-t^2\|x\|^2/2}{t^4}
=\tfrac12\left(\frac{\|x\|^2}{2-w(t)}\right)^2
\longrightarrow \frac{\|x\|^4}{8}.
$$

[Fourth.lean](Fourth.lean) identifies this limit with the port's actual
fourth tensor on the diagonal. The finite Taylor remainder is bounded by
$C\|tx\|^5$ locally, so division by $t^4$ leaves an error at most
$C|t|\|x\|^5$. The residual at **any** plaquette follows from this tensor,

$$
\begin{aligned}
\mathrm{surplus}(U)
 &=s-\frac{s(2-s)}2-\frac{s^2(2-s)^2}{8}\\
 &=\frac{s^2}{2}-\frac{4s^2-4s^3+s^4}{8}
 =\frac{s^3(4-s)}8 .
\end{aligned}
$$

Complex conjugation preserves $s$, hence the charge-conjugate average gives
the same sum. With $d$ the direct coefficient of the clip, the real-trace
profile at $z=\operatorname{ReTr}U$ is therefore

$$
f(z)=1-z/2-(1-d)\frac{(1-z/2)^3(4-(1-z/2))}{8}.
$$

The exponential of minus the total action equals the product of the
plaquette exponentials, including the field-independent part.
[FaceMask.lean](FaceMask.lean) identifies the two traversals, closed masks
and restricted product Haar probabilities. [HardAction.lean](HardAction.lean)
proves existence of the sharp integral with this profile. The parameter
zero in its Wilson factor prevents counting the trace term twice.

## What the bounds control

On a face with chord at most $t$, the price is nonnegative and at most $t^2/2$.
Consequently

$$
0\le \mathrm{surplus}(U)\le \frac{s^3}{2}
\le \frac{t^4}{8}s\le \frac{t^6}{16}.
$$

For $d\le1$, if $E$ denotes the Wilson energy and $S$ the port action,
summing the relative bound gives

$$
\left(1-\frac{(1-d)t^4}{8}\right)E\le S\le E .
$$

The comparison concerns the same hard mask on both sides. On the doubled
lattice it leaves the target massless Berezin law unchanged. It does not
identify the occupied state in the port, control the change of the smooth
regulator, or bound signed connected correlation sums.

For the scale radius $t_j=x_j^{-1/2}\exp((\log\log x_j)^2)$ in the
article, [ScaleSum.lean](ScaleSum.lean) proves $\sum_j x_jt_j^6<\infty$
whenever eventually $x_j\ge c j$ for a fixed $c>0$. This estimate is
per face. Counting all faces separately would introduce $6(2N)^4$.

## Oriented vacuum bound

[VacuumBounds.lean](VacuumBounds.lean) proves a comparison independent of the
number of faces. Let $Z_W(\beta,t)$ use the hard mask and the action
$\beta E$, and let $Z_S(\beta,t)$ use the same mask with $\beta S$.
Both include the target Berezin integral divided by massIntegral. In this
convention the constant in $E=\sum_p (1-\operatorname{ReTr}U_p/2)$ stays
inside $Z_W$. Dropping it when changing $\beta$ would change the inequality.

For $\beta\ge0$, $0<d\le1$ and $0<t\le1/2000$,

$$
Z_W(\beta,t)\le Z_S(\beta,t)
\le Z_W\!\left(\beta\left[1-(1-d)t^4/8\right],t\right).
$$

On the collar, Step 03 gives a nonnegative Pfaffian in the fixed orientation.
Off the collar all weights vanish. This allows pointwise order to pass through
the integral without inverting a fermion matrix or requiring strict positivity
at each configuration. For $\beta=x_j$ and $t=t_j$, the same choice of
parameters as in the single-face sum yields the eventual bound

$$
0\le x_j-x_j[1-(1-d)t_j^4/8]
\le \tfrac18 x_j x_j^{-5/3}=\tfrac18 x_j^{-2/3}
$$

uniformly in $d$. The width in inverse coupling tends to zero. An extensive
free energy may still vary across that interval. A comparison of normalized
signed marks requires a separate connected estimate.
