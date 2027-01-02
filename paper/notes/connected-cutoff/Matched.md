# A summable single-link comparison on the prescribed trajectory

Fix an admissible smooth cutoff $w(g)=k(\operatorname{Re}\operatorname{tr} g)$
and the clip $D$ of the hard flow. Write $b$ for the actual hard
Wilson coefficient, $x$ for the expected coefficient at this scale and
$t=x^{-1/2}\exp((\log\log x)^2)$. The matched interval is $x/2\le b\le 2x$.
Use the hard coefficient without changing it. The smooth coefficient is
$b-d$, where

$$
d=2(\log k)'(2).
$$

[CoreTaylor](CoreTaylor.lean) only differentiates $\log k$ around $2$,
where $k(2)>0$. There is no logarithm of a cutoff at a forbidden field in
the comparison. The identity $s=\mathrm{size}(g)^2=2-\operatorname{Re}\operatorname{tr}g$
gives
$$
\left|\log\frac{w(g)}{w(1)}+\frac d2s\right|\le C s^2
$$
for sufficiently small $s$. For comparison inside $s\le t^2$, divide
the smooth face weight by its value at the identity. This leaves every
normalized star unchanged by [CoreRatio](CoreRatio.lean). The two
resulting profiles there are
$$
F(g)=e^{-(b-d)s/2}\frac{w(g)}{w(1)},\qquad
G(g)=\exp\left(-b\left[\frac s2-(1-D.\mathrm{direct})
               \frac{(s/2)^3(4-s/2)}8\right]\right).
$$

Outside that ball $G=0$ and $F$ retains the same formula.
[CoreLocal](CoreLocal.lean) bounds the absolute log ratio inside by
$C t^4+3x|1-D.\mathrm{direct}|t^6/16$.
Since $xt^2\ge 1$ eventually and $xt^6\to0$, this gives
$|F-G|\le C_1xt^6 F$ on the ball. The constant depends only on the
fixed cutoff and clip.

[CoreHaar](CoreHaar.lean) uses the ambient eight-dimensional Haar packing
estimate on a ball of radius $a/\sqrt{2x}$ with $a>0$ fixed. It gives
$\int F^6\ge B(2x)^{-4}$ for some $B>0$. On the complement of the hard
ball [CorePoint](CorePoint.lean) bounds $|F-G|^6$ by
$M\exp(-3(b-d)t^2)$. The bound $xt^2\ge(\log x)^2$ in
[CoreTail](CoreTail.lean) and $b-d\ge x/4$ yield
$$
M\exp(-3(b-d)t^2)\le (xt^6)^6 B(2x)^{-4}.
$$
[CoreIntegral](CoreIntegral.lean) and [CoreMatch](CoreMatch.lean)
therefore give $\|F-G\|_6\le (C_1+1)xt^6\|F\|_6$.

[CoreNorm](CoreNorm.lean) bounds the change of the unit profiles by
$2\|F-G\|_6/\|F\|_6$. The six-factor inequality now gives
[CoreStar](CoreStar.lean)
$$
\left|\mathrm{starRatio}_{b-d,w}(y,U)-
      \mathrm{starRatio}_{0,\mathrm{actionCutoff}(t,b,\mathrm{flowAction}(D))}(y,U)\right|
\le 12(C_1+1)xt^6.
$$

[CoreMonth](CoreMonth.lean) takes $x$ at each depth from the native
schedule. The first field of `Month.boot` identifies the radius exactly.
The upper bounds form a summable sequence, uniform over all matched
coefficients, schedules, lattice sizes, sites and exterior fields at each
depth. This estimate compares one effective interaction. Summability
over depths does not by itself control a product over the sites at one
depth. A comparison for connected marked readings still has to control
the change of the bulk factors and the response to changes at all sites
relative to the compensated vacuum.

## Derivative estimates on a healthy face

For $s=\mathrm{size}(g)^2$, write $F_0(s)$ for the part of the log of the
fixed cutoff left after subtracting its constant and linear terms in $s$.
[PriceExtend](PriceExtend.lean) constructs a globally smooth extension by
putting a smooth positive floor under the argument of the logarithm.
For some $\eta>0$ it agrees with the actual expression on $s<\eta$,
$$
F_0(s)=\log w(g)-\log w(1)+\tfrac d2s,\qquad F_0(0)=F_0'(0)=0.
$$
[PriceShift](PriceShift.lean) proves that this same $d$ satisfies the
hypothesis of the single-link comparison. Changing the log extension
away from the identity has no effect on the formula inside that ball.

The correction for one healthy face $p$ with ordered plaquette $g$ is
$$
F_0(s)-b(1-D.\mathrm{direct})\left(\frac{s^3}{16}-\frac{s^4}{128}\right).
$$
The exponential of the correction times the hard weight equals the
smooth weight divided by its value at the identity. The sign follows by
using the hard coefficient $b$ and smooth coefficient $b-d$ throughout.
[PriceMatched](PriceMatched.lean) uses the actual links and the signed
Wilson residual. The equality concerns the interior side of the hard
wall, including its boundary when $t^2<\eta$.

[PriceFlat](PriceFlat.lean) proves vanishing through order three by the
chain rule. For every partition of fewer than four derivatives, the
outer coefficient vanishes or some block has size one. In the latter
case the first derivative of the squared chord vanishes at its minimum.
[PriceFace](PriceFace.lean) transfers this calculation to the native
increment chart. [PriceCorrection](PriceCorrection.lean) includes the
Wilson residual. The correction is local and gauge invariant, and its
quadratic coupling projection vanishes.

[PriceJet](PriceJet.lean) and [PriceSpin](PriceSpin.lean) retain the order
of the left derivatives. The matrix of the plaquette minus the identity
is an affine coordinate for reconstructing the first link with the three
other links held fixed. [PriceScale](PriceScale.lean) and
[PriceTaylor](PriceTaylor.lean) use compactness in those other links and
in the direction variables. At derivative order $j$ the estimate supplies
$t^{\max(4-j,0)}$ from the plaquette and $t^j$ from the directions. For
$t\le1$ their product is bounded by $t^4$. [PriceBudget](PriceBudget.lean)
uses only the four edge restrictions of the native directions. The
argument applies to wrapping edges as well.

With fixed order and power the full face cost is bounded by
$$
A t^4 + B\,|b(1-D.\mathrm{direct})|\,t^5 .
$$
[PriceDecay](PriceDecay.lean) and [PriceMonth](PriceMonth.lean) compare
this with the prescribed smallness at the previous level. For $0<D.\mathrm{direct}\le1$
and $x/2\le b\le 2x$, the cost divided by that smallness is bounded
eventually by $A x^{-2/3} + 2B x^{-1/12}$. This holds for every fixed
smooth cutoff, without analyticity at the identity.

These estimates apply to the smooth germ in the small-field region.
They leave the probability of crossing the moving hard wall and the
propagation of connected marked responses through the sequence of
block maps to be treated separately.
