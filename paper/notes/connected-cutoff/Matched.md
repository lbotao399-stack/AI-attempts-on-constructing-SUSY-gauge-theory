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
