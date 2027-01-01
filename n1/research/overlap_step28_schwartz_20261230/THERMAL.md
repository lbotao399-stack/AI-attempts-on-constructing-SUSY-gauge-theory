# Joint small-field and low-temperature estimate

[Actual Wilson limit](INTEGRATED.md) · [Gauge rate](GAUGERATE.md) · [Concentration](LAPLACE.md) · [Extrema](OPTIMUM.md) · [Verification](VERIFY.md)

This is the general estimate used to pass from a translated integral
to the two-parameter limit. Its hypotheses are recorded by
[`Phase`](ChargeLimit/ThermalVariation.lean), [`Expansion`](ChargeLimit/ThermalExpansion.lean)
and [`Represents`](ChargeLimit/ThermalLog.lean). Fix $N,c$. Use
$a(F)=A(1,F)$, $q_0(F)=q(1,F)$ and $Z_0=Z_\beta(1)$ as in
[the gauge rate](GAUGERATE.md). All averages below are conditional
on this cold coarse field. Write
\[
 Lf=Z_0^{-1}\int f e^{-\beta a}\,dF,\quad
 Hf=Z_0^{-1}\int f e^{-\beta a/2}\,dF .
\]
In particular $Lq_0=1$.

## Precise inputs and conclusion

Suppose a choice of Haar coordinates over a coarse path $P(t)\to1$
gives a translated action and nonnegative cutoff product
\[
 a_t=a+\kappa t^2+t(l+t b_t),\qquad q_t=q_0+t j+t^2 h_t.
\]
The inputs are joint continuity of all displayed coefficients,
$l(1)=b_0(1)=0$, and the exact identities $Lj=L(q_0 l)=0$ for
each $\beta$. For every $\eta>0$ assume that $a_t\ge(\kappa-\eta)t^2$
uniformly in the free field for sufficiently small $t$.
The integral identity is exactly
\[
 Y=L(q_t e^x)=e^{\kappa\lambda}Z_\beta(P(t))/Z_0,\qquad
 \lambda=\beta t^2,\qquad x=-\beta t(l+t b_t).
\]
Then [`Expansion.joint`](ChargeLimit/ThermalLog.lean) gives
\[
 \lim_{(\beta,t)\to(+\infty,0),\,t\ne0}
       R_{\beta,c}(P(t))/t^2=4\kappa .
\]
The filter is the product of the two filters. Any pair of sequences
approaching these limits is allowed, even if $\lambda$ has no limit.

## Why a bound proportional to $\beta t^2$ is possible

**Stationarity.** In the lower bound on $a_t$, take
$t=-l(F)/(4\eta)$ close to the cold field. There $b_t\le\eta$, so
$l^2\le8\eta a$. Thus [`Phase.stationary`](ChargeLimit/ThermalVariation.lean)
gives $l^2=o(a)$ and [`absorb`](ChargeLimit/ThermalAbsorb.lean)
gives $|x|\le\beta a/2+\epsilon\lambda$ for every $\epsilon>0$
and sufficiently small $t$. Away from the cold field the latter
uses compactness and the absence of other zeros on the slice.

**Concentration.** For any jointly continuous family $f_t$,
[`Joint.mean_limit`](ChargeLimit/ThermalMean.lean) gives
$Lf_t\to f_0(1)/q_0(1)$. The [half-temperature estimates](ChargeLimit/ThermalHalf.lean)
use the same denominator. They give $H(b_t^2)\to0$ and
$\beta H(l^2)\to0$. The scaled vanishing uses stationarity.

**Linear terms.** Put $M=Lq_t$ and $B=L(q_t(1+x))$.
The two cancellations give the [exact formula](ChargeLimit/ThermalLinear.lean)
\[
 B=1+\lambda\{ Lh_t/\beta-L(q_t b_t+(j+t h_t)l)\}.
\]
The braces tend to zero and $M\to1$.

**Logarithm.** The tangent at $-2\epsilon\lambda$ gives
$Y\ge e^{-2\epsilon\lambda}(B+2\epsilon\lambda M)$.
For the other direction, $e^x\le1+x+x^2 e^{|x|}$ and
$\lambda\le e^{\epsilon\lambda}/\epsilon$. If $q_t\le C$,
the [integrated remainder](ChargeLimit/ThermalUpper.lean) satisfies
\[
 Y-B\le 2C\lambda e^{2\epsilon\lambda}
    (\beta H(l^2)+ H(b_t^2)/\epsilon).
\]
Consequently for each fixed $\epsilon>0$ one eventually has
$e^{-2\epsilon\lambda}\le Y\le e^{4\epsilon\lambda}$.
Dividing $\log Y$ by $\lambda$ now works even for arbitrarily
small nonzero $\lambda$. No bound uniform in $N$ is asserted.

## Taking the field limit first

The same hypotheses give a numerical coefficient at **every**
fixed $\beta>0$. Use the [continuous divided difference](ChargeLimit/ResponseContinuous.lean)
of the exponential, with value $1/2$ at zero. Writing
$Y(t)=1+\beta t^2 C_\beta(t)$, [`exact_relative`](ChargeLimit/ResponseRatio.lean)
constructs $C_\beta$ continuous through the origin. In terms of
the data above, [`fluctuation`](ChargeLimit/ResponseFluctuation.lean)
gives
\[
 C_\beta(0)=Lh_0/\beta - L(q_0 b_0+j l)
              +(\beta/2)\mathbb E_\beta(l^2).
\]
Here $\mathbb E_\beta(l)=0$. Even the last term tends to zero by
scaled vanishing of $l^2$. In particular $C_\beta(0)\to0$.

[`small_field`](ChargeLimit/ResponseReversal.lean) gives the exact
fixed-temperature limit $4(\kappa-C_\beta(0))$ for the gauge rate
divided by $t^2$. For $\kappa=\sum_a K(A^a)/16$ and a path with
physical tangent $A$, `agree` gives the joint limit and both iterated
limits $\sum_a K(A^a)/4$, under the stated representation hypotheses.
