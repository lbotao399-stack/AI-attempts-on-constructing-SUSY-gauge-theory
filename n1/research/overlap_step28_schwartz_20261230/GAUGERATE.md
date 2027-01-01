# The zero-temperature limit of the conditional gauge integral

[Tree measure](TREEHAAR.md) · [Uniform classical comparison](COLD.md) · [Uniform Haar bounds](GIBBS.md) · [Joint Wilson limit](INTEGRATED.md) · [Joint estimate](THERMAL.md) · [Concentration](LAPLACE.md) · [Nonlinear extrema](OPTIMUM.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

Fix any period $N$ and any paper cutoff $c$. Write $D_{\beta,c}(V)$
for the actual gauge density after integration over the fine links
at fixed coarse field $V$. This includes the original Wilson
normalization. Define
\[
 R_{\beta,c}(V)=\frac4\beta
      (\log D_{\beta,c}(1)-\log D_{\beta,c}(V)).
\]
The following statements supply the positivity hypotheses whenever
the logarithms are used.

## Cutoff support

Set $A(V,F)=S_W(\operatorname{fill}(V,F))/4$ and
$q(V,F)=W_{0,c}(\operatorname{fill}(V,F))$ in the tree coordinates.
The [support criterion](ChargeLimit/GaugeRateBottom.lean) says that
$D_{\beta,c}(V)>0$ at any real $\beta$ exactly when some $F$ has
$q(V,F)>0$. On this set [`rate_limit`](ChargeLimit/GaugeRateLimit.lean)
proves
\[
 \lim_{\beta\to+\infty}R_{\beta,c}(V)=4 b(V),
 \qquad b(V)=\inf_{q(V,F)>0} A(V,F).
\]
The infimum is over strict positivity. It need not be attained by a
positive-weight field for this conclusion. If the positive set is
empty, the density vanishes identically and the result makes no
claim about its logarithm.

For the proof, subtract the common Wilson constant and write
$Z_\beta(V)=\int q(V,F)e^{-\beta A(V,F)}\,dF$.
For every $b'>b(V)$, [the two bounds](ChargeLimit/GaugeRateBounds.lean)
give a $d>0$ independent of $\beta\ge0$ such that
\[
 d\, e^{-\beta b'}\le Z_\beta(V)
    \le Z_0(V)e^{-\beta b(V)} .
\]
The lower estimate uses one positive neighborhood with $A<b'$.
The cold fiber has $b(1)=0$.

## Agreement with the global minimum near one

The [small-action window](ChargeLimit/GaugeRateSmall.lean) supplies
a single $\delta(c)>0$ valid for every period. If
$m(V)=\min_{BU=V} S_W(U)<\delta(c)$, every minimizing field has
strictly positive weight at every real $\beta$. Each nonnegative
face energy is bounded by the total, and continuity in the trace
with $c(1)>0$ finishes this assertion. Thus $4b(V)=m(V)$.
The threshold is on the **total** action. At each fixed period the
continuous section $V\mapsto\operatorname{fill}(V,1)$ puts a whole
neighborhood of one in this regime.

For any physical coarse path $P(t)$ based at one with entrywise
velocity $A$ in the three $-i\sigma_a/2$ coordinates,
[`inner` and `ordered`](ChargeLimit/GaugeRateCold.lean) prove
\[
 \lim_{t\to0,\ t\ne0}\lim_{\beta\to+\infty}
        \frac{R_{\beta,c}(P(t))}{t^2}
   =\lim_{t\to0,\ t\ne0}\frac{m(P(t))}{t^2}
   =\frac14\sum_a K(A^a).
\]
Every inner limit sufficiently near zero exists. This uses the
[actual minimizing-selection theorem](OPTIMUM.md). The order of
limits matters in this proof. The fixed-field comparison constants
can degenerate as $V$ changes. A [separate argument](THERMAL.md)
handles a translated integral with the prescribed first and second
variations and first-order cancellations. This result concerns the gauge
density before multiplying by the signed gluino factor.
