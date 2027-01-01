# Integrated cost versus the global classical minimum

[Construction](CONSTRUCTION.md) · [Varying period](JOINT.md) · [Haar estimates](GIBBS.md) · [Stationary extrema](GLOBALGAP.md) · [Fixed-period limits](GAUGERATE.md) · [Verification](VERIFY.md)

Let $M(V)=\sum_e\|V_e-1\|_{\rm op}^2$, let $D_\beta$ be the actual
conditional Wilson density, and let $S_{\min}(V)$ be the global minimum
of $4\,\mathrm{Force.action}$ at prescribed two-link product $V$.

For each paper cutoff, [`Gibbs.classical_bound`](ChargeLimit/ColdBound.lean)
provides positive constants $\varepsilon,K$ and a lower threshold on
$\beta$, **all independent of the period**. If $M(V)<\varepsilon$ then
$D_\beta(V)>0$ and

$$
 \left|\frac4\beta\left(\log D_\beta(1)-\log D_\beta(V)\right)
             - S_{\min}(V)\right|
 \le K\,\frac{45N^4}{\beta}.
$$

[`classical_limit`](ChargeLimit/ColdLimit.lean) allows the period to
vary arbitrarily along a filter with $\beta\to\infty$ and $M(V)\to0$.
The error **per free link** tends to zero. The displayed bound on the
total error also tends to zero if $N^4/\beta\to0$.

## Why the cutoff does not spoil the estimate

The logarithmic extremal profile $P_\beta$ already differs from the
integrated cost by at most $8K' m/\beta$ by [Haar comparison](GIBBS.md).
The other term obeys the stronger estimate

$$
 |P_\beta(V)-S_{\min}(V)|\le C M(V)/\beta.
$$

* The [centered chart action](ChargeLimit/ColdSlope.lean) at parameter
  $s$ is exactly $E_0(X)+s\,b(X)$. Evaluate the quadratic upper bound
  at both endpoints $\pm r$ of the fixed parameter interval. Since
  $E_0\ge0$, this bounds $|b(X)|$ by a constant times $\sum_i X_i^2$.
* Both [actual extrema](ChargeLimit/ColdCenter.lean) have total squared
  coordinate mass at most a constant times $M(V)$. The tree reduction
  estimate, chart inverse and exact readback are used here.
* [`profile_change`](ChargeLimit/ColdProfile.lean) compares costs at
  both optimizers. Testing the perturbed cost on the classical minimum
  gives one inequality. Testing the classical cost on the perturbed
  minimum gives the other. Neither bound assumes the optimizers coincide.

These are estimates for the gauge density with specified boundary.
No control of the probability of the boundary region or of a fermionic
sign is inferred.
