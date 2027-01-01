# One-loop coefficients with changing period and unrestricted probe speed

[Finite probes](FULLRATE.md) · [Small probes](SMALLPROBE.md) · [Thermal coefficients](EXCHANGE.md) · [Verification](VERIFY.md)

## The estimate

Fix `Paper.IsCutoff c`. At period $N$ set $V(t)=\mathrm{Tree.lift}(A,t)$,
$L^2=\mathrm{Forest.mass}(A)$, $m=45N^4$, and

$$
 w=\sqrt{(m+\log\beta)/\beta},\qquad
 u=(m^7 w)^{1/3}.
$$

Write $R$ for either normalized integrated cost and $G$ for the
corresponding symmetric one-loop Hessian at the origin. Both are
defined on the same coarse field. The Wilson cost integrates the
whole constrained Wilson weight. The signed cost includes the
actual zero-source massless Pfaffian at the prescribed spin cut.

| Sector | $R$ | $G$ | Coefficient $C_\beta(A)$ of $t^2$ in $R(V(t))$ |
| --- | --- | --- | --- |
| Wilson | `Laplace.rate` | `Fluctuation.gaugeForm` | `Thermal.Model.coefficient` |
| Signed | `Thermal.Vacuum.cost` | `Fluctuation.signedForm` | `Thermal.Vacuum.coefficient` |

Put $F(t)=\beta(R(V(t))-S_*(V(t)))/(4t^2)$ for $t\ne0$, where
$S_*$ is the global constrained Wilson minimum. At zero use the
actual finite-coupling Taylor coefficient,

$$
 F(0)=\frac\beta4\left(C_\beta(A)-\frac{\mathrm{Tree.effective}(A)}4\right).
$$

[`Saddle.Matching.quantitative`](ChargeLimit/MatchRate.lean)
gives $\delta,P>0$ and a threshold for $\beta$, all independent of
$N,A,t$. For $\beta$ above that threshold, $u<\delta$ and
$|t|L<\delta$, both sectors obey

$$
 \boxed{\left|F(t)-\tfrac12 G(A,A)\right|
 \le P (u+|t|L)\,L^2 .}
$$

For the coefficient statement at $t=0$ there is no restriction on
$A$. The two coefficient errors before taking absolute values are
[exactly equal at zero](ChargeLimit/MatchError.lean). The
curvature of the massless Pfaffian contributes identically to the
true coefficient and to the predicted form. The theorem also gives
strict Pfaffian and signed density positivity for the nonzero probes.

## Why a second probe works

The saddle estimate bounds the signed error at scale $t$ by
$Kmw/t^2+C|t|L^3$. It loses control at very small $t$. The
[centred comparison](SMALLPROBE.md) bounds the change from zero by
$B m^3 |t|L^3$ when $m|t|L$ is small. The [massless estimate](MASSLESSJET.md)
transfers that comparison to the signed error. For $L>0$, choose
a test displacement $|t_*|L=u/m^3$. At that displacement both
$mw/t_*^2$ and $m^3|t_*|L^3$ equal $u L^2$.
[`Pair.zero`](ChargeLimit/MatchCost.lean) evaluates the bound at
zero by this comparison. Its proof first takes an auxiliary length
strictly above $L$, then decreases it to $L$, including $L=0$.
[`Pair.all`](ChargeLimit/MatchCost.lean) compares the smaller probes
with zero and uses the saddle estimate for the larger ones.

## Limits

Let $\beta_i\to\infty$ and $m_i^{15}/\beta_i\to0$. The
[scale proof](ChargeLimit/MatchGrowth.lean) uses
$u_i^6=m_i^{14}(m_i+\log\beta_i)/\beta_i$.
For bounded $\mathrm{mass}(A_i)$ and **any** $t_i\to0$, including
zeros, [`joint`](ChargeLimit/MatchContinuous.lean) gives

$$
 F_i(t_i)-\tfrac12 G_i(A_i,A_i)\longrightarrow0 .
$$

[`coefficients`](ChargeLimit/MatchBoth.lean) specializes to the two
actual coefficients. For eventually nonzero probes, `both` also
gives the two undivided log-prefactor errors after division by
$t_i^2$, together with regularity and all strict positivity tests
in `Saddle.Both`. The proof uses no condition involving $1/t_i$
in the allowed volume growth.

The exponent 15 is sufficient. No optimality is claimed. The earlier
[comparison](GROWING.md) can allow much larger periods if one
restricts the relative probe size. The present result compares two
period-dependent quantities at one physical two-link integration.
It leaves open the thermodynamic limit of the forms and the
large-block return at the logarithmically running physical coupling.
