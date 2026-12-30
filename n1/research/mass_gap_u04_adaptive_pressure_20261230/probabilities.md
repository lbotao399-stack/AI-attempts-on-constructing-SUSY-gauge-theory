# Original event probabilities at two positive masses

All events are fixed subsets of link space. Use the [grid and crossing](crossing.md) from the original ordered matrix at mass $m$. On admitted configurations $0\le h_i\le1$. Let $t=t_j$, $v=t^2$, so $0<2v<1$.

## Slot estimates

For $0\le h\le1$ write $w=v(1-h)$, $x=h+w$, $y=h+2w$, $f=x^2/y$, $B=h^2+v^2$, $r=v^2/B$. We use

$$
f^2\le (1+r) B,\qquad B\le(1+r)^2 f^2 .
$$

Indeed $(f-h)y=w^2$, $h\le f\le y$, so $f^2-h^2\le2w^2\le2v^2$. The inequality $h+v\le2f$ follows by multiplying through by $y>0$. The difference is $h[h(1-2v+2v^2)+v(1-2v)]\ge0$.

For $h\ge v$ use $B\le2f^2$ and $B=h^2+rB\le(1+2r)f^2$. For $h\le v$ one has $1/2\le r\le1$ and $(3-2r)B\le(h+v)^2\le4f^2$. Now $(1+r)^2(3-2r)-4=(1-r)(2r^2+3r-1)\ge0$. This includes the singular slot $h=0$, at which the second inequality is an equality. See [the quotient](WardAdaptiveSecant.lean) and [the scalar comparison](WardAdaptiveSlice.lean).

Let $s^2=m^2+v(1-m^2)$ and $u^2=m^2+2v(1-m^2)$. At each of these masses, the physical matrix has squared heights $x_i$ and $y_i$, respectively. This is the [positive mass identity](../mass_gap_u04_positive_resolvent_20261230/WardResolventPhysical.lean) with the additive parameter $\sqrt{v/(1-v)}$ or $\sqrt{2v/(1-2v)}$. In particular the eighth power of $Q=p_s^2/p_u$ is $\prod_i f_i^2$. The [matrix comparison](WardAdaptivePressure.lean) gives

$$
Q\le e^{S_2(t)/8}\rho_2(A,t),\qquad
\rho_2(A,t)\le e^{S_2(t)/4} Q.
$$

The powers follow from $1+r\le e^r$. On the selected scale the costs are at most $e^2,e^4$. The proof uses the ordinary positive densities [with their full gauge weight](WardAdaptiveMass.lean).

## Cells and restricted totals

Use the [first-hit partition](WardAdaptiveFirst.lean) twice. First test $g\rho_2 S_2\le16g\rho_2$, which is [Borel](WardAdaptiveGate.lean) by the weighted continuity identities. It is the count test on support. At each scale test $g p_u\le2^k g p_s$. Since $x_i\le y_i\le2x_i$, the [mass ratio](WardAdaptiveQuotient.lean) is bounded above by $2^N$ and below by one. Thus the second search [terminates](WardAdaptiveBucket.lean) with

$$
g p_u\le 2^k g p_s\le2g p_u .
$$

At $k=0$ the upper estimate follows from the mass order. A zero gauge weight contributes zero and enters the initial cell. The [intersections](WardAdaptiveCells.lean) are a disjoint cover. There are at most $(J+1)(N+1)$ cells, including empties. On $E=E_{jk}$, $p_s/2^k\le Q\le2p_s/2^k$ on the admitted support. Combine with the crossing inequality and then multiply by $g$. The [pointwise result](WardAdaptivePoint.lean) holds on all configurations.

Write $X=\int_E g p_s\,dU$, $Y=\int_E g p_u\,dU$, $M=\int_E gR(b)\,dU$. The restricted totals obey

$$
M\le 2e^4\,4^j 2^{-k}X,\qquad
4^j 2^{-k}X\le 13e^2 M,\qquad
2^{-k}X\le X^2/Y\le 2^{1-k}X.
$$

For the last inequality use $Y\le2^k X\le2Y$. If $Y=0$ then $X=0$, so the convention $0/0=0$ is exact. See [the local estimate](WardAdaptiveLocal.lean), [integration](WardAdaptiveEvent.lean), [direct sum](WardAdaptiveDirect.lean) and [restricted quotient](WardAdaptiveRestricted.lean). Summing and dividing by the single original total $Z_m$ proves

$$
\mathcal R\le2e^4 T,\qquad T\le26e^2\mathcal R,\qquad
T=\frac1{Z_m}\sum_{j,k}4^j\frac{X_{jk}^2}{Y_{jk}} .
$$

These [two directions](WardAdaptiveTable.lean) do not require bounded pressure, a complex-mass estimate or a limiting argument.

## Remove the ordinary scalar

The [probability identity](WardAdaptiveProbability.lean) rewrites a summand of $T$ as

$$
\frac{Z_s^2}{Z_m Z_u}\,4^j\frac{\pi_s(E)^2}{\pi_u(E)}.
$$

This is a sum across different pairs of measures. It need not equal the second moment of any one full likelihood. It tests exactly the cell weights. Only the first coordinate $j$ changes the pair of masses.

For any real coefficient $A_0$ let $F(v)=\log(Z_s/Z_m)-A_0(s^2-m^2)$ where $s^2=m^2+v(1-m^2)$. Exactly

$$
Z_s^2/(Z_m Z_u)=\exp(2F(v)-F(2v)).
$$

The coefficient [cancels](WardAdaptiveCancel.lean) because the increments in squared mass have ratio two. Thus if $|F(v)|\le C$ for $0<v\le 2b^2$, then $e^{-3C}\Omega\le T\le e^{3C}\Omega$. This proves the [probability criterion](WardAdaptiveEquivalent.lean). It never requires a lower bound on an individual nonzero cell probability.

### Conditional physical-scale input

Use the hypotheses on fixed fits, original gauge history, selected $m=a\rho$ and physical volume in the [quadratic extraction](../post100_actual_physical_source20_20261230/B1/U1-851-actual-quadratic-mass-numerical-pressure-and-bounded-higher-scalar-source-dec30.md) and [bounded remaining log](../post100_actual_physical_source21_20261230/B1/U1-851-actual-quadratic-pressure-positive-sea-trace-and-multiscale-missing-shell-source-dec30.md). The needed consequence is the real bound $\log(Z_{a\sqrt{\xi}}/Z_0)=B_N\xi+G_N(\xi)$, $|G_N|\le M$ on $0\le\xi\le c_0^2/\beta_N^2$. Take $A_0=B_N/a^2$ and $b=c a/\beta_N$ with $\rho^2+2c^2/\beta_N^2\le c_0^2/\beta_N^2$. Then $|F|\le2M$ simultaneously at all required masses. Only values of the remainder enter. This passage is written conditional analysis. The Lean hypothesis `Flat` is explicit.

Compare the [full two-mass second-moment supplier](../post100_actual_physical_source43_20261230/B7/U04-actual-p2-soft-pressure-positive-two-mass-chi-square-source-dec30.md) and [one-mass response](../mass_gap_u04_positive_resolvent_20261230/README.md). Those target full pressure up to fixed radius factors. The present test handles only a fixed degree, and can remain bounded when full pressure diverges even at every smaller fixed positive radius factor.
