# The weak-field sum over all finer Wilson scales

For the October Wilson schedule, let $\widehat\beta_m$ be its reference inverse coupling at level $m$, $\ell_m\ge3$ its block length, and $G.\mathrm{slopeConstant}>0$ the slope for the simple gauge group $G$. The budget for the regular part of the nonlinear step is $\mathrm{forecastE}_m\le \widehat\beta_m^{-11/10}/64$. Its accumulated cost depends only on the first level of the tail. [One-step bound](funded_activity_tails.md) · [Lean proof](OctoberWeakScaleSeries.lean)

$$
\widehat\beta_{m+1}-\widehat\beta_m
=G.\mathrm{slopeConstant}\,\log\ell_m
\ge G.\mathrm{slopeConstant}\,\log3.
$$

For $0<x\le y$, monotonicity of $t^{-11/10}$ gives

$$
(y-x)y^{-11/10}
\le \int_x^y t^{-11/10}\,dt
=10(x^{-1/10}-y^{-1/10}).
$$

Apply this to each consecutive pair of couplings. Summing through level $n>m$ and including the cost at level $m$ gives

$$
64\sum_{\substack{j=m,\ldots,n\\\mathrm{levels}}}\mathrm{forecastE}_j
\le \widehat\beta_m^{-11/10}
+\frac{10\big(\widehat\beta_m^{-1/10}-\widehat\beta_n^{-1/10}\big)}
 {G.\mathrm{slopeConstant}\,\log3}.
$$

All terms are nonnegative. Hence the infinite series converges and

$$
\sum_{\substack{j\ge m\\\mathrm{levels}}}\mathrm{forecastE}_j
\le\frac1{64}\left(\widehat\beta_m^{-11/10}
+\frac{10\widehat\beta_m^{-1/10}}{G.\mathrm{slopeConstant}\,\log3}\right).
$$

At each $j$, select any cutoff $N>j$, any period and one anchored regular derivative row of the actual step, using the source's healthy fields, derivative orders and direction bounds. Retain the supports whose cover number is at least the integer $d\ge0$. The [one-step supplier](FundedActivityTails.lean) bounds the sum of its absolute entries by $\exp[-(\mathrm{supportExponent}_j+3)d]\,\mathrm{forecastE}_j$. The clock makes $\mathrm{supportExponent}_j$ nondecreasing. The sum of those row masses over all $j\ge m$ therefore obeys the last bound multiplied by $\exp[-(\mathrm{supportExponent}_m+3)d]$. The cutoff, period, site and tests may vary independently at each level. [Kernel replay](weak_scale_series_replay.json)
