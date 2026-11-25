# Recovering the bare Wilson coupling from the finest-step determinants

Let $S$ be the October run's schedule, $L_s=S.\mathrm{block}(s)$ its block size, and $\mathrm{sample}(s,k,i)$ the three-mode determinant measured on its finest torus of cutoff $s+1$, period index $k$ and color $i$. The startup estimate gives the cell coefficient $\alpha_s$ an absolute logarithmic remainder bounded by $B$. Uniqueness of the fixed-cutoff volume limit identifies that coefficient with the limit of the measured determinant. For each fixed simple gauge group, the following inequality holds with $B,D$ chosen before the run.

$$
\left|\mathrm{sample}(s,k,i)+G.\mathrm{slopeConstant}\log L_s\right|
\le B+D\frac{L_s^7}{S.\mathrm{side}(s+1,k)} .
$$

The smallest side occurs at period index zero. On each schedule put

$$
E=D\sum_{\substack{s\ge0\\\mathrm{blocking\ steps}}}
       \frac{L_s^7}{S.\mathrm{side}(s+1,0)}<\infty .
$$

For blocking levels $0\le m\le n$, colors $i_s$ and period indices $k_s$, the finite-volume errors sum to at most $E$. The accumulated bound is

$$
\left|\sum_{\substack{m\le s<n\\\mathrm{blocking\ steps}}}\mathrm{sample}(s,k_s,i_s)
 +G.\mathrm{slopeConstant}\big(S.\mathrm{scale}(n)-S.\mathrm{scale}(m)\big)\right|
 \le B(n-m)+E .
$$

The October block sizes tend to infinity. Since $S.\mathrm{scale}(n)$ is the sum of the first $n$ logarithmic widths, one has $n/S.\mathrm{scale}(n)\to0$. Taking $m=0$ gives, for every choice of a common cutoff $N\ge n$ and period index $p$,

$$
\lim_{n\to\infty}
\frac{-\displaystyle\sum_{\substack{0\le s<n\\\mathrm{blocking\ steps}}}\mathrm{sample}(s,k_s,i_s)}
{C.\mathrm{path}.\beta(N,p,n)}=1 .
$$

Here $C$ is the family on the run. For $N=n$ the denominator is the bare inverse coupling of its Wilson measure. For $n<N$ it is the represented coupling at level $n$ of the finer history. The colors and periods in the sum can depend on $n$ as well as $s$. [Absolute estimates](OctoberAbsoluteDeterminant.lean) · [Cumulative limit](OctoberBareCouplingRecovery.lean)

## Varying the coarse coupling

The October shooting construction admits every level-zero target in $[3\bar\beta/4,5\bar\beta/4]$, where $\bar\beta$ is the schedule's common reference. For a trial accepted by the campaign, let $\beta_s$ be its represented inverse coupling and let $\mathrm{drift}_{s+1}$ be the source's absolute error allowance at step $s$. At every $n\le N$,

$$
\left|\beta_n-\beta_0-G.\mathrm{slopeConstant}\,S.\mathrm{scale}(n)\right|
\le\sum_{\substack{0\le s<n\\\mathrm{blocking\ steps}}}\mathrm{drift}_{s+1}.
$$

The clock's stage $J_{s+1}$ tends to infinity and $\mathrm{drift}_{s+1}/\log L_s\le J_{s+1}^{-2}$. Dividing the sum by $S.\mathrm{scale}(n)$ gives zero in the limit. The bounded coarse target also disappears after this division. Thus the reference determinant sum divided by the negative bare coupling of any successful trial tends to one, including when its target and torus vary with $N$. The comparison determines the common leading divergence. [Tuned trajectories](OctoberTunedBareCoupling.lean) · [Scope review](determinant_windows_and_tuning_scope_review.md)

At a fixed cutoff and period, subtracting two trial recursions cancels the common one-loop entry exactly. The summable error in the physical-period measurement and the remaining change caused by the different coarse targets have separate estimates. [Finite-period error](physical_period_error_tails.md#removing-the-finite-period-error-at-every-cutoff) · [Change of target](retuned_coupling_separation.md)
