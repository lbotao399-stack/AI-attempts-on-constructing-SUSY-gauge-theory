# Exact field transport on the October Wilson run

Let $R$ be an October Wilson run for a simple gauge group, $T$ its campaign, and $W$ the evidence in `Campaign.Pillars R T` for its finite field transport. This includes the campaign used by `Independent.fundedRun` for every prescribed positive blocking penalty. At level $m$ of the selected history, $L_m$ is the block length and $\tau_m$ is its positive budget threshold. For a degree horizon $d$, the published Gaussian integration gives a linear map on the frame coefficients. Its entry from input label $i$ to output label $j$ of equal or lower engineering degree is

$$
\begin{cases}
(\tau_m/\tau_{m+1})^{(F.\mathrm{grades}\,i)_2}, & j=i,\\
0, & j\ne i .
\end{cases}
$$

Here $F$ is the frame at horizon $d$ and the second grade is the number of curvature-polynomial factors. An output of strictly lower factor degree also has zero coefficient. The finite data in $W.\mathrm{ports}$ identify the actual readout with the result of applying the campaign's transfer tool to its finer readout. The original coefficient error and the inverse norm bound hold with the Gaussian map just computed. Thus $R.\mathrm{family}$ has `TrueSteps` with precisely $R.\mathrm{w}$. [Calibrated transport](FundedTrueSteps.lean) · [Original Gaussian matrix](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Planned/PRIMARY_INTEGRAL_295/East.lean#L66-L78) · [Run field transport](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG17/Columns.lean#L72-L96)

Take $d=4$. Every nonunit frame vector has engineering degree four and factor degree two, by the degree-four span of products of two linear curvatures. Fix cutoff $N$, period index $p$ and one input to the same field factory at every level. For $R.\mathrm{family}.\mathrm{ref}(4)\le m<N$, let $z_m$ be its level-$m$ coefficient vector with the unit coordinate removed. In the frame's sum of absolute coefficients the exact step satisfies

$$
\left\|z_m-
\left(\frac{\tau_m}{\tau_{m+1}}\right)^2 z_{m+1}\right\|_1
\le L_m^{-3/8}\,\|z_{m+1}\|_1.
$$

Writing $\widehat\beta_m$ for the reference inverse coupling, the submitted threshold equals
$\widehat\beta_m^{-1/2}\exp[(\log\log\widehat\beta_m)^2]$.
When $\log\widehat\beta_m\ge16$ the same calendar obeys

$$
1\le\left(\frac{\tau_m}{\tau_{m+1}}\right)^2
\le\frac{\widehat\beta_{m+1}}{\widehat\beta_m}.
$$

[Degree-four frame and error](OctoberFourColumns.lean) · [Threshold proof](OctoberThresholdRate.lean) · [Compiler receipts](funded_true_steps_replay.json)

For every positive exponent, the two nonunit coefficient norms on any sufficiently fine interval bound each other by the ratio of the two spacings raised to that exponent. The starting level is uniform in the terminal label, period and cutoff. [Two-sided interval estimate](grade_four_wilson_transport.md) · [Lean proof](OctoberCoreQuota.lean)
