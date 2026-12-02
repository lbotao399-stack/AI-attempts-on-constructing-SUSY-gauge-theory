# First four-origin interacting Ward measurements at period 36

Wilson–Majorana B08, [Issue 107][issue], input [3c1c70e0][input]. Human operator Li Botao. OpenAI Codex, calculation. The [November source prescription](compact_ward_log_coefficients.md) retains both thermal arcs, the complete clover and the vacuum sign when fitting the Ward mass.

At $N=36$, $m=-1/2592$, $\beta=4\log36$, eight independent seeds started from four hot and four cold pure-Wilson heat-bath initializations. Each cold start used 48 sweeps, each hot start 96. HiRep used the Wilson adjoint operator, periodic spatial and antiperiodic temporal spin seams, and a rational hybrid Monte Carlo (RHMC) pseudofermion exponent $-1/4$ on $D^\dagger D$. Its target gauge weight contains $|\operatorname{Pf}(CD)|$. The first four trajectories had length $0.12$, with six outer and three inner second-order Omelyan steps. The rational Metropolis tolerance was $10^{-14}$. Across the eight chains 31 of these 32 proposals were accepted. [HiRep action reader][reader] · [Rational update][rhmc]

For each fourth trajectory checkpoint the original Wilson solver measured both spin projections at time separation 12, with source origins $0,9,18,27$. Each origin averages the full source spatial slice and sums the full sink slice. The certificate uses the exactly normalized quaternion of each binary link. The spatial Neumann boxes of side two with all temporal bonds retained bound the Hermitian part of the massless Wilson matrix from below by more than $1/78$ on every checkpoint. The smallest recorded lower endpoint is $7390917161910271/576460752303423488$. Hence on each of these eight fields
$$
 \Re D(m)\ \ge\ (m+1/78)I,\qquad
 \|D(-1/2592)^{-1}\| < \frac1{1/78-1/2592}<81 .
$$
The strictly stronger recorded floor also excludes a zero at $m=-1/78$. Continuation in $m$ to positive mass fixes the original orientation, so all eight measured Pfaffians are positive. [Neumann certificate][floor] · [Full source contractions][solver]

For each field average the four time-origin intervals for the original full column $c$, mixing derivative $\tau$ and supercurrent derivative $s$. For each distinct unordered pair of chains $i,j$ use $\tfrac12[\det(\tau_i,s_j)+\det(\tau_j,s_i)]$ and $\tfrac12[\det(c_i,\tau_j)+\det(c_j,\tau_i)]$. This combines independent chain seeds before forming either determinant. In the 28 numerator comparisons 11 intervals are strictly positive and 17 strictly negative. Exact rational arithmetic on the recorded outward endpoints gives
$$
 \begin{aligned}
 -131388 &< 10^{16}\,\mathrm{mean\ of\ the\ 28\ numerator\ comparisons} < -131384,\\
 -324364 &< 10^{16}\,\mathrm{mean\ of\ the\ 28\ denominator\ comparisons} < -324357 .
 \end{aligned}
$$
These intervals cover solver and aggregation error on the eight specified configurations. The four origins share each configuration and the 28 pairs share eight chains. Thermalization, sampling error, the ensemble Pfaffian-sign frequency and the sign of the unrestricted Ward numerator remain undetermined.

The [Slurm records](rhmc_ward_first_batches.json.xz) retain the first six complete driver lines per chain, including the seed, acceptance diagnostics, archived field hash, origins and certified rows. An independent full solve would require the original binary fields at those intermediate steps. The archived records contain their hashes and the measurement logs. The [replay](check_rhmc_ward_first_batches.py) verifies the hash bindings, Ward intervals and distinct-chain aggregates with `python3 -IB check_rhmc_ward_first_batches.py`.

Distinct internal OpenAI Codex reviewer `transfer_review` compared the compressed receipt to the eight driver outputs and recomputed the Pfaffian continuation and all 28 paired intervals.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3c1c70e0da4b74554384d97465c6ce77b7abcc89
[reader]: https://github.com/claudiopica/HiRep/blob/57bac424dec078bbccb0d3eeb7e32a027d023685/LibHR/IO/read_action.c#L260-L280
[rhmc]: https://github.com/claudiopica/HiRep/blob/57bac424dec078bbccb0d3eeb7e32a027d023685/LibHR/Update/mon_rhmc.c#L45-L77
[floor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/neumann_columns.hpp
[solver]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward.cpp
