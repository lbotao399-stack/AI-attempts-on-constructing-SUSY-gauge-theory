# Summability of the forced activity on the funded Wilson run

Fix the simple gauge group and the positive penalty of `Independent.fundedRun`. At level $m$ put $x=\widehat\beta_m$, $y=\widehat\beta_{m+1}$. The selected adjacent stages $j=J(m+1)$ and $i=J(m)$ determine the booked pair with $C=\max(1,\mathrm{coeff}_{ji})$ and $r=\mathrm{hard}_{ji}>F_{ji}.\mathrm{rate}>0$. The calendar monitor and coarse forced allowance are

$$
P(x)=\exp((\log\log x)^2),\qquad
w(x)=\exp[-P(x)^{1/5}].
$$

The fine-band forecast for inverse coupling $\beta>0$ is exactly

$$
\mathrm{forecastK}_m(\beta)=C\exp[-r(\beta/y)P(y)^2].
$$

This uses $t(y)=P(y)/\sqrt y$ and $\mathrm{gap}(\beta)=1/\sqrt\beta$. [Forecast][forecast] · [Booked pair][pair] · [Calendar][clock]

### The uniform purchase

The run's machine retains the purchase at $x$ for **every** $y/4\le\beta\le4y$. Writing $a=\mathrm{forecastK}_m(\beta)$, the hard fee supplies $b\ge0$ and $\kappa\ge0$ for which

$$
\begin{aligned}
a
&\le e^{-\kappa}\bigl(e^{\kappa}a+2b\bigr)\\
&\le e^{-\kappa}\bigl(\exp(e^{\kappa}a+2b)-1\bigr)\\
&\le \exp[-F_{ji}.\mathrm{rate}\,(\beta/y)P(y)^2]\\
&\le \min\!\left\{w(x),\exp[-\mathrm{post}.g(j)P(y)^2]\right\}.
\end{aligned}
$$

The second inequality uses $u\le e^u-1$. The third is the retained fee's return inequality. The fourth uses $\mathrm{post}.g(j)\le F_{ji}.\mathrm{rate}/4$, purchased for the actual transition. [Hard fee][fees] · [Inflation and return][rates] · [Return formula][quote] · [All-band purchase][shop] · [Selected machine][machine]

At $\beta=y/4$ this bounds $Ce^{-r P(y)^2/4}$. In the physical band $y/2\le\beta\le2y$, $2\le4\beta/y\le8$ and $C\ge1$. Thus

$$
\begin{aligned}
\mathrm{forecastK}_m(\beta)
&= C^{1-4\beta/y}\left(Ce^{-rP(y)^2/4}\right)^{4\beta/y}\\
&\le C^{1-4\beta/y}
      \min\!\left\{w(x),e^{-\mathrm{post}.g(j)P(y)^2}\right\}^{4\beta/y},\\
\mathrm{forecastK}_m(\beta)
&\le Ce^{-rP(y)^2/2}\le C^{-1}w(x)^2\le w(x)^2 .
\end{aligned}
$$

Each level uses its own $C,r$. The last majorant is common to every fine cutoff $N>m$, period $p$, site, and choice of field. [Physical band][physical] · [Kernel proof](FundedHardScales.lean)

### Sum over levels and support sizes

For each real $t\ge0$, $s>1$ and $\varepsilon>0$, the calendar gives an $M$ for which, at every $m\ge M$,

$$
\widehat\beta_{m+1}^{t+s}w(\widehat\beta_m)\le\varepsilon,
\qquad
\widehat\beta_{m+1}^{t}\,\mathrm{forecastK}_m(\beta)
\le\varepsilon\,\widehat\beta_{m+1}^{-s}.
$$

The first inequality is the source's `force_by` for the fine hatted coupling, with its original quantifiers. For $c=G.\mathrm{slopeConstant}\log 3>0$, the actual block lengths are at least three, so $\widehat\beta_{m+1}\ge\mathrm{bar}+c(m+1)$. The derivative of $-(\mathrm{bar}+cu)^{1-s}/[c(s-1)]$ is $(\mathrm{bar}+cu)^{-s}$. Hence, for any physical choices $N_m>m$, $p_m$ and $\beta_m=\beta_{N_m,p_m,m+1}$,

$$
\sum_{\substack{m\ge M\\\mathrm{levels}}}
\widehat\beta_{m+1}^{t}\,\mathrm{forecastK}_m(\beta_m)
\le\varepsilon\sum_{\substack{m\ge M\\\mathrm{levels}}}
 (\mathrm{bar}+c(m+1))^{-s}
\le \frac{\varepsilon(\mathrm{bar}+cM)^{1-s}}{c(s-1)}.
$$

Let $d$ be a lower bound on the cover number, $o_m$ any coarse site at level $m$, $U_{mi}$ any field selected for its $i$th forced term, and $s_m$ the original support exponent. The calendar gives $s_m\ge s_M$ for $m\ge M$. The funded nonlinear suppliers therefore obey

$$
\sum_{\substack{m\ge M\\\mathrm{levels}}}
\widehat\beta_{m+1}^{t}
\sum_{\substack{i:\ o_m\in\mathrm{hard}_{mi}.\mathrm{support}\\
               \mathrm{coverNumber}(B_m,\mathrm{hard}_{mi}.\mathrm{support})\ge d}}
\|\mathrm{hardRead}_{mi}(U_{mi})\|
\le e^{-(s_M+1)d}\frac{\varepsilon(\mathrm{bar}+cM)^{1-s}}{c(s-1)}.
$$

[Fine-scale power comparison][power] · [Mesh lower bound][mesh] · [Support-exponent monotonicity][monotone] · [Original site and support tail](funded_activity_tails.md)

[forecast]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Opening.lean#L65-L74
[pair]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Currency.lean#L24-L31
[clock]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/SCHEDULE/Calling.lean#L21-L31
[fees]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Investor.lean#L48-L51
[rates]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Progress/DIRECTED_RECIPE/Tender.lean#L32-L39
[quote]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Bid/Kitchen.lean#L18-L18
[shop]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Opening.lean#L36-L46
[machine]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Downstream.lean#L41-L49
[physical]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/SCHEDULE/Dues.lean#L97-L112
[power]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RemainderComparison/Beacon/Terms.lean#L45-L62
[mesh]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVExtension/Tide/Lagoon.lean#L21-L25
[monotone]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L99-L108
