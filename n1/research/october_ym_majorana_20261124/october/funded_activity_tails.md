# Support tails on the funded nonlinear Wilson step

Fix a simple gauge group, a positive kernel penalty, a cutoff $N$, a volume index $p$ and a depth $m<N$. The selected family carries a step with fine representative $Q(x)$ and coarse representative $\mathrm{Spring.result}(x)$. The spring's pre-reset coefficients $\mathrm{logRead}_i$ and $\mathrm{hardRead}_i$ use the same parameter $x$. The physical construction obtains the step from the supplier of the retained bare-coupling arc. The supplier calls $\mathrm{Spring.moves}$ and records both representatives. [Funded run][funded] · [Arc construction][arc] · [Supplier][supplier] · [Retained step][nest] · [Reset][spring]

Let $B$ and $s$ be the coarse budget's ball radius and support exponent. The source's $\mathrm{coverNumber}(B,X)$ is the least number of native radius-$B$ balls with connected union covering $X$. For an anchor $o$ and integer $d\ge0$, select regular addresses anchored at $o$ and forced addresses whose supports contain $o$. In either sum below, require the support to have cover number at least $d$. Each regular coefficient is evaluated on a healthy field $U_i$ with an ordered list $\ell_i$ of allowed left derivatives through the booked order. The fields $U_i$ and lists $\ell_i$ may vary with the address. The forced coefficients allow arbitrary fields. [Cover number][cover] · [Direction, health and derivative norm][norm] · [Activity estimates][local]

$$
\begin{aligned}
\sum_{\substack{i:\,\mathrm{reg}_i.\mathrm{site}=o\\
     \mathrm{coverNumber}(B,\mathrm{reg}_i.\mathrm{support})\ge d}}
  \bigl\|\mathrm{leftDerivs}(\mathrm{logRead}_i,\ell_i,U_i)\bigr\|
&\le e^{-(s+3)d}\,\mathrm{forecastE},\\
\sum_{\substack{i:\,o\in\mathrm{hard}_i.\mathrm{support}\\
     \mathrm{coverNumber}(B,\mathrm{hard}_i.\mathrm{support})\ge d}}
  |\mathrm{hardRead}_i(U_i)|
&\le e^{-(s+1)d}\,\mathrm{forecastK}.
\end{aligned}
$$

Both series converge absolutely. For either supplier majorant $k_i\ge0$ and its cover exponent $a$, every retained index satisfies

$$
  k_i\le e^{-ad}k_i e^{a\,\mathrm{coverNumber}(B,X_i)}.
$$

Summing uses the original anchored regular budget at $a=s+3$ or the forced site budget at $a=s+1$. The forced family can contribute only when its specified nonempty inventory equals the flags in its support and its extra eligibility test holds. The weak-channel supplier prices a local Taylor coefficient and its anchored logarithmic remainder. The hard-channel supplier takes the charged terms from $\mathrm{Refrain.chargesOut}$, with their price capped by one eighth of the booked hard forecast before the subsequent assembly. [Anchored exponent][quote] · [Forced support budget][hit] · [Large-field producer][innings] · [Weak and forced assembly][varnish] · [Eligibility][permit]

Write $y=\widehat\beta_{m+1}$ and $\beta=(Q(x)).\mathrm{beta}$. The source's booked pair has constants $C\ge0$ and $r>0$. Its monitor $P(y)$, gauge scale $\mathrm{gap}(y)=1/\sqrt y$ and threshold $t(y)=P(y)/\sqrt y$ give, at every point of the original band $y/2\le\beta\le2y$,

$$
\left(\frac{t(y)}{\mathrm{gap}(\beta)}\right)^2
=\frac{\beta}{y}P(y)^2,\qquad
\mathrm{forecastK}
= C e^{-r(\beta/y)P(y)^2}
\le C e^{-rP(y)^2/2}.
$$

The regular forecast is $\mathrm{credit}(G,\mathrm{stage}_m)\,\widehat\beta_m^{-11/10}\le \widehat\beta_m^{-11/10}/64$. These estimates concern the absolute activity coefficients consumed by the nonlinear reset on the pure Wilson family. [Forecasts][forecast] · [Hard price][pair] · [Gauge scale and monitor][clock] · [Threshold][threshold] · [Regular allowance][allowance] · [Regular credit][credit] · [Kernel-checked proof](FundedActivityTails.lean)

[funded]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Independent/ConstructionRun.lean#L14-L31
[arc]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Stage/Rods.lean#L26-L47
[supplier]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/C/Songbook.lean#L76-L88
[nest]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Graces/Eagles.lean#L19-L31
[spring]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Mallow/Pediment.lean#L49-L62
[cover]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Support.lean#L57-L75
[norm]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L120-L167
[local]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Trays.lean#L23-L42
[quote]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Quotes.lean#L19-L24
[hit]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ac/Tree.lean#L9-L14
[innings]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Rain/Innings.lean#L52-L80
[varnish]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Rain/Glazing.lean#L56-L77
[permit]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Activities.lean#L54-L55
[forecast]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Opening.lean#L65-L71
[pair]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Progress/DIRECTED_RECIPE/Economy.lean#L28-L47
[clock]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/SCHEDULE/Clocks.lean#L36-L46
[threshold]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/SCHEDULE/Dues.lean#L52-L61
[allowance]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L78-L86
[credit]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Tables.lean#L32-L48
