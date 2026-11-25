# Two estimates used to select the October Wilson run

### Finite source jets

Fix the finite marker set $T$, its root $p$, the orders $k,E,q$ with $q\le k+E$, and an input width $v>0$. For the prescribed gauge group $G$, test radius $R$ and test order $D$, `Dart.coin_pre` chooses $0<w\le v$ and $C\ge0$ before the layout or its bound $B$. The proof starts with width $v/(k+E-q+2)$ and applies the finite jet reconstruction. For every layout satisfying `Sense`, the prescribed marker count, and the input bound `Owns` through order $E$, `Armor` gives the exact reconstruction of each retained input coefficient and the output bound $BC$ at width $w$. [Width and bound][coin] · [Exact coefficient and bound clauses][armor]

For a fixed request $a$ of type `Ask`, its `Coin` $p$ and its dictionary $b$, `heightP` and `priceP` select this $w$ and $C$ at each stage. Let $J(m)$ be the stage index and $\widehat\beta_m$ the clock’s inverse coupling at level $m$. On levels covered by `TreasuryFunded`, if $\mathrm{encode}(a)\le J(n)$, every $m\ge n$ satisfies

$$
\max\!\left\{p.\mathrm{priceP}(b,J(m)),\,
                 p.\mathrm{heightP}(b,J(m))^{-1}\right\}
\le 1+\log\!\left(2+\log\widehat\beta_m\right).
$$

The maximum is the cost of `marshP`. Its finite basket bounds each member, and `treasury` includes the basket. The precondition on block lengths is paid first. `minDelay` then bounds each admitted cost by the displayed right-hand side on every later paid schedule. The separate inverse-map demand is paid from level zero. [Selected prices][prices] · [Finite basket][basket] · [Treasury][treasury] · [Clock bound][clock] · [Purchase][purchase]

### Remainder-comparison cost at a fixed RG step

Fix $G$, the block side $L$, a stage, a workload, and an input function satisfying `Reserve`. At coarse inverse coupling $x$, the fine inverse coupling is $\mathrm{betaF}(G,x,L)=x+G.\mathrm{slopeConstant}\log L$. With the other arguments fixed, `totalFunding` is the sum of the absolute values of `summoner` and `interiorFee`. The first is controlled by `Seasons.accesses`, and the second is constant in $x$. Closure of `Reserve` under absolute value and addition gives some $k\in\mathbb N$ such that, for all sufficiently large $x$,

$$
0\le \mathrm{totalFunding}(x)
\le \exp\!\left(k\,[\log\log\mathrm{betaF}(G,x,L)]^2\right).
$$

`Numbers.cost` with exponent $1/8$ gives $k(\log\log s)^2\le (\log s)/8$ for all sufficiently large $s=\mathrm{betaF}(G,x,L)$. With the $-1/4$ power chosen in `Rider.elected`, the weighted cost satisfies

$$
0\le \mathrm{betaF}(G,x,L)^{-1/4}\,\mathrm{totalFunding}(x)
\le \mathrm{betaF}(G,x,L)^{-1/8}.
$$

The exponent $k$ and the starting value of $x$ may depend on the fixed data and input. [Funding and quarter power][rider] · [Nonlinear cost][nonlinear] · [Reserve][reserve] · [Fine monitor][monitor] · [Inverse coupling][beta] · [Subpower bound][subpower]

`Rider.atEra` enters the dynamics used for run selection. The stronger selection theorem produces a run with `TreasuryFunded` on its own levels. `Independent.constructionRun` projects this existence statement to the penalty, `R2I.Funded` and the attached native-component recipe. `Independent.fundedRun` chooses a witness of that projected statement. The explicit treasury receipt belongs to the stronger selection theorem. [Dynamics][dynamics] · [Full selection][selection] · [Named funded run][named]

[coin]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG08/Dart/Seams.lean#L34-L45
[armor]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG08/Dart/Verge.lean#L50-L55
[prices]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG08/Calendar/Tolls.lean#L44-L51
[basket]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG08/Calendar/Basis.lean#L17-L30
[treasury]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG08/Calendar/Venture.lean#L19-L26
[clock]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG08/Calendar/Base.lean#L37-L45
[purchase]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Integration/CalendarTreasuryPurchase.lean#L33-L64
[rider]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RemainderComparison/Rider/Clock.lean#L63-L85
[nonlinear]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RemainderComparison/Seasons/Hut.lean#L47-L58
[reserve]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RemainderComparison/Access/Geometry.lean#L25-L52
[monitor]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Delay.lean#L20-L32
[beta]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Seeds.lean#L22-L26
[subpower]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Vac/Treasury.lean#L71-L78
[dynamics]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Integration/RiderResourceDynamics.lean#L17-L25
[selection]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Integration/NativePreselectedPostnumericPeriodRun.lean#L98-L114
[named]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Independent/ConstructionRun.lean#L14-L31
