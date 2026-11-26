# Nonvanishing derivative of the tuned bare Wilson coupling

Fix the funded October campaign, period and cutoff $N$. At a coarse target $c$ in the retained interval, let $\beta_N(c)$ be the inverse coupling of the unique successful bare Wilson trial. Write $\mathrm{brace}_i$ and $\mathrm{stow}_i$ for the source's positive coupling scale and nonnegative error allowance at RG step $i$, respectively. For any two distinct targets $c,c'$ in the interval,

$$
e^{-5/272}\left(\frac{\mathrm{brace}_0}{\mathrm{brace}_N}\right)^{5/272}
\le
\frac{\beta_N(c')-\beta_N(c)}{c'-c}
\le
1+\frac5{267}\frac{\mathrm{brace}_N}{\mathrm{brace}_0}.
$$

The same bounds hold for $d\beta_N/dc$ on the whole interval, with the interior derivative continued to each endpoint. Thus both the real shooting map and its inverse have nonzero finite derivative at every finite cutoff. [Order of successful trials](OctoberShootingOrder.lean) · [Analyticity at real targets](wilson_inverse_trajectory_disk.md)

**Propagation from the bare end.** Take the two actual histories $p,p'$ at targets $c,c'$. At level $i$ put $\Delta\beta_i=p'.\mathrm{beta}_i-p.\mathrm{beta}_i$. The source's $\mathrm{ran}_i$ is their square-root coordinate difference, and $\mathrm{jar}_i$ is their difference of anchored activities. The identity `riseB` gives $\Delta\beta_i=\mathrm{brace}_i\,\mathrm{ran}_i(p'.\mathrm{due}_i+p.\mathrm{due}_i)$, with both due factors at least $17/20$. The norm of the difference of the two input poses is exactly $\max(|\mathrm{ran}_i|,\|\mathrm{jar}_i\|)$. Consequently this pose norm times $(17/10)\mathrm{brace}_i$ is bounded by $\max(|\Delta\beta_i|,(17/10)\mathrm{brace}_i\|\mathrm{jar}_i\|)$.

At each step the two local estimates used in the proof of `beauty`, before its final bound by the norm of the whole trajectory, give

$$
\begin{aligned}
\|\mathrm{jar}_i\|&\le \frac1{16}\max(|\mathrm{ran}_{i+1}|,\|\mathrm{jar}_{i+1}\|),\\
|p'.\mathrm{owed}_i-p.\mathrm{owed}_i|&\le
4\,\mathrm{stow}_i\max(|\mathrm{ran}_{i+1}|,\|\mathrm{jar}_{i+1}\|).
\end{aligned}
$$

The bare-end estimate `bootD` gives $\|\mathrm{jar}_N\|\le |\mathrm{ran}_N|/16$. The scale $\mathrm{brace}_i=\widehat\beta_i^{31/32}$ is nondecreasing because the reference inverse coupling $\widehat\beta_i$ is positive and nondecreasing on the funded simple-group run. [Reference monotonicity](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/WilsonBulk/Agenda/Hat.lean#L42) · [Scale definition](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Table/Atlas.lean#L20-L23)

Subtracting `strideB` at consecutive levels gives $\Delta\beta_i=\Delta\beta_{i+1}+p'.\mathrm{owed}_i-p.\mathrm{owed}_i$. Thus

$$
\begin{aligned}
\max\!\left(|\Delta\beta_i|,\tfrac{17}{10}\mathrm{brace}_i\|\mathrm{jar}_i\|\right)
&\le \left(1+\frac{40\,\mathrm{stow}_i}{17\,\mathrm{brace}_{i+1}}\right)
\max\!\left(|\Delta\beta_{i+1}|,\tfrac{17}{10}\mathrm{brace}_{i+1}\|\mathrm{jar}_{i+1}\|\right),\\
|c'-c|&\le |\Delta\beta_N|
\prod_{\substack{0\le i<N\\\mathrm{RG\ steps}}}\left(1+\frac{40\,\mathrm{stow}_i}{17\,\mathrm{brace}_{i+1}}\right).
\end{aligned}
$$

At $N=0$ the product is one and $\beta_0(c)=c$. For $N\ge1$, write $S_i$ for the partial sum of the source's $\mathrm{stow}_k$ over $0\le k<i$. The original account gives $S_i\le \mathrm{brace}_i/128$. Summation by parts and $1-x^{-1}\le\log x$ for $x\ge1$ yield

$$
\begin{aligned}
\sum_{\substack{0\le i<N\\\mathrm{RG\ steps}}}
\frac{\mathrm{stow}_i}{\mathrm{brace}_{i+1}}
&=\frac{S_N}{\mathrm{brace}_N}
+\sum_{\substack{1\le i<N\\\mathrm{RG\ steps}}}
S_i\left(\frac1{\mathrm{brace}_i}-\frac1{\mathrm{brace}_{i+1}}\right)\\
&\le \frac{1+\log(\mathrm{brace}_N/\mathrm{brace}_0)}{128}.
\end{aligned}
$$

Since $40/(17\cdot128)=5/272$, the product gives the lower bound on the absolute secant. For the upper bound, the global comparison gives $\mathrm{weightA}\le(160/267)|c'-c|/\mathrm{brace}_0$. Telescoping the same scalar update and using the account at $N$ gives $|\Delta\beta_N-(c'-c)|\le4 S_N\,\mathrm{weightA}$, with $4\cdot160/(128\cdot267)=5/267$. Strict ordering fixes the sign of the secant. [Local inputs, terminal estimate and telescope](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Cannon.lean#L63-L100) · [Partial-sum account](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Cannon.lean#L40-L54)

For the submitted total plaquette energy $E$ on the fine lattice, differentiation of its finite Wilson integral consequently gives

$$
-\frac{d}{dc}\mathbb E_{\beta_N(c)}E
=\frac{d\beta_N}{dc}\,\operatorname{Var}_{\beta_N(c)}(E)
\ \ge\ e^{-5/272}
\left(\frac{\mathrm{brace}_0}{\mathrm{brace}_N}\right)^{5/272}
\operatorname{Var}_{\beta_N(c)}(E)>0 .
$$

Here the expectation and variance use the original normalized Wilson law at $\beta_N(c)$. Strict positivity of the energy variance uses simplicity of the group and the funded side of the lattice. The displayed derivative estimate concerns the finite tuned Wilson measure at its actual bare coupling. [Energy response](OctoberWilsonEnergyResponse.lean) · [Positive variance](OctoberWilsonPositiveVariance.lean)

**Evaluation from the original first derivatives.** Fix the successful trial at $c$. Differentiate with respect to its bare coupling and indicate this derivative by a dot. In the local coordinates used by `Contest.vault`, $x_i$ is the square-root coordinate displacement and $y_i$ the anchored activity displacement from this trial, so both vanish at its center. For any source pulse $P$, write $DP(0)$ for its degree-one multilinear coefficient. The nonzero inverse derivative proved above permits the bare coupling to be used as a local real parameter. Begin with

$$
\dot\beta_N=1,\qquad
\dot x_N=\frac1{2p.\mathrm{due}_N\,\mathrm{brace}_N},\qquad
\dot y_N=D\mathrm{initB}(0)\,\dot x_N .
$$

For $i=N-1,\ldots,0$, the consecutive-level telescope, the derivative of `riseB`, and the activity equation give

$$
\begin{aligned}
\dot\beta_i&=\dot\beta_{i+1}+D\mathrm{lum}_i(0)(\dot x_{i+1},\dot y_{i+1}),\\
\dot x_i&=\frac{\dot\beta_i}{2p.\mathrm{due}_i\,\mathrm{brace}_i},\qquad
\dot y_i=D\mathrm{beams}_i(0)(\dot x_{i+1},\dot y_{i+1}),\\
\frac{d\beta_i}{dc}&=\frac{\dot\beta_i}{\dot\beta_0},\qquad
\frac{d\beta_N}{dc}=\frac1{\dot\beta_0}.
\end{aligned}
$$

The last two equalities use $c=\beta_0$ and $\dot\beta_0>0$. Only the degree-one coefficients of the published local maps enter this evaluation. It applies at each chosen center separately. [Original local maps](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Cannon.lean#L25-L54) · [Inverse equations and convergence](wilson_inverse_trajectory_disk.md)
