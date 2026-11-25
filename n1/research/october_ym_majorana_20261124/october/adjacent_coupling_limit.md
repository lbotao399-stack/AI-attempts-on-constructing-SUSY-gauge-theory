# Running between successive physical mesh scales

Let $G$ be simple and let the October family $C$ satisfy the submitted construction conditions `C.Makes` and the uniform drift bound `Shoot.Drifting C.path.levels`. Both hold on the funded run. Write $s_m=C.S.\mathrm{scale}(m)=\log(a_m^{-1})$, where $a_m$ is its spacing. On the common refined mesh and period sequence let $B_m$ be the extracted coefficient of the represented gauge action at level $m$. The band bound gives $B_m\ge\widehat\beta_m/2>1/2$. The submitted lookup chooses the first index with $\log\mu\le s_m$. Since $s_{m+1}-s_m=\log\ell_m>0$ for the original block length $\ell_m$, at $\mu=a_m^{-1}$ its coupling is exactly $B_m^{-1/2}$. [Running and lookup](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PertExtension/Running.lean#L59-L140)

At finite cutoff the same secant estimate holds when the lower endpoint tends to infinity, the upper endpoint is larger and lies below or at the finest cutoff, and the torus varies arbitrarily. For the extracted couplings the recovered secant bound, the divergence of the clock stage $J_m$, and the gentle-mesh condition give

$$
\left|\frac{B_{m+1}-B_m}{s_{m+1}-s_m}-G.\mathrm{slopeConstant}\right|
\le J_{m+1}^{-2}\longrightarrow0,
\qquad
\frac{\log\ell_m}{s_m}\longrightarrow0,
\qquad
\frac{B_m}{s_m}\longrightarrow G.\mathrm{slopeConstant}>0 .
$$

At every $m>0$,

$$
\frac{B_{m+1}}{B_m}-1
=
\frac{B_{m+1}-B_m}{s_{m+1}-s_m}
\frac{\log\ell_m}{s_m}
\left(\frac{B_m}{s_m}\right)^{-1}
\longrightarrow0 .
$$

Rationalizing the finite difference at the two actual inverse spacings yields

$$
\frac{B_{m+1}^{-1/2}-B_m^{-1/2}}
     {(s_{m+1}-s_m)(B_m^{-1/2})^3}
=
-\frac{B_{m+1}-B_m}{s_{m+1}-s_m}
\frac{1}{\sqrt{B_{m+1}/B_m}\bigl(1+\sqrt{B_{m+1}/B_m}\bigr)}
\longrightarrow-\frac{G.\mathrm{slopeConstant}}2 .
$$

In the October defining $SU(2)$ representation $G.\mathrm{casimir}=8$. The limit is therefore $-11/(6\pi^2)$. Between adjacent inverse spacings the lookup is constant. This limit compares its values at the two endpoints. Identifying it with a position-space observable requires an estimate on the change in the matching error across one step. [Original clock conditions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L97-L117) · [Secant bound](OctoberRunningSecants.lean) · [Color normalization](SU2Dimension.lean) · [Mesh calculation](OctoberCouplingStep.lean)

The [three-declaration Lean replay](adjacent_coupling_replay.json) checks the finite windows, the lookup identity and the adjacent-scale limit. OpenAI Codex independently checked the rationalization and the convergence hypotheses.
