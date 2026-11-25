# Position normalization and parity on the funded family

Fix $G$ simple and $c>0$. The family in both existence theorems is `(Independent.fundedRun hg hc).family`. For each requested extraction order $f$, both conclusions use one refinement $f.\mathrm{refine}(g)$, one table $S$, one final theory $b$, one scaling sequence $X$, and one determining board $Q$ of horizon four. The implicit frame map $\varphi$ and the parity involution $J$ are chosen for that same board. [Funded choice][choice] · [Field extraction][extract] · [Position and parity source](OctoberPositionParity.lean)

**The original spatial estimate on this family.** Let $i$ be a level and $m=i-1$ with natural-number subtraction. Write $L_m$ for its block length, $B_m$ for its cover size and $s_i$ for its support exponent. The funded halo receipt gives

$$
(s_i+1)L_m^4
\le (s_{m+1}+1)\bigl[1+L_m(B_m+B_{m+1}+1)^2\bigr]^4
\le \sqrt{\widehat\beta_m}
\le \sqrt{\widehat\beta_i}.
$$

Here $m\le i\le m+1$, $s_i$ is nondecreasing, and $\widehat\beta_{m+1}-\widehat\beta_m=G.\mathrm{slopeConstant}\log L_m>0$. This includes $i=0$. The displayed bound gives `Ribbons.Plenty`. The transfer data, site bounds and field estimates of `Run.again` and `Run.bought` supply `Wcmain` and all the fields of `Ribbons.Materials`. [Halo receipt][halo] · [Requested fourth power][plenty] · [Materials][materials] · [Run controls][again]

**Zeroth coefficient.** For a row $i$ of $Q$ with clean profile $f_i$ and a row-basis tuple $z$, $\mathrm{finite}(Q,L,m,0)(i,z)$ is the zeroth formal coefficient of its finite Wilson regulator. Cleanliness means $f_i$ is represented by a smooth compact test supported on separated configurations. For each fixed side $L$ with $L.\mathrm{val}>1$, the weak limit is

$$
\lim_{m\to\infty}\mathrm{finite}(Q,L,m,0)(i,z)=\mathrm{white}(Q)(i,z).
$$

The smeared Wick comparison gives the limit on each tuple. Product convergence gives the full ledger limit. The square board has invertible frame derivative at $(\mathrm{white}(Q),0)$. The local solution fixes the target readings, and $\mathrm{named}(X,\varphi,k)=\varphi(\mathrm{measured}(Q,X,k))\to0$. In `Resident.leads` the Taylor truncation parameter $p$ is arbitrary and the differentiated jet has order zero. [Finite and white readings][finite] · [Smeared coefficient][rig] · [Frame derivative][square] · [Actual readings][actual] · [Resident conditions][resident]

**Odd coefficients.** For any physical label of degree $d\le5$, the parity map `Coat` fixes that label. Its action on a finite regulator coefficient of order $j$ multiplies the coefficient by $(-1)^j$. Hence for every $L,m$ and every odd $j$,

$$
\mathrm{finite}(Q,L,m,j)
=(-1)^j\,\mathrm{finite}(Q,L,m,j)
=-\mathrm{finite}(Q,L,m,j)
\quad\Longrightarrow\quad
\mathrm{finite}(Q,L,m,j)=0.
$$

For the degree-four determining board let $A$ be its invertible linear frame derivative. Pairing each row with its parity transform uses $J=A\circ\mathrm{twice}\circ A^{-1}$, with $J^2=1$. On the local branch the reflected frame solves the reflected reading equations. Differentiation at the origin gives, for every tested board $R$, each fixed $L.\mathrm{val}>1$, truncation $p$ and derivative order $j$, eventually in the regulator index $i$,

$$
\begin{aligned}
&\mathrm{readJet}\bigl(\varphi,p,j,\mathrm{chart}(\mathrm{reverseRows}(R)),
  \mathrm{finite}(Q,L,i),\mathrm{finite}(\mathrm{reverseRows}(R),L,i)\bigr)\\
&\qquad=(-1)^j\,\mathrm{readJet}\bigl(\varphi,p,j,\mathrm{chart}(R),
  \mathrm{finite}(Q,L,i),\mathrm{finite}(R,L,i)\bigr).
\end{aligned}
$$

This parity identity is exact at those finite regulators. The continuum comparison proved here concerns the zeroth coefficient. [Low-degree labels][low] · [Finite parity][pull] · [Paired board][paired] · [Local branch and derivatives][jets]

[choice]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Independent/ConstructionRun.lean#L14-L31
[extract]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG17/Joint.lean#L61-L78
[halo]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Rough/Gate.lean#L21-L25
[plenty]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Spatial/CrowdPay.lean#L26-L30
[materials]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Spatial/Prices.lean#L16-L22
[again]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Cross.lean#L63-L76
[finite]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Position/Board.lean#L95-L107
[rig]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Rig/Linked.lean#L59-L68
[square]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Position/Board.lean#L105-L107
[actual]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Position/Actual.lean#L40-L56
[resident]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Position/Four.lean#L19-L30
[low]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Parity/EvenLow.lean#L12-L49
[pull]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Parity/Pull.lean#L39-L57
[paired]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Parity/Twinning.lean#L68-L82
[jets]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Parity/Branch.lean#L22-L53
