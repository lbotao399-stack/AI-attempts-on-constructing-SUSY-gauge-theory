# Degree-four Wilson transport on the October family

Fix a simple compact gauge group and a positive blocking penalty. Let $C$ be the family of the October run `Independent.fundedRun`. Its campaign gives the exact threshold-diagonal transfer on the field factory used by the public continuum construction. Fix the cutoff $N$, period index $p$ and the *same* raw degree-four label $x$ at every step. For $C.\mathrm{ref}(4)\le k\le N$, let $z_k$ be its factory coefficient vector, with the terminal inverse applied to $x$ as in the submitted definition. The map $\mathrm{core}$ deletes its unit coordinate. The original quantity is $\mathrm{coreQuota}(C,4,k,N,p,x)=\lVert\mathrm{core}\,z_k\rVert_1$, where the norm is the sum of absolute frame coefficients. [Funded Wilson family](FundedTrueSteps.lean) · [Factory and coefficient norm][step] · [Original quantity and upper bound][quota]

For the frame $F=C.\mathrm{labels}.\mathrm{level}(4)$, every nonunit basis label has engineering degree four and polynomial degree two. Indeed, every degree-four label is a sum of the unit and color contractions of two linear curvature polynomials. The latter are homogeneous of bidegree $(4,2)$. If a nonunit basis vector had another bidegree, its own coordinate in this expansion would be zero, whereas $F.\mathrm{coords}(F.\mathrm{basis}(j))(j)=1$. [Curvature polynomials][bond] · [Spanning identity][span]

Write $L_k$ for the actual block length and $\tau_k$ for the positive threshold in the submitted budget at level $k$. The engineering multiplier on a degree-four input at horizon four is $L_k^{4-4}=1$. The leading transfer commutes with $\mathrm{core}$ and, on this entire subspace, equals multiplication by $(\tau_k/\tau_{k+1})^2$. The scalar column therefore contributes zero to the following difference. For every $C.\mathrm{ref}(4)\le k<N$ the original step error gives

$$
\left\|\mathrm{core}\,z_k-
  \left(\frac{\tau_k}{\tau_{k+1}}\right)^2\mathrm{core}\,z_{k+1}\right\|_1
\le L_k^{-3/8}\left\|\mathrm{core}\,z_{k+1}\right\|_1.
$$

The error is charged once for the whole vector. The reverse triangle inequality gives the same right side for the absolute difference of the two norms. [Leading coordinates](OctoberGradeTransport.lean) · [Finite-interval telescope](OctoberGradeFour.lean) · [Complete degree-four block](OctoberFourColumns.lean)

For the ultraviolet estimate, $\widehat\beta_k$ is the reference inverse coupling of the calendar and $a_k$ is its lattice spacing. Its exact formulas give

$$
\widehat\beta_{k+1}-\widehat\beta_k=G.\mathrm{slopeConstant}\log L_k,\qquad
a_{k+1}=a_k/L_k,\qquad
\log\tau_k=(\log\log\widehat\beta_k)^2-\tfrac12\log\widehat\beta_k .
$$

For $t\ge16$, $t-4\log t>0$ by its value at $16$ and its positive derivative. Hence for $\log\beta\ge16$,

$$
-\frac1{2\beta}
\le\frac{d}{d\beta}\left[(\log\log\beta)^2-\tfrac12\log\beta\right]
=\frac1\beta\left(\frac{2\log\log\beta}{\log\beta}-\tfrac12\right)\le0 .
$$

Integration gives $1\le(\tau_k/\tau_{k+1})^2\le\widehat\beta_{k+1}/\widehat\beta_k$. The step estimate then implies

$$
\big|\lVert\mathrm{core}\,z_k\rVert_1-\lVert\mathrm{core}\,z_{k+1}\rVert_1\big|
\le\left(\frac{G.\mathrm{slopeConstant}\log L_k}{\widehat\beta_k}
              +L_k^{-3/8}\right)\lVert\mathrm{core}\,z_{k+1}\rVert_1 .
$$

The coefficient tends to zero. Indeed $\widehat\beta_k=\widehat\beta_0+G.\mathrm{slopeConstant}\log(1/a_k)$, and the submitted mesh satisfies $\log L_k/\log(1/a_k)\to0$. Its stage bound gives $\log L_k\ge J(k+1)^2\log2$, with $J(k+1)\to\infty$. [Calendar and thresholds][clock] · [Mesh][mesh] · [Block lengths][growth]

Given $\epsilon>0$, take $m$ large enough that the last relative error is at most $1/2$ and $L_k^\epsilon\ge2$ for every $k\ge m$. Each of the two adjacent norms is at most $L_k^\epsilon$ times the other. Multiplying over the actual steps gives, for every $m\le n\le N$, period $p$ and raw label $x$,

$$
\left(\frac{a_m}{a_n}\right)^{-\epsilon}\mathrm{coreQuota}(C,4,n,N,p,x)
\le\mathrm{coreQuota}(C,4,m,N,p,x)
\le\left(\frac{a_m}{a_n}\right)^\epsilon\mathrm{coreQuota}(C,4,n,N,p,x).
$$

Both inequalities include zero coefficients. The threshold for $m$ depends on $C$ and $\epsilon$. The estimate applies to the pure Wilson labels of the fixed funded family. [Uniform interval estimate](OctoberCoreQuota.lean)

For every engineering horizon $d$, let $\mathrm{juice}(k)$ be the submitted product of column prices through level $k$, and $q_k=\mathrm{coreQuota}(C,d,k,N,p,x)$. For $C.\mathrm{ref}(d)\le m\le n\le N$ the original one-step inverse bound and the degree-four gap give

$$
 \mathrm{juice}(m) q_m\le \mathrm{juice}(n)(a_m/a_n)^{\max(d-4,0)}q_n,
 \qquad \mathrm{juice}(m) q_n\le \mathrm{juice}(n)q_m .
$$

At $d=4$, let $r=C.\mathrm{ref}(4)$ and assume $v=\lVert\mathrm{core}\,x\rVert_1>0$. Terminal normalization gives $q_r=v$ for each $N\ge r$ and every $p$. Since $\mathrm{juice}(r)\ge1$, for $r\le k\le N$,

$$
 \frac{v}{\mathrm{juice}(k)}\le q_k\le \mathrm{juice}(k) v,\qquad
 \log v-\log \mathrm{juice}(k)\le \log q_k\le\log v+\log \mathrm{juice}(k) .
$$

The published bound $\log \mathrm{juice}(k)/\log(1/a_k)\to0$ and $\log(1/a_k)\to\infty$ give, for every choice of cutoffs $N(k)\ge k$ eventually and every period sequence $p(k)$,

$$
 \lim_{k\to\infty}
 \frac{\log\mathrm{coreQuota}(C,4,k,N(k),p(k),x)}{\log(1/a_k)}=0 .
$$

[Column products and both estimates](OctoberCorePrices.lean) · [Funded-run exponent](FundedCoreTransport.lean) · [Compiler receipts](funded_true_steps_replay.json)

[step]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Matrix/Leading.lean#L11-L33
[quota]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Prices/FirstFloor.lean#L77-L100
[bond]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVNext/FREE_STRESS_CERTIFICATE/Couplings.lean#L14-L63
[span]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVNext/FREE_STRESS_CERTIFICATE/Low.lean#L133-L144
[clock]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L78-L118
[mesh]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Scale.lean#L99-L130
[growth]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Planned/CALIBRATED_MIXED_HISTORY/Bridge.lean#L29-L47
