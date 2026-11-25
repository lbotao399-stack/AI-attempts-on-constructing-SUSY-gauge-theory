# Plaquettes and filled Wilson loops on every tuned trajectory

For a finite four-torus of side $n\ge2$, write $V=n^4$. At bare inverse coupling $\beta\ge1$, let $r=\beta^{-1/2}$ and $H$ be the probability Haar mass of $\{u:G.\mathrm{chord}(u)\le r/4\}$. The source Haar estimate supplies a group constant $0<a\le1$ such that $H\ge a r^{G.\mathrm{lieDim}}$. Write $M=\mathrm{multiplier}(G,1/4)\ge1$ for the source's finite relative Haar integration bound. Both constants are independent of $\beta,n$. [Haar mass](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/RANK/Haar.lean#L170-L177) · [Multiplier](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/CORRECTED_COLUMNS/Haar.lean#L141-L173)

With $D=\dim_{\mathbb R}G.\mathrm{Mat}$, the actual multiplier is

$$
M=1+\sum_{\substack{j\ge0\\\mathrm{chord\ shells}}}
\bigl(3(j+1)\bigr)^D e^{-j/4}.
$$

The source tree removes $V-1$ of the $4V$ positive links. For the denominator, the $3V+1$ free links can all lie in the indicated Haar ball after gauge fixing. Every plaquette then has chord at most $r$ and price at most $r^2/2$. With $6V$ plaquettes the original partition therefore satisfies

$$
Z(\beta)\ge \exp[-\beta(6V)r^2/2]H^{3V+1}
=e^{-3V}H^{3V+1}.
$$

For the numerator, source plaquette elimination integrates $3V-3$ edges. The remaining four are the rims of the torus. For $x=G.\mathrm{chord}(u)/r$, the price identity $2G.\mathrm{price}(u)=G.\mathrm{chord}(u)^2$ gives

$$
e^{-\beta G.\mathrm{price}(u)/2}
=e^{-x^2/4}\le e^{1-x},
\qquad
\int e^{-x}\,dH_{G}(u)\le MH,
\qquad
Z(\beta/2)\le(eMH)^{3V-3},
$$

where $dH_G$ is probability Haar on one group copy. [Tree count](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/CORRECTED_COLUMNS/Tree.lean#L95-L126) · [Upper integral](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/CORRECTED_COLUMNS/Integrals.lean#L155-L183) · [Lower integral](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/CORRECTED_COLUMNS/Integrals.lean#L213-L230)

The derivative of $\log Z$ is minus the mean total energy, which decreases with bare coupling. Every positive plaquette $P$ has the same mean price. Hence

$$
\begin{aligned}
3V\beta\langle G.\mathrm{price}(U_P)\rangle_\beta
&=\tfrac\beta2\langle E\rangle_\beta
\le \log Z(\beta/2)-\log Z(\beta)\\
&\le 3V+(3V-3)(1+\log M)-4\log H,\\
\beta\langle G.\mathrm{price}(U_P)\rangle_\beta
&\le 2+\log M+
\frac{-4\log a+2G.\mathrm{lieDim}\log\beta}{3V}.
\end{aligned}
$$

This gives uniform convergence of the mean price to zero over all $n\ge2$. At $n=1$ the four original links have joint small-ball mass $H^4$. The same bound $E\le 3r^2$ gives $Z(\beta)\ge e^{-3}H^4$, while $Z(\beta/2)\le1$. Thus $\beta\langle G.\mathrm{price}(U_P)\rangle_\beta\le1-(4/3)\log H$ also at this side. [Finite pressure estimate for $n\ge2$](OctoberPlaquettePressure.lean)

On a successful trial of cutoff $N$, arbitrary physical period $p$, and coarse target in the full retained interval, the bare coupling lies between $\widehat\beta_N/2$ and $2\widehat\beta_N$, where $\widehat\beta_N=\bar\beta+G.\mathrm{slopeConstant}\,\mathrm{scale}(N)$. The side is the period times $\exp(\mathrm{scale}(N))$. Thus $N\to\infty$ implies $\beta\to\infty$ and $(\log\beta)/V\to0$ uniformly over those choices. Along every such sequence and for any choice of $P$,

$$
\limsup_{N\to\infty}\beta\langle G.\mathrm{price}(U_P)\rangle_\beta\le2+\log M,
\qquad
\lim_{N\to\infty}\langle G.\mathrm{price}(U_P)\rangle_\beta=0.
$$

[Trial band](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Gain/Motion.lean#L68-L78) · [All tuned paths](OctoberTunedPlaquette.lean)

Let $W$ be a continuous Wilson loop holonomy with a lattice filling by $A$ plaquettes, counted with multiplicity. The ordered boundary word is a product of the transported plaquette holonomies or their inverses. For a rectangle this follows by gluing its squares one at a time. At every gluing, rebase the new square at the first vertex of the shared boundary segment and multiply the boundary words there, so that the shared segment cancels with its reverse. The chord is unchanged by conjugation and inversion. Its product inequality and Cauchy–Schwarz give

$$
\begin{aligned}
G.\mathrm{chord}(W)^2
&\le A\sum_{\substack{1\le j\le A\\\mathrm{filling\ faces}}}
G.\mathrm{chord}(U_{P_j})^2,\\
\langle G.\mathrm{price}(W)\rangle_\beta
&\le A^2\langle G.\mathrm{price}(U_P)\rangle_\beta,\\
\mathbb P_\beta\!\left(G.\mathrm{chord}(W)\ge\delta\right)
&\le \frac{2A^2}{\delta^2}\langle G.\mathrm{price}(U_P)\rangle_\beta
\qquad (\delta>0).
\end{aligned}
$$

In particular the holonomy tends to the identity in probability for fixed lattice rectangles and for growing fillings with $A^2/\beta\to0$. [Filled-word bound](OctoberFilledWilsonLoop.lean)
