# Gram measurements on the funded Wilson hierarchy

Fix a simple gauge group, penalty $b>0$ and the run $R=\mathrm{Independent.fundedRun}(h_G,h_b)$. For each incoming order $p$, the refined order $p.\mathrm{refine}(q)$, table $S$, final witness $F$, phase almanac $L$, reader $Q$, contact devices $M$ and scaling sequence $X$ come from one application of `analytic_at_order`. In particular

$$
M.\mathrm{basis}=Q.\mathrm{port},\qquad
\mathrm{AllShapes}(F,Q.\mathrm{port}),\qquad
\mathrm{CommonOPE}(\mathrm{hierarchy}(F,Q)).
$$

The full-mesh Wilson limit at the selected periods gives the public hierarchy's unselected correlation. Its theory is the view of $F.\mathrm{action}$, and its selected character is $F.\alpha.\mathrm{atPoint}$. For every character $i$, the almanac $L$ supplies the realization $L.\mathrm{actors}(i)$. The same extraction gives the contact distribution, running inverse couplings and all secants. [Selection of the funded run](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Independent/ConstructionRun.lean#L14-L31) · [Public hierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/HierarchyBridge.lean#L27-L45) · [Full-mesh limit](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Finale/Program.lean#L115-L126)

For this same $F$, `Funded.coverage` uses the cutoff proof $R.\mathrm{makes}$. The cutoff proof $F.\mathrm{room.cutoff}$ has the identical proposition as its type. The funding package gives the logarithmic OPE estimates on $R.w$, $\mathrm{mutt}(R.\mathrm{family.path.levels},R.Q)$ and $R.\mathrm{doors}$. Combining these estimates with the OPE services on $F$ pays for every portfolio. For every ultrafilter $U$ finer than the fused order and every finite horizon $D$, portfolios exist. Every such portfolio $V$ admits fitted bases $Y$ with

$$
\mathrm{PricedIn}(F,V,Y),\qquad
\lim_{k\to\infty}
  \left\|\mathrm{inBasis}(F,V,k,d,Y(k,d))-\mathrm{model}(R.\mathrm{family},d)\right\|=0
\quad (0\le d\le D).
$$

The norm is the operator norm of the real bilinear form on the free field quotient. Each fitted basis may depend on $U,D,V$. The physical quotient and the OPE reader were fixed before these choices. [Exact funding suppliers](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/R2I/Campaign/Accepted.lean#L86-L106) · [Portfolio on the prescribed ultrafilter](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Weak/Reading.lean#L54-L67)

Fix free fields $u,w$ of degree $d$. In the public hierarchy $T=\mathrm{hierarchy}(F,Q)$, use the two tags $a$ given by the fitted field $Y(k,d)u$ and the time reflection of $Y(k,d)w$. The detector point $V.\mathrm{detector}(k)$ is separated for every $k$, so the phase mixture identity gives

$$
\begin{aligned}
&\int \operatorname{Re}T.\mathrm{correlation}
  (\mathrm{some}\,i,a,V.\mathrm{detector}(k))\,dT.\mathrm{phaseMeasure}(i)\\
&=\operatorname{Re}T.\mathrm{correlation}
  (\mathrm{none},a,V.\mathrm{detector}(k))\\
&=\mathrm{inBasis}(F,V,k,d,Y(k,d))(u,w).
\end{aligned}
$$

The character correlation is continuous on the compact character space and integrable for its probability measure. Taking real parts therefore commutes with the integral at each $k$. The displayed averages converge to $\mathrm{model}(R.\mathrm{family},d)(u,w)$ by the operator-norm limit. [Public phase average](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L124-L134) · [Real part under integration](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace/Estate.lean#L192-L201) · [Time-reflected second slot](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Matrix/Stability.lean#L110-L127) · [Fitted Gram form](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Weak/Compatible.lean#L166-L170)

The first extension on $(F,X)$ supplies a clean determining board in degree four. Its chart is resident on that same scaling sequence. The finite-regulator reading of derivative order $j$ changes by $(-1)^j$ upon reversing the rows. This determines the parity of individual regulator jets. The measured continuum comparison on the board concerns derivative order zero. [Resident chart](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Position/Four.lean#L24-L33) · [Reversal law](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Parity/End.lean#L15-L18)

At each period and for each word of fields, one kernel gives the five `Poppy.Margins` conditions simultaneously for every derivative horizon. Each one-step forward difference in `Fallow.rake` and `FullVolume.gKernel` acts by $f\mapsto [f(\cdot+e)-f(\cdot)]/t$ for the same lattice unit step $e$ and mesh spacing $t$. Induction on the ordered list of steps gives equality of both finite differences. Compact bounds through one order higher yield convergence for shifted stencils, their multilinear interpolants, and the continuum directional derivatives. The [calibrated column calculation](funded_true_steps.md) gives the original `TrueSteps` condition on this funded run. Identifying this family with the one supplying `Oasis.Floral`, including its finite field factory and analytic dependence on the reference coupling, remains open. [Forward differences](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVExtension/Fallow/Plow.lean#L16-L26) · [Compact bounds](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Region.lean#L35-L40) · [Five margin conditions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVExtension/Poppy/Fountain.lean#L16-L21) · [Full habitat](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Measured.lean#L11-L35)
