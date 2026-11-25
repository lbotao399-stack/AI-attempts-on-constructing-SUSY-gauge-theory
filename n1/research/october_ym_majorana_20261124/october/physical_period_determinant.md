# The October Wilson determinant at fixed physical period

On the October run let $L=S.\mathrm{block}(s)$, $n=S.\mathrm{side}(s+1,k)$ and $\mu=L^{-1}$. Here $s$ labels the blocking step and $k$ labels the physical period. At gauge background $U$ the original determinant is

$$
\mathrm{fineMag}(U)=\frac12\log\det\mathrm{rankAux}(U)-\log\det\mathrm{grenade}(U).
$$

Let $P$ be its zero-background link functional `PoleTest` at the actual finest path. For color $i$, the source's $\mathrm{transverseMode}(P,i,j)$ uses polarization $1$ and opposite lattice momenta $\pm(2\pi j/n)e_0$. The recorded second Taylor coefficient carries $1/(2!n^4)$. With $h=2\pi/n$, the measured quantity is

$$
\mathrm{sample}(s,k)=\operatorname{Re}
\frac{\mathrm{transverseMode}(P,i,2)-2\,\mathrm{transverseMode}(P,i,1)
       +\mathrm{transverseMode}(P,i,0)}{h^2}.
$$

The periodic momentum at $j=2$ is admitted for $n=4$. Every scheduled side is a positive multiple of four. The top path's four Wilson jets provide all three modes from a single set of Wilson vertices $H$ at every volume. [Finite determinant](OctoberFiniteLoopSum.lean) · [Momentum grid](OctoberWilsonGrid.lean)

For the complex transverse trace $\mathrm{amena}(\mu,G,H.\mathrm{cast})$, `Firm` controls a periodic holomorphic continuation and its supremum. There are $b,K>0$, fixed before $\mu$, both field labels and the torus, such that

$$
\mathrm{width}=b\mu,\qquad \mathrm{height}\le K\mu^{-4}\qquad(0<\mu\le1).
$$

The zero-, one- and two-field insertions retain separate bounds under matrix products and inversion. In the final vector and ghost traces the two-field contact and the product of two one-field insertions both cost at most $K\mu^{-4}$. The two sectors share the startup scalar denominator on their respective vector spaces. [Vertex bounds](OctoberVertexCharges.lean) · [Scalar denominator](OctoberBareComplex.lean) · [Two field insertions](OctoberBareRegulatorOrders.lean) · [Uniform strip](OctoberBareTwoLegStrip.lean)

The source coefficient $\alpha_s$ is `alphaPay` for the same transverse trace integrated over the internal momentum torus. A third-derivative bound controls the external difference and the internal grid error. With width $b\mu$ and height $K\mu^{-4}$ the result is

$$
|\mathrm{sample}(s,k)-\alpha_s|
\le \frac{96\pi K\mu^{-4}}{n(b\mu)^3}
=\frac{96\pi K}{b^3}\frac{L^7}{n}.
$$

The constant precedes the run, the cutoff, the entire color sequence and every physical period. At each fixed $s$, $\mathrm{sample}(s,k)\to\alpha_s$ as $k\to\infty$. The October schedule gives $n=S.\mathrm{period}(k)\,L\,\exp(S.\mathrm{scale}(s))$. Its gentleness condition gives $\log L/S.\mathrm{scale}(s)\to0$. Hence, for all sufficiently large $s$ and all $k$,

$$
\frac{L^7}{n}
=\frac{L^6 e^{-S.\mathrm{scale}(s)}}{S.\mathrm{period}(k)}
\le \frac{e^{-S.\mathrm{scale}(s)/2}}{S.\mathrm{period}(k)}.
$$

[Finite-grid bound](OctoberFiniteMeshSlope.lean) · [Seventh-power estimate for every matching top path](OctoberBareSeventhPower.lean) · [Schedule calculation](OctoberPhysicalPeriod.lean)

Exchanging the two plane waves preserves the actual finite-torus Hessian. At its sampled momenta the external profile is even. The sharp fourth-derivative stencil bound and centered integration on each internal momentum cell then give, with the same width and height,

$$
|\mathrm{sample}(s,k)-\alpha_s|
\le \frac{5120\pi^2 K}{3b^4}\frac{L^8}{n^2}
= \frac{5120\pi^2 K}{3b^4}
\frac{L^6 e^{-2 S.\mathrm{scale}(s)}}{S.\mathrm{period}(k)^2}.
$$

For all sufficiently large $s$, $6\log L\le S.\mathrm{scale}(s)/2$, so the scale factor is at most $e^{-3S.\mathrm{scale}(s)/2}$. The group-dependent prefactor precedes every choice of run, color and period. [Parity, stencil and constants](second_order_wilson_sampling.md) · [Funded bound](OctoberFundedQuadratic.lean)

On the selected funded family $C$, take any period sequence $k(s)$, including a constant period. The secant $C.\mathrm{path}.\beta(s+1,k(s),s+1)-C.\mathrm{path}.\beta(s+1,k(s),s)$ is the fine-minus-coarse inverse-coupling increment. The two limits are

$$
\begin{aligned}
\lim_{s\to\infty}\frac{\mathrm{sample}(s,k(s))}{\log L}
 &=-G.\mathrm{slopeConstant},\\
\lim_{s\to\infty}
\frac{C.\mathrm{path}.\beta(s+1,k(s),s+1)-C.\mathrm{path}.\beta(s+1,k(s),s)+\mathrm{sample}(s,k(s))}{\log L}&=0.
\end{aligned}
$$

For the defining $SU(2)$ metric, the October adjoint Casimir is $8$ and the determinant slope is $-11\cdot8/(24\pi^2)=-11/(3\pi^2)$. The centered finite-size errors are absolutely summable along every period sequence, with a common tail estimate. [Funded limits and absolute series](OctoberFundedPhysicalSlope.lean) · [Tail estimate](physical_period_error_tails.md) · [Casimir](SU2Dimension.lean)

## Intervals of the selected Wilson trajectory

For each trial select levels $m<n\le N$, a period index $p$ for the inverse coupling, and a color $i_s$ and period index $k_s$ for each determinant. All choices can vary between trials. Write the color as an explicit argument of $\mathrm{sample}$. The exact scale increment is

$$
 S.\mathrm{scale}(n)-S.\mathrm{scale}(m)
 =\sum_{\substack{m\le s<n\\\mathrm{blocking\ steps}}}\log S.\mathrm{block}(s).
$$

For any $\varepsilon>0$, all sufficiently large $s$ satisfy
$|\mathrm{sample}(s,k,i)+G.\mathrm{slopeConstant}\log S.\mathrm{block}(s)|
\le\varepsilon\log S.\mathrm{block}(s)$ for every color and period. Otherwise choosing a failing pair at each failing step contradicts the all-period limit. Summation gives

$$
\lim_{m\to\infty}
\frac{\displaystyle\sum_{\substack{m\le s<n\\\mathrm{blocking\ steps}}}
  \mathrm{sample}(s,k_s,i_s)}
 {S.\mathrm{scale}(n)-S.\mathrm{scale}(m)}
=-G.\mathrm{slopeConstant}.
$$

The inverse-coupling secant at the common cutoff $N$ has the opposite limit. Hence

$$
\lim_{m\to\infty}
\frac{\displaystyle C.\mathrm{path}.\beta(N,p,n)-C.\mathrm{path}.\beta(N,p,m)
 +\sum_{\substack{m\le s<n\\\mathrm{blocking\ steps}}}\mathrm{sample}(s,k_s,i_s)}
 {S.\mathrm{scale}(n)-S.\mathrm{scale}(m)}=0.
$$

Each determinant is measured at its own finest cutoff $s+1$. Both inverse couplings are read from one history at $N$. [Interval proof](OctoberDeterminantWindows.lean) · [Kernel receipt](stationary_replay.json)
