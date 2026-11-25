# The trace pair against the whole unit ball of finite Wilson probes

Fix the funded October $SU(2)$ family, an extracted order $p(k)$, and its unselected table $S$. Take the registered representative $v$ of the degree-four centered trace $\Theta$ of the designated phase. Fix a center $o$ of positive time and a unit Euclidean direction $n$. At spacing $a_N$, let $W$ be the product of the two insertions of $v$ at the wrapped coordinatewise ceiling addresses of $o+rn/2$ and $o-rn/2$. Write $\langle\cdot\rangle$ for the normalized Wilson integral at $(N,p(k))$. The same $v$ is used throughout. [Raw-site representatives and limits](OctoberWilsonRawSites.lean) · [Wilson law](OctoberWilsonLatticeBridge.lean)

Reflect time through the site plane at zero. For a probe $V$, $\theta V$ is the complex conjugate of $V$ on the reflected link configuration. In the supremum below $V$ ranges over the source's bounded, measurable, gauge-invariant functions of the links strictly inside the positive half. Its reflection seminorm is $\|V\|^2=\langle(\theta V)V\rangle$. At every cutoff for which $W$ belongs to that half and the bare coupling $\beta$ is nonnegative,

$$
\sup_{\|V\|\le1}
\left|\langle(\theta V)W\rangle-\langle\theta V\rangle\langle W\rangle\right|^2
=\langle(\theta W)W\rangle-|\langle W\rangle|^2.
\tag{1}
$$

Indeed the published seam positivity gives a positive semidefinite Hermitian form by polarization on this complex vector space. Reflection invariance gives $\langle\theta W\rangle=\overline{\langle W\rangle}$, and $\langle 1\rangle=1$. The right side of (1) is the squared seminorm of $W-\langle W\rangle$. Cauchy–Schwarz bounds the left side by that number. If it is positive, the normalized residual itself attains equality. If it vanishes, every pairing with the residual vanishes. Boundedness is required separately at each cutoff. Lean checked the equality between the reflected site word and the finite Gram pairing and the sharp constant in Cauchy–Schwarz on this entire probe space. [Finite Gram proof](OctoberWilsonReflectedSiteGram.lean) · [Kernel receipt](reflected_site_gram_replay.json) [Finite seam and probe hypotheses](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Cells/Cut.lean#L109-L118) · [Finite Cauchy–Schwarz and Hermiticity](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Cells/Polar.lean#L47-L86) · [Wilson seam positivity](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Slice/Reflection.lean#L98-L108)

Every side is divisible by four. For sufficiently small $r>0$ the two points lie at strictly positive time. For all sufficiently large periods their fixed coordinates are below half the period. At each such period the finite stencils lie strictly between the two time seams for every sufficiently fine mesh. The selected history at level $m=N$ gives $\beta=C.\mathrm{path}.\beta(N,p,N)>0$ for every mesh and period. Continuity on the compact configuration space bounds each individual $W$. [Side divisibility](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Scale.lean#L67-L76) · [Local stencil](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L11-L23) · [Positivity at the finest level](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Overlay/Engine.lean#L31-L32)

For the four-point term, reflect the two **already rounded** sites and apply the reflected, conjugate token. Once $N$ reaches the reference level of $v$, the finite reflection identity gives precisely $\theta W$ on the mesh tail. The reflected tags converge to the reflected continuum points since reflection is an isometry. For each fixed small $r>0$ all four limit points are distinct. The full mesh and subsequent extracted-period limits of the right side of (1) therefore equal

$$
\langle(\theta W_r)W_r\rangle_S-|\langle W_r\rangle_S|^2
=\|(1-\Pi_S)W_r\|_S^2,
\qquad W_r=\Theta(o+rn/2)\Theta(o-rn/2),
$$

where $\Pi_S$ projects onto the unit vector of the unselected table. This identity uses only one four-site and one two-site measurement. Arbitrary site paths approaching the prescribed points are allowed in the full mesh theorem. [Microscopic reflection and reality](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Extraction/Pairs.lean#L17-L19) · [Position rows](OctoberWilsonRawSites.lean) · [Continuum Gram form](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Schwinger.lean#L68-L87)

The packet through degree three is a scalar multiple of the unit. Thus the [reflected OPE estimate](reflected_two_cluster_ope.md) gives, for every $\epsilon>0$ and sufficiently small $r$,

$$
\|(1-\Pi_S)W_r\|_S\le r^{-4-\epsilon}.
$$

With the published weight $r^8\log^2(r^{-1})$, choose $\epsilon=1/2$. The weighted limiting supremum of the absolute connected pairing in (1) is at most $r^{7/2}\log^2(r^{-1})$. Translation and rotation invariance on the unselected table identify the empty-word expectation at this center and direction with the time-axis two-point function. It has weighted limit $9/\pi^4$. Applying the triangle inequality and $|\langle\theta V\rangle|\le1$ gives

$$
\lim_{r\downarrow0}\lim_{k\to\infty}\lim_{N\to\infty}
\sup_{\|V\|\le1}
\left|r^8\log^2(r^{-1})\langle(\theta V)W\rangle
-\frac{9}{\pi^4}\langle\theta V\rangle\right|=0 .
\tag{2}
$$

The inner two limits in (2) exist: at each cutoff the supremum equals $\|r^8\log^2(r^{-1})W-(9/\pi^4)1\|$ by the same extremizer argument. Expanding its squared seminorm uses the same two finite moments as (1). The optimizing probe may depend on the spacing, period and separation. A normalized insertion with nonzero $\langle\theta V\rangle$ also inherits the coefficient if $\|V\|/|\langle\theta V\rangle|\le C r^{-\gamma}$ on the ordered cutoff tails for some $C>0$ and $\gamma<4$. Choose $0<\epsilon<4-\gamma$. Applying the continuum bound first with $\epsilon/2$ leaves a strict margin to $r^{-4-\epsilon}$ for $r<1$, so (1) gives that latter bound for the finite connected seminorm on the same ordered tails. After dividing by the mean, the weighted connected term is at most $C r^{4-\gamma-\epsilon}\log^2(r^{-1})\to0$. This statement applies to one-sided insertions in the positive pure Wilson reflection form. The signed Wilson–Majorana sea would require a representation and a bound for its own normalization. [Independent AI scope review](reflected_raw_trace_review.md) · [Trace normalization](raw_trace_sites.md) · [Selected scalar and reflected short-distance limit](reflected_two_cluster_ope.md)
