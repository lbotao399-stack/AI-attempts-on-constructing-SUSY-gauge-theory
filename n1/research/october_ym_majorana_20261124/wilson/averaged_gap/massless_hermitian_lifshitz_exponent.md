# The Lifshitz exponent of the massless Hermitian second lift

Fix any finite Wilson and October stiffnesses $\beta,z_1,z_2\ge0$ and both original patches and branch hypotheses. Use the original massless two-block law, normalized by the absolute joint Pfaffian or any nonzero complementary comass. Either integrate the final field or prescribe it arbitrarily on each torus. Let $\mu$ be any subsequential weak limit of the expected normalized eigenvalue counts of $\operatorname{Re}L_2$ on growing admissible cubic tori. There are constants $c,C>0$ such that for all sufficiently small $u>0$,
$$
c u^{-2}\log(1/u)\le-\log\mu([0,u])\le C u^{-2}\log(1/u).
$$
In particular
$$
\lim_{u\downarrow0}
\frac{\log[-\log \mu([0,u])]}{\log(1/u)}=2 .
$$
The parameter $u$ is the eigenvalue of the Hermitian part in its original units. The bounds are uniform in the prescribed terminal field at the stated fixed stiffnesses.

**Trial pair on one box.** On the infinite periodic reference cover, where the thermal seam is absent, take fine identity links and the [period-nine intermediate mismatch with $\cos\theta=-1/8$](wilson_rare_support_review.md#two-deterministic-periodic-test-pairs). It has a nonzero constant charged intermediate section $y$, annihilated by $Q_2$, with constant fine section $x=\sqrt3 Q_1^\dagger y$, annihilated by $D_W(0)$. Also $Q_1x=\sqrt3 y$, because $Q_1Q_1^\dagger$ is the identity on these constant sections. Consequently the reference joint null equations and all three terms of its real form vanish on this pair.

Take an embedded box of $R$ nine-cells per side away from the thermal seam. Multiply both sections by the same scalar cutoff, constant on each nine-cell, equal to one on the central box of side $R/4$, supported on the box of side $3R/4$, with differences across adjacent cells bounded by $8/R$. A piecewise linear function of the maximum coordinate distance from the center has these properties for large $R$. Write $x,y$ for the resulting pair normalized to $\|y\|=1$; the fine norm is bounded uniformly in $R$. The squared normalization of the unnormalized intermediate vector is between fixed positive multiples of $R^4$. Both $Q_1,Q_2$ commute with this simultaneous cutoff on their input and output spaces. On the reference fields the squared massless form therefore consists only of the internal and boundary Wilson half-gradient, bounded by $C/R^2$. In the fine equation the only cutoff commutator is that of the eight Wilson hops, whose norm on the normalized pair is at most $C/R$.

Require all fine and intermediate links of the box and a fixed halo to be within adjoint tolerance $r$ of the reference. Telescoping the finite products in $Q_1,Q_2$ changes their action on the supported fields by at most $Cr$ times the field norms. The vector of covariant fine first differences also changes in norm by at most $Cr$. Hence for the sampled links the real joint form $J(x,y)$ and the first residual $r_1=L_1x-\sqrt3Q_1^\dagger y$ satisfy
$$
J(x,y)=W(x)+\|Q_1x-\sqrt3y\|^2+\|Q_2y\|^2
\le C(R^{-2}+r^2),\qquad
\|r_1\|\le C(R^{-1}+r).
$$
The first residual uses the full Wilson operator, including its first differences. Its change on the finite-range stencil is bounded by $Cr$ by the same telescoping estimate.

**Exact Schur form and counting.** In disjoint separated halos use one such pair for each successful box. For any linear combination give its two fields the same coefficients. The squared norm of the intermediate vector is then the sum of the squared coefficients. The residuals and all terms before squaring in $J$ have disjoint supports across halos. The above inequalities therefore hold for the combination, with the factors $\|y\|^2$ and $\|y\|$, respectively.

The global exact fine lift is $x_s=x-L_1^{-1}r_1$, with $\|L_1^{-1}\|\le54$. At zero mass $J$ is a sum of squared norms, and $J(w,0)\le C\|w\|^2$ uniformly. Thus the nonlocal correction obeys
$$
\langle y,\operatorname{Re}L_2\,y\rangle=J(x_s,y)
\le 2J(x,y)+2J(L_1^{-1}r_1,0)
\le C_0(R^{-2}+r^2)\|y\|^2 .
$$
The min–max principle gives at least one eigenvalue at most $C_0(R^{-2}+r^2)$ per successful box, simultaneously in the full finite system.

**Local cost and lower count.** The [conditional Haar fraction](joint_pfaffian_boxes.md#an-explicit-haar-fraction) for a cap of radius $r/2$ about a prescribed link obeys $c_d(r/2)\ge c r^{2d+3}$ for $0<r\le1$, at fixed degree $d$. This angular cap has adjoint tolerance $r$. The interpolation applies to the full tensor norm [with the same constants at every source order](logarithmic_joint_sources.md). There are at most $C R^4$ relevant fine and intermediate links, affected noise factors and fine plaquettes, with degrees at most $48$ and $24$ per link. Restoring their Wilson and original tag-summed October prices costs at most $C(\beta+z_1+z_2)R^4$, by the [fixed-terminal insertion bound](joint_pfaffian_boxes.md#removing-the-affected-tag-factors). Consequently each prescribed halo succeeds with probability at least
$$
\exp[-C R^4(1+\beta+z_1+z_2+\log(1/r))] .
$$
For fixed $R$ a positive multiple of $(N/R)^4$ such disjoint halos fit off the seam for sufficiently large fine side $N$. The intermediate dimension is $12(N/3)^4$. Linearity of expectation gives the lower bound
$$
c R^{-4}\exp[-C R^4(1+\beta+z_1+z_2+\log R)]
$$
on the expected fraction of Hermitian eigenvalues at most $2C_0/R^2$ after setting $r=1/R$. Independence between halos is not required. For fixed small $u>0$ choose $R=\lceil\sqrt{2C_0/u}\rceil$. The interval $[0,u]$ is closed, so its limiting measure dominates the limsup of these finite-volume masses.

**Matching upper count from fine plaquettes.** Partition the torus into rectangles of $R$ to $2R$ nine-cells along each axis, where here $R=\lfloor u^{-1/2}/1024\rfloor$. In each rectangle use the lower corners of disjoint fine two-site cubes as anchors. There are at least the fine rectangle volume divided by 81 such anchors. At each anchor test the two forward plaquettes in the coordinate planes $01,23$. Call its test weak if the least singular value of their stacked adjoint differences is at most $h=256\sqrt u$.

Freeze all intermediate links and all fine links except one private link from each of these two plaquettes at a particular anchor. The [two-quaternion integration](massless_joint_inverse_moments.md) gives Haar probability at most $C h^2$ for this test. As these two links vary, the bounded Wilson prices and the [local deletion of affected first-kernel factors and tags](joint_pfaffian_boxes.md#removing-the-affected-tag-factors) cost a factor at most $e^{C(\beta+z_1)}$ in the ratio. The entire second kernel is constant when the intermediate links are fixed, also for a prescribed terminal field. The comass supremum costs a fixed factor relative to its unrestricted Haar integral by the degree-48 interpolation in these two links. Hence the conditional weak-test probability is at most $C e^{C(\beta+z_1)}h^2$, uniformly in all exterior links. Other anchor predicates are exterior measurable. In a rectangle with $M$ anchors a union bound over subsets and repeated conditional integration bound the probability that at least half its anchors are weak by
$$
2^M[C e^{C(\beta+z_1)}h^2]^{M/2}
\le\exp[-cR^4\log(1/u)]
$$
for all sufficiently small $u$ at the given stiffnesses.

On any remaining rectangle the strong anchor set has density at least $1/162$. Telescoping its disjoint plaquette pairs gives $h^2\|x_{\rm strong}\|^2\le8W$, with $W$ the internal fine half-gradient. For the fine site norms $f$ and their mean $\bar f$, Cauchy–Schwarz on the strong set gives $V\bar f^2\le324(\|f_{\rm strong}\|^2+\|f-\bar f\|^2)$, where $V$ is the fine rectangle size. The scalar Neumann gap and the diamagnetic inequality give $\|f-\bar f\|^2\le2(9R)^2W$. Together these yield the [bare two-plaquette rectangle inequality](../ward_ensemble/bare_wilson_plaquette_gap.md),
$$
\|x\|^2\le[2592/h^2+650(9R)^2]W .
$$
Within the joint block $\|y\|^2\le(2/3)(\|x\|^2+\|Q_1x-\sqrt3y\|^2)$. Since $(5/3)(2592/256^2+650\cdot81/1024^2)<1/4$, the local form strictly exceeds $u(\|x\|^2+\|y\|^2)$ for a nonzero pair at small $u$. In every exceptional rectangle impose $y=0$, where the internal $3^4$-cell bound $W+\|Q_1x\|^2\ge\|x\|^2/54$ suffices. Restoring nonnegative interrectangle bonds and taking the actual first Schur lift gives a strict Hermitian compression above $u$. The [rank argument](logarithmic_joint_tail.md) bounds the relative low count by the fraction of nine-cells in the exceptional rectangles. Its expectation is therefore at most $\exp[-c u^{-2}\log(1/u)]$ for sufficiently small fixed $u$ and sufficiently large $N$.

Pass this upper estimate to a weak limit on the relative open interval $[0,u+s)$, then send $s\downarrow0$. Combining with the preceding lower count gives
$$
c u^{-2}\log(1/u)\le-\log\mu([0,u])
\le C\,u^{-2}(1+\beta+z_1+z_2+\log(1/u)).
$$
Taking logarithms and dividing by $\log(1/u)$ proves the exponent. The squared Schur-form estimate here concerns $\operatorname{Re}L_2$.

[Independent AI scope review](massless_lifshitz_scope_review.md)
