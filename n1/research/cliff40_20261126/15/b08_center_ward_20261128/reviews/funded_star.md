# The 24-plaquette test on the clamped October history

Independent scientific review for issue 149, 29 November 2026. At fixed physical period take a nonempty prefix of the October gauge kernels, the normalized adjoint Majorana extension, an integrated terminal gauge field and zero terminal fermion. Let $N$ denote the fine side, $\beta$ the fine Wilson stiffness and $g_N^2=4/\beta$. For $m\ge-g_N^2/720$ the test below bounds the negative vacuum fraction and every fine-row integral uniformly in the prefix. It also allows initial signed Wilson couplings of magnitude at most $\beta$ and uses their own signed clamped partition. The previously published flat-entropy proof already gives stronger mass endpoints for the ordinary unmodified clamped ensembles. [Funded history][history] · [Earlier mass interval][flat]

**Deletion on one rectangle.** Use independent uniforms to realize the actual site-frame and bond-conditional tags and use the original noise independently at each bond and stage. The same sampled site tag is shared by its incident bonds. Write $\ell$ for the final odd blocking factor, $L$ for the product of the factors, $Q$ for the last fermion average and $Q_L$ for the ordered product of averages. The fine precision and terminal contact satisfy
$$
 A=D_W(m)+L^{-1}Q_L^\dagger c_L^{-1}Q_L,\qquad
 c_1=0,\qquad c_L=\ell^{-1}(I+Q c_{L/\ell}Q^\dagger),\qquad
 \ell^{-1}I\le c_L\le3I/(2\ell).
$$
The weight includes $\det(c_L)^{1/2}$. In a rectangle of sides between $B$ and $2B$, delete every terminal cell whose penalty or contact changes with its internal fine links. At fixed uniforms and exterior, the surviving terminal skew matrix and determinant are constant on the fiber. No differentiability of the frame or predictor selectors enters. [Sampling and deletion][delete]

On a private-link geodesic of quaternion angle $u$, the two nonconstant adjoint color coefficients have rank one and carry phases $e^{\pm2iu}$. Each Wilson hop has spin rank two. Completing each forward block by its negative transpose gives skew rank four, so its corresponding two-form cubed vanishes. The two even forms commute with each other and with the constant skew part, including the entire surviving terminal contribution. Their exterior exponentials have degree at most two in each of the two phases. Every fixed fine-row evaluation thus has Laurent powers $-2,-1,0,1,2$, including at singular configurations. The supremum of these evaluations over any fixed bounded family of row tuples is a tensor seminorm; a scalar functional attaining its value at the evaluation point suffices in the planar polynomial estimate. The Wilson staple has norm at most $6\beta$. [Single-link ranks][five] · [Planar polynomial estimate][planar]

**Remaining mass margin.** Let $D=(219/41)(3\beta+4)$ be the resulting conditional orientation-density bound and $H$ the lower mean of the 24-face capped statistic. The star calculation uses 23 remaining private edges after fixing the candidate axis and gives $H>171/10$. Take $z=1/1000$ for the positive slack in the star test, $\epsilon=1/20000$ and
$$
 d=\frac{H-4z}{192D},\qquad h=m+(1-\epsilon)d .
$$
The mass margin at the lower endpoint satisfies
$$
 \liminf_{N\to\infty}\frac{h}{g_N^2}\ \ge\
 \frac{(1-\epsilon)(171/10-4z)41}{192\cdot2628}
 -\frac1{720}=\frac{252383}{1261440000000}>0.
$$
With $B=\lfloor c_0z/\sqrt d\rfloor$ for a sufficiently small fixed $c_0>0$, the probability of a low empirical star average in a designated rectangle of the deleted law is at most $p_B=81e^{-cB^4}$ for every nonzero source norm. The good event $G$ requires all rectangles to pass. On $G$ the bare covariant Wilson half-Laplacian $W=\operatorname{Re}D_W(0)$ satisfies $W\ge dI$ for all spin seams, since their restrictions to open rectangles are vertex sign coboundaries. Thus $\operatorname{Re}A\ge\epsilon W+hI$. [24-face count and rational test](plaquette_star_window.md)

**Localized fine insertions.** Let $P$ project onto at most $v$ fine sites. The matrix block norms of $e^{-s\epsilon W}$ are dominated by the scalar periodic heat kernel, whose diagonal is at most $C_\epsilon[(1+s)^{-2}+N^{-4}]$ by the product Fourier formula. The compressed semigroup norm is bounded by one and by $C_\epsilon v[(1+s)^{-2}+N^{-4}]$. Integrating $e^{-hs}$ below and above $s=\sqrt v$ yields
$$
 \|P(\epsilon W+hI)^{-1}P\|
 \le\min\{h^{-1},C_\epsilon\sqrt v\},\qquad hN^2\ge1.
$$
Here $v/(hN^4)\le\sqrt v$ for $v\le N^4$. Normalize each global test row to norm at most $\sqrt h$ and each $v$-site test row to norm at most $[\min(h^{-1},C_\epsilon\sqrt v)]^{-1/2}$. Let $F_q$ be the supremum of absolute complementary evaluations on $2q$ such rows. Wick's formula factors its matrix through the contraction $(\epsilon W+hI)^{1/2}A^{-1}(\epsilon W+hI)^{1/2}$. The sitewise charge inverse preserves each end row's norm and support. The exterior Gram inequality on each list of smoothed rows gives $F_q\le F_0$ on $G$, also for nonorthogonal mixed tuples. A pair in a terminal cell has squared local cost $t=\min(h^{-1},C_\epsilon L^2)$. [Gram and heat estimates][cell]

**Restoring the terminal cells.** Write $I_q$ for the full integral of $F_q$ including the terminal contact and $M=\max_q I_q$. On each affected terminal site the six elementary skew pairs have per-pair norm product at most $\ell/L$. Expand their insertion forward, apply $p_B$ to every deleted source degree, expand the negative insertion in reverse, and restore the upper/lower contact ratio. For at least two factors there are at most $C[(B/L)^4+(J+4)^4]$ affected pairs at final stage $J$. Summing over rectangles bounds the full exceptional integral at each order by $\lambda M$ with
$$
 \log\lambda\le 4\log N+\log81-cB^4+
 C[(B/L)^4+(J+4)^4]
 [\log(1+3/(2\ell))+2\log(1+(\ell/L)t)].
$$
The volume term is at most $CB^4\log(2+L)/L^4=o(B^4)$ uniformly since the first factor tends to infinity. For the stage term use $J^2\log2\le\log\ell$, $\ell/L\le1/\ell$ and $h^{-1}\le C\beta$. Its upper bounds are $C\log^3(2+\beta)$ for $\ell\le(2+\beta)^4$ and $C(1+\log^2\ell)(1+\beta)/\ell$ thereafter. With a single factor the final gauge kernel integrates to one, the contact is constant, and the pair norm product is at most one. Its entire logarithmic insertion cost is at most $C[1+(B/L)^4]\log(1+t)=o(B^4)$ using $t\le\min(C\beta,C_\epsilon L^2)$. The October running law gives $\beta/\log N\to11/(3\pi^2)$, and $B^4\ge c'\beta^2$ eventually. Consequently $\lambda\le Ce^{-c''\beta^2}$ uniformly over all nonempty prefixes. [Funded support count][history] · [Two insertion expansions][delete]

On $G$ the oriented vacuum is positive by continuation to heavy mass at fixed field. Therefore
$$
 M\le I_0+\lambda M,\qquad Z_{\rm clamped}\ge I_0-2\lambda M,\qquad
 \frac{\int F_q\,\det(c_L)^{1/2}}{Z_{\rm clamped}}\le(1-3\lambda)^{-1},
 \qquad \Pr_{\rm abs}(\operatorname{Pf}<0)\le\frac{\lambda}{1-\lambda}.
$$
The integral includes the Wilson weight and independent sampling variables. Top-degree saturation gives $M>0$, hence $I_0>0$ once $\lambda<1$. Returning to unit rows restores $h^{-q}$ for global rows or the product of the individual support costs above. The exceptional bound for a given source order is in units of $M$. For an original unmodified bare signed normalization, the center-moment step would additionally require control of the clamped terminal factors across fundamental center lifts. Those factors depend on the sampled October gauge history. [Bare sparse comparisons](twisted_sectors.md)

[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_october_clamped_sources.md
[flat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md
[delete]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/october_local_terminal_deletion.md
[five]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/five_mode_link_window.md
[planar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/planar_wilson_link_density.md
[cell]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_cell_source_bound.md
