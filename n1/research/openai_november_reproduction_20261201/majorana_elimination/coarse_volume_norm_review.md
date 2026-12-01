# Complete marked coefficient budget after coordinate elimination

Independent scope review by OpenAI Codex for Li Botao. Let $R$ contain the sites on the side-$h$ grid of the [coordinate elimination](coordinate_decimation.md), $E$ its complement, $n=6|R|$, and $\lambda_h$ the scalar Dirichlet gap. Keep the physical spin seam, unnormalized Wilson gauge measure $d\mu_{\rm g}$, and thermal signed normalization $Z_m$. Assume $m\ge-\lambda_h/2$, $h\ge3$, and the periods and transfer assumptions of the cited source estimates.

**Normalization and kernel.** Saturating each of the six mass pairs at every retained site multiplies the Grassmann integral by its full retained top. The factorials are already included in the site-mass polynomial. Its surviving coefficient is the eliminated charge-normalized Pfaffian $F_E>0$ because the retained mass block has normalized leading coefficient one. The complete local mass theorem gives
$$
 0<\frac{\int F_E\,d\mu_{\rm g}}{Z_m}\le (1+m)^{-n}.
$$
For all spacetime periods at least four the sharper bound is $c(m)^n$, where $c(m)$ is the periodic scalar spatial average of $(4+m-\sum_{i\;\mathrm{spatial\ axes}}\cos p_i)^{-1}$. In the original mass cap $|m|\le1/2592$ one has $c(m)<2/7$. Only the spectator-free saturation is used here. [Physical site-mass theorem][mass] · [Periodic diagonal bound][scalar]

Let $B$ be the orthogonal projection onto eliminated sites adjacent to $R$. For $h\ge3$ these neighbor sets are disjoint, each with eight sites. The sum of the eight squared Wilson hopping projectors from a retained site is $4I$. Thus $\|D_{ER}\|,\|D_{RE}\|\le2$, and both act through $B$. Write $W_E=\operatorname{Re}D_{EE}-mI$. The killed boundary edges and the Dirichlet gap give $W_E\ge B/2$ and $W_E\ge\lambda_h I$. Consequently $\operatorname{Re}D_{EE}\ge B/4$ and $\operatorname{Re}D_{EE}\ge (\lambda_h/4)I+B/8$. Substituting $y=D_{EE}^{-1}Bx$ in the first bound gives $\|BD_{EE}^{-1}B\|\le4$. Substituting $y=-D_{EE}^{-1}D_{ER}x$ in the second gives
$$
  \tfrac{\lambda_h}{4}\|y\|^2+\tfrac18\|By\|^2
   \le2\|x\|\|By\|,
 \qquad \|y\|^2\le (32/\lambda_h)\|x\|^2 .
$$
The retained Dirac matrix $S=D_{RR}-D_{RE}D_{EE}^{-1}D_{ER}$ therefore satisfies $\|S\|\le m+4+2\cdot4\cdot2=m+20$, since $D_{RR}=(m+4)I$.

**All retained coefficients.** Let $M=m+20$ and $K=C_R S$, where $C_R$ is the retained unitary charge. In $\exp(-\lambda_R^TK\lambda_R/2)$ the coefficient on a retained subset $I$ of size $2j$ is the signed Pfaffian of $K_{II}$. If $\sigma_1,\ldots,\sigma_n$ are the singular values with one entry from each skew pair, the squared coefficient sum on the $2j$th exterior power is
$$
 \sum_{|I|=2j\;\mathrm{retained\ subsets}}|\operatorname{Pf}K_{II}|^2
   = \sum_{|J|=j\;\mathrm{singular\ pairs}}
                \prod_{l\in J}\sigma_l^2 \le {n\choose j}M^{2j}.
$$
Indeed unitary congruence acts unitarily on this exterior power. In paired skew normal form only whole pairs contribute. Cauchy–Schwarz on each degree and then on the degree sum, with $u=M^{2/3}$, yield
$$
 \sum_{I\;\mathrm{even\ retained\ subsets}}|\operatorname{Pf}K_{II}|
 \le\sum_{j=0}^{n}\sqrt{{2n\choose 2j}{n\choose j}}M^j
 \le (1+u)^n(1+M^2/u^2)^{n/2}=(1+M^{2/3})^{3n/2}.
$$
Here the two binomial sums before taking square roots are bounded by $(1+u)^{2n}$ and $(1+M^2/u^2)^n$. The coefficient $\ell^2$ norm is exactly $\prod_l(1+\sigma_l^2)^{1/2}$. These computations hold at every retained zero.

The normalized joint density on fine gauge links and retained fermion coordinates is $Z_m^{-1}F_E\exp(-\lambda_R^TK\lambda_R/2)$, with the inherited charge orientation in the retained integral. Its coefficient $\ell^1$ norm integrated against $d\mu_{\rm g}$ is bounded by $[c(m)(1+M^{2/3})^{3/2}]^n$. Throughout the mass cap this is less than $7^n$, since $M<(68/25)^3$ and $(1+(68/25)^2)^3<(49/2)^2$. Every bounded gauge spectator costs its supremum norm, including functions of the entire gauge history. Pushing this signed density through a normalized positive gauge kernel with the retained fermion coordinates fixed preserves the bound by the triangle inequality and integration of the kernel. For $2p$ retained rows of unit norm, the undivided marked coefficient instead costs at most $c(m)^n M^{n-p}$ for $p\le n$. Apply a unitary coordinate change sending their span into the first $2p$ slots. Their exact multiplier is the square root of their Gram determinant, at most one, and the complementary skew compression has norm at most $M$.

**Fine marks surviving the patch.** For $2p$ original linear fermion rows $F_i$, Grassmann completion of the square evaluates each row on its eliminated part or on its shifted retained part $F_{i,R}-F_{i,E}D_{EE}^{-1}D_{ER}$. The latter has norm at most $b\|F_i\|$ with $b^2=1+32/\lambda_h$ by the preceding bound on $y$. The eliminated covariance has norm at most $\delta^{-1}$, where $\delta=m+\lambda_h>0$. A choice of $2j$ eliminated rows therefore costs at most $\delta^{-j}$ times their row-norm product. This follows from their Gram-volume factor and the Pfaffian bound on the covariance compressed to their orthonormalized directions. Integrate the remaining $2p-2j$ rows by the retained complementary Pfaffian, preserving all contractions at coincident sites. For a bounded gauge spectator $O$, the absolute normalized complete marked integral is bounded by
$$
 c(m)^n\sup_U\left(|O(U)|\prod_{i=1}^{2p}\|F_i(U)\|\right)
 \sum_{\substack{0\le j\le p,\;p-j\le n\\\mathrm{eliminated\ pair\ counts}}}
 {2p\choose 2j}\,\delta^{-j}M^{n-p+j}b^{2p-2j}.
$$
Rows beyond the exterior dimension contribute zero. The formula includes the vacuum, top saturation, eliminated contacts and gauge-dependent rows. Products or sums of the existing clover and Wilson source rows follow by expansion with their actual coefficients and ordered factors.

**Scope.** The donor's `Stated` is the gauge integral of the coefficient norm, and its `sheer` estimate pairs that bound with the norm of a test. Its localized `planetary` statement additionally assumes `Healing`, `Cvol=1`, the parity and size conditions, and `Fence` on the test. Here $n=6N^4/h^4$ still appears in the exponent, and the fine-row bound retains the displayed $\lambda_h$ dependence. The physical critical-mass identification, physical-resolution source bound, and cancellation uniform in retained volume through the interacting induction remain open under C14 and C18. [Donor norm and localized estimate][norm] · [C14 and C18 criteria][criteria]

**Check.** An exact rational orthogonal change of basis on six retained generators gave squared exterior coefficients by degree $(1,38,361,900)$ for singular-value pairs $(2,3,5)$, $(1,13,36,0)$ for $(2,3,0)$, and $(1,0,0,0)$ for the zero matrix. The [replay](review_retained_coefficient_norm.py) checks every principal Pfaffian and the two rational inequalities in the mass-cap bound.

[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/intrinsic_covariance_20261125/local_mass_sources.md
[scalar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/october/connected_scalar_saturation.md
[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean
[criteria]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b1ad828db63243a62941cc7416fe970710ffc654/n1/milestones/catalog.md
