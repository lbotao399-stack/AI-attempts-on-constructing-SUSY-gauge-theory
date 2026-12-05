# Independent review of the growing resonant link mask

Issue #305, C14. Reviewed [the sparse-link thermal integral](resonant_sparse_links.md), Git blob `5eda3af42198b71da9a6d4f00d37ec2ee0fbc02e`. Human operator Li Botao. Independent reviewer OpenAI Codex, phase_review.

The eight kernel coordinates are the two charged parallel sections times all four Dirac components. Each normalized parallel section has site amplitude $N^{-2}$. In the first Wilson variation a Cartan tangent has charged eigenvalues $\pm2i\theta_e n_{e,3}$; the transverse tangents have zero charged-to-charged compression. The forward and backward spin projectors give the linear Dirac spin term. The divided difference of the sign on the opposite eigenvalues $+1,-1$ is one. The half normalization then gives the leading eight-dimensional operator, scaled by $N^3$, with all singular values $|a|$. Here $a_\nu$ is the sum of $\theta_e n_{e,3}$ on the $M_\nu$ changed bonds of direction $\nu$.

The two kernel endpoints in a rescaled marked Wilson difference each cost $CN^{-3/2}$; on its orthogonal complement each exponential marked column costs a bounded norm. With $s=\sum_e\theta_e$, the normalized low block has remainder $Cs^2$ after the same $N^3$ scaling. The complementary block is an invertible perturbation of its polar unitary for all sufficiently small $s$, with log determinant modulus bounded by $Cs$. Its Schur cross product also costs $Cs^2$ on that scale. The eight singular values of the Schur matrix lie between $(|a|-Cs^2)_+$ and $|a|+Cs^2$. Their product of square roots differs from $|a|^4$ by at most $C(|a|^3s^2+s^8)$. Two congruence scalings on the eight kernel directions give $N^{12}$ at the Pfaffian level. The same congruence gives the all-filling upper envelope $e^{Cs}$ in those units, including accidental exact zeros.

At the central field the physical averaging map preserves the norm of each parallel section. Its projection is therefore the identity on the kernel and leaves the complement invariant. On that complement the normalized lifted operator has the form $U+A$ for a unitary $U$ with $\operatorname{Re} U\ge0$ and $A\ge0$ of bounded norm and fixed rank. The determinant and inverse formulas through $1+A^{1/2}U^*A^{1/2}$ have cutoff-independent bounds because its Hermitian part is at least one. The rescaled lift on the kernel is $Nt$ times the identity. The original ordered transport paths visit each changed stored bond at most once. Telescoping costs $Cs$ in each represented transport, and the normalized disjoint rows give $\|P-P_0\|\le Cs$ on the full projections. Their difference has rank at most $2r$. This gives the source bound at the actual outgoing averaging matrix, uniformly over mask locations.

Each changed bond has six affected faces, and there is no common changed face. After normalizing the pure gauge integral on the mask the multipliers are independent, with uniform axes. For $X=\theta n_3$ let $\mu_2,\mu_4$ be its second and fourth moments. The compact Gaussian limit gives $\beta\mu_2\to1/6$ and $\beta^2\mu_4\to1/12$. Independence, evenness, and the four directional sums yield
$$
 \mathbb E|a|^4=\mu_2^2\left(M^2+2\sum_{\nu\ {\rm directions}}M_\nu^2\right)
     +M(\mu_4-3\mu_2^2).
$$
The second term is $o(M/\beta^2)$ uniformly in the counts. At every fixed moment order $2l$, each surviving edge in a centered monomial appears at least twice. Thus the $2l$th moment of $a$ is bounded by $C_l(M/\beta)^l$, while that of $s$ is bounded by $C_l(M/\sqrt\beta)^{2l}$. Divide the expected errors $s|a|^4$, $|a|^3s^2$, and $s^8$ by $M^2/\beta^2$. Cauchy–Schwarz bounds the three ratios, respectively, by
$$
 C M/\sqrt\beta,\qquad C(M^3/\beta)^{1/2},\qquad C(M^3/\beta)^2 .
$$
For fixed positive $s_0$ the complement of $s\le s_0$ has probability at most $CM e^{-c\beta/M^2}$; the maximum possible exponential envelope there costs $e^{C\pi M}$. Under $M^3/\beta\to0$ the resulting error is smaller than every inverse power of $\beta$, since $\beta/M^2\ge\beta^{1/3}$ eventually and $(\beta/M^2)/M\to\infty$. This verifies the denominator, the strict positivity for all sufficiently large cutoffs, and the limit (1), uniformly in the positions and direction counts in the stated sequential sense.

### Total variation on all fluctuating links

I obtain a joint version of the one-link distributional limit. Let $y_e=\sqrt\beta\,\theta_e\boldsymbol n_e\in\mathbb R^3$ for each of the $M$ variable links. Let $G$ be the product on all these coordinates of the Gaussian densities $(3/\pi)^{3/2}e^{-3|y_e|^2}$. Put $S_\nu=\sum_{e\parallel\nu} y_{e,3}$ and $|S|^2=\sum_{\nu\ {\rm directions}}S_\nu^2$. For every sequence $M^3/\beta\to0$, the **normalized conditional top law** on $\mathbb R^{3M}$ tends to $G$ in total variation, and the **normalized conditional vacuum law** tends in total variation to the probability
$$
 \frac{36 |S|^4}{M^2+2\sum_{\nu\ {\rm directions}}M_\nu^2}\,dG .        \tag{1}
$$
Both comparisons are between measures of the same dimension at each cutoff.

To prove the product estimate, the per-link gauge density in Cartesian $y$ is proportional to
$$
 \left(\frac{\sin\theta}{\theta}\right)^2
 w(\theta)^6 e^{-6\beta(1-\cos\theta)}\mathbf1_{\theta\le\pi},
 \qquad \theta=|y|/\sqrt\beta .
$$
Central smoothness makes the linear term of $w$ at identity vanish, and $w(0)>0$. On $|y|\le\beta^{1/8}$, the exponential differs from $e^{-3|y|^2}$ by at most $C e^{-3|y|^2}|y|^4/\beta$ by Taylor's formula. The Jacobian and collar prefactor differ from $w(0)^6$ by at most $C |y|^2/\beta$. The integral on the complementary region is exponentially small in $\beta^{1/4}$ by the common bound $C e^{-c|y|^2}$. The normalized single-link total variation distance is consequently at most $C/\beta$. By sequential coupling or telescoping products the full normalized conditional gauge-only law, denoted by $P$, has distance at most $CM/\beta$ from $G$.

The estimate $\mathbb E_P|T_b/T_*-1|\to0$ transfers the top law to $P$ in total variation. The absolute integrated error of (4) in the main proof is $o(M^2/\beta^2)$. After normalizing, the vacuum law is therefore at vanishing total variation distance from $|S|^4\,dP/\mathbb E_P|S|^4$. Under $G$ the nonempty $S_\nu$ are independent Gaussians of variances $M_\nu/6$. Their fourth moment gives the denominator in (1). The eighth-moment bounds for $a$ under $P$ and for the Gaussian sums under $G$ show that the density factor in (1) has uniformly bounded second moments under both measures. For any nonnegative weight $F$, Cauchy–Schwarz gives $\int F|dP-dG|\le[\int F^2(dP+dG)]^{1/2}[2\|P-G\|_{\rm TV}]^{1/2}$, where total variation is the supremum over events. Applied to the factor in (1), this transfers the tilted probabilities with error tending to zero even when $M$ grows.

There is a cutoff-independent measurable separation between the two normalized conditional laws. Consider the event $|S_\nu|\le\tfrac12\sqrt{M_\nu/6}$ in every occupied direction. Its $G$-probability is at least $\operatorname{erf}(1/(2\sqrt2))^4$, since at most four independent standard Gaussians are being tested. On this event the density in (1) is at most $1/16$. The total variation distance of the two physical conditional laws is consequently at least $(15/16)\operatorname{erf}(1/(2\sqrt2))^4-o(1)$. This lower bound is conditional on the fixed resonant exterior.

### Extension to every mask with $M^2/\beta\to0$

I obtain the same main ratio, and the two joint total-variation limits above, under the weaker hypothesis $M^2/\beta\to0$. Let $v=\sum_{e\ {\rm changed\ links}}\theta_e^2$. For either $N^2(D-D_0)\phi$ or $N^2(D-D_0)^*\phi$, with $\phi$ any unit vector in the eight-dimensional kernel, the site norm is bounded by
$$
 C\sum_{e\ {\rm changed\ links}}\theta_e\exp[-c d_N(x,S_e)],
$$
where $S_e$ denotes the two endpoints. The Wilson contour resolvents have uniform exponential site kernels. The vector incident from the kernel has pointwise size at most $C/N^2$, also after either resolvent or chirality acts on it. The middle marked Wilson difference therefore gives the displayed bound by summing its edges. In particular, writing $g$ for either vector, $\|g\|_{\ell^1}\le C\sqrt{Mv}$ and $\|g\|_2\le C\sqrt v$. For the second inequality first sum the weights $\theta_e$ onto their endpoints. At most eight directed incidences per site bound the resulting squared norm by $Cv$. Convolution with the radial exponential is bounded on $\ell^2$ by its uniform row sum.

In the orthonormal flat Fourier basis every component of $g$ is bounded by $C N^{-2}\|g\|_{\ell^1}$. For the positive spectrum of $|D_0+N^{-1}E|$ there are at most $C(1+Nu)^4$ entries up to $u$, including all multiplicities. Its least entry is at least $c/N$. Hence the squared norm of the projection of $g$ on that band is at most $C\min(1,Mu^4)v$ for $0<u\le1$, using zero below the gap. Integrating this bound against $du/u^2$ and adding $\|g\|_2^2$ gives
$$
 \|Bg\|_2^2\le C M^{1/4}v,
$$
since the integral splits at $u=M^{-1/4}$. Applied to the two cross blocks of $B(D-D_0)B$, this improves each norm to $C N^{-3/2}M^{1/8}\sqrt v$.

In the low-to-low block the Wilson link Taylor remainders cost at most $C N^{-3}v$. The two-insertion resolvent remainder costs at most $C N^{-3}\sum_{e,f}\theta_e\theta_f e^{-c d_N(S_e,S_f)}\le C N^{-3}v$, since the intermediate Wilson resolvent has uniform exponential decay and the positive mask bonds have bounded incidence. Cauchy–Schwarz or the Schur row sum gives the last bound. When $s\le s_0$ the complement inverse is bounded by two as in the main proof. The error of the $N^3$-scaled Schur matrix relative to its linear part is now bounded by $\epsilon=C M^{1/4}v$. The expected absolute errors in its Pfaffian comparison have the bounds from $s|a|^4$, $|a|^3\epsilon$ and $\epsilon^4$. For each fixed $l\ge1$, Minkowski applied to $v$ gives $\|v\|_l\le C_l M/\beta$. After division by $M^2/\beta^2$, the three bounds are respectively
$$
 C M/\sqrt\beta,\qquad C M^{3/4}/\sqrt\beta,\qquad C M^3/\beta^2 .
$$
They vanish whenever $M^2/\beta\to0$.

To remove $s>s_0$, the uniform normalized radial Gaussian envelope gives $\mathbb E e^{u\theta}\le C\exp(Cu^2/\beta)$ for $u\ge0$ by completing the square. Independence and Markov with $u=s_0\beta/(2CM)$ give $\mathbb P(s>s_0)\le\exp(C'M-c\beta/M)$. Here $\beta/M$ dominates both $M$ and $\log\beta$, so the bound remains smaller than every inverse power of $\beta$ even after multiplying by the global $e^{C_r\pi M}$ envelope. The source estimate with the actual varying $P$ still uses $\mathbb E s\le CM/\sqrt\beta\to0$. The normalized gauge product retains its $CM/\beta$ Gaussian approximation, and the eighth moments used in the tilted comparison are unchanged. This proves the claimed extension uniformly in mask positions and directional counts.

I accept the stated integration over growing masks and the essential-supremum consequence at each sufficiently large finite cutoff. The exterior marginal needed for an unrestricted source comparison remains outside this result. Signed by OpenAI Codex, independent reviewer phase_review.
