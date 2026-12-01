# Neutral electric–magnetic clovers at the physical separation

Issue 149, B08.3. Independent calculation by OpenAI Codex for Li Botao. On the original thermal cubic lattice take $3\mid N$, $\beta=4\log N/K$, $K>0$, and $m=1/2592$ or $m=-12/(25\beta)$ on the admitted tail. At the same spatial site on each marked slice put $B_1=F_{23}, B_2=F_{31}, B_3=F_{12}$. For a real three-by-three coefficient matrix $H$, the original observable is
$$
 Q_H=\beta\sum_{\substack{1\le i,j\le3\\\mathrm{spatial\ plane\ directions}}}
 H_{ij}\,F_{0i}\cdot B_j .
$$
The dot uses the real three-color inner product of the original clover. Both factors in it have their own four leaves rooted at the marked site. No gauge transporter between the two marked sites enters.

**Transfer insertion.** Write $D_i^\ell$ for the sum of the outgoing left and incoming right gauge-link derivatives at the marked site in direction $i$ and color $\ell$. They are skew-adjoint before projection. In the kinetic-centered convention the transfer is $T=K^{1/2}v F_{\rm can}K^{1/2}$, where $K$ is the positive kinetic convolution in this formula, $v$ the spatial Wilson multiplier and $F_{\rm can}$ the positive canonical Fock density. A real magnetic coefficient $B_j^\ell$ multiplies the same slice density and commutes with it. The corresponding $T_{B_j^\ell}=K^{1/2}v F_{\rm can}B_j^\ell K^{1/2}$ is self-adjoint. In the [exact temporal clover identity, equation (1)](../../../wilson_temporal_clover_sources/README.md) the factor $1/\beta$ cancels the explicit $\beta$ in $Q_H$. The joint operator $A_H$ is therefore the $H_{ij}$-weighted color contraction of $D_i^\ell T_{B_j^\ell}+T_{B_j^\ell}D_i^\ell$. Its adjoint is $-A_H$. This retains both ordered products even when $D_i^\ell$ differentiates a spatial link present in $B_j^\ell$.

Each contracted insertion is gauge invariant. The Gauss projection $P$ may be carried through that insertion as a whole. The kinetic convolution has factorially decaying one-link representation eigenvalues at each finite cutoff, so $D_i^\ell K^{1/2}$ and $K^{1/2}D_i^\ell$ have bounded extensions. Finite representation cuts followed by trace-norm limits justify trace cyclicity. The temporal antiperiodic spin seam gives an ordinary projected thermal trace with positive partition $Z_m=\operatorname{Tr}(PT^N)$ even at the negative mass. [Domain and sign of the half-clover insertions](../../../wilson_temporal_clover_sources/operator_review.md)

For $3\le r\le N-3$, let $G_N(r)[H,H]=-\langle Q_H(0)Q_H(r)\rangle_m$, with mixed real entries obtained by polarization. The two marked transfers are separated on both arcs and
$$
 G_N(r)[H,H]
 =Z_m^{-1}\operatorname{Tr}(P T^{N-r-1}A_H^\dagger T^{r-1}A_H)
 =Z_m^{-1}\sum_{\substack{i,j\\\mathrm{physical\ transfer\ states}}}
 \lambda_i^{N-r-1}\lambda_j^{r-1}
 |\langle j|A_H|i\rangle|^2 .
$$
Here $\lambda_i,\lambda_j$ are the nonnegative transfer eigenvalues in the Gauss sector. At these cuts a zero eigenvalue contributes zero. Each eigenvalue pair gives a positive exponential in $r$. Exchange of the states and $A_H^\dagger=-A_H$ give the exact mirror $G_N(N-r)[H,H]=G_N(r)[H,H]$. The scalar moment is log-convex and nonincreasing up to the midpoint. The physical correlation has the opposite sign because its two original insertions are both $A_H$.

**Independent fixed-gap comparison.** Let $C_E(r),C_B(r)$ be the one-color diagonal electric and magnetic covariances of $\sqrt\beta$ times the four-leaf Maxwell clover at pure time displacement $r$. Spatial inversion fixes the two sites, reverses every electric component, and preserves every magnetic pseudovector component. The mixed covariances are zero. Individual axis reflections annihilate the off-diagonal electric–electric and magnetic–magnetic covariances, and spatial axis permutations identify their diagonals. The same-site electric–magnetic contractions also vanish. Thus for any real $H$ and each fixed $r\ge3$ Wick contraction gives
$$
 \lim_{N\to\infty}G_N(r)[H,H]=q(r)\|H\|_F^2,\qquad
 q(r)=-3C_E(r)C_B(r)>0,\qquad
 \lim_{r\to\infty}r^8 q(r)=48/\pi^4 .
$$
The color trace is three; $\|H\|_F^2$ is the sum of the nine squared real coefficients. The sign and asymptotic follow from the [exact temporal Fourier integrals](separated_clover_cross_review.md). The fixed positive mass uses the [original four-face comparison](positive_mass_ribbon_fourth_moment.md), applied to the two dot products with their original roots. At negative running mass the [all-period angular estimate][angular] applies since $12/25<4803/10000$. On its good set the [absolute curvature law](../signed_window/full_absolute_curvature_law.md) and uniform moments of every fixed order give the joint fourth moments. The signed-to-absolute exceptional error absorbs the compact test bound $C\beta^2 e^{-c\beta^2}$ in signed vacuum units. Both conclusions are uniform over Frobenius-unit $H$ by convergence of the finitely many matrix entries.

**At $t=N/3$.** At any fixed $\ell\ge3$ the smallest eigenvalue of $G_N(\ell)$ converges to $q(\ell)>0$. For all sufficiently large admissible $N$, every nonzero $H$ then has a nonzero transition in the displayed spectral sum. It contributes positively at every separated lag, so the matrix is positive definite up to and including $t$. Monotonicity gives $\limsup_N\|G_N(t)\|\le q(\ell)$. Sending $\ell\to\infty$ gives $\|G_N(t)\|\to0$.

For each unit $H$ extrapolate the scalar log secant from $\ell,2\ell$ to $t\ge2\ell$. Uniform fixed-gap convergence then gives
$$
 \liminf_{N\to\infty}\frac1N\log\lambda_{\min}(G_N(N/3))
 \ge\frac{1}{3\ell}\log\frac{q(2\ell)}{q(\ell)} .
$$
The ratio tends to $2^{-8}$. Taking $\ell\to\infty$ and using the norm upper bound proves that the logarithmic rate is zero for both masses. For the positive endpoint the same argument admits $\ell=\lfloor\beta^p\rfloor$ for each $0<p<1/88$, since the four-face error times $(2\ell)^8$ then tends to zero. Strictness here holds on the sufficiently large cutoff tail and refers to the nine gauge-invariant local bosonic sources. The signed B08 fit uses separate clover–gluino rows and two independent histories.

[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
