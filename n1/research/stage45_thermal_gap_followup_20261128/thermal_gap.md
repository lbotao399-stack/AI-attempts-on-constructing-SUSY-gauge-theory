# Uniform mass-interval sign control from the thermal kinetic gap

Wilson–Majorana C14, [Issue 14][issue] and [Stage 45][stage]. The input is the [thermal Schur packet at b745493][input] in PR 183. Use its real transverse Gaussian gauge field $A$, its midpoint periodic gauge Fourier convention, all spin and color coordinates, and the exact exponentiated adjoint Wilson links on the antiperiodic thermal $N^4$ lattice. Set $V=N^4$. Write $p$ for the original positive-mass-oriented Pfaffian and $M=\max_I 2^{-|I|}|p_I|$ for the full canonical radius-two envelope.

## Joint limits

Assume $g\sqrt{N\log N}\to0$ and fix $A_0<\infty$. In particular one may take $g=N^{-a}$ for any $a>1/2$. With probability tending to one under the unweighted transverse Gaussian reference, **simultaneously at every mass $m=-\alpha g^2$ with $|\alpha|\le A_0$**, the actual compact-link operator is invertible, $p>0$, and $M=p$.

This interval includes the formally tuned coefficient $\alpha_* = 2G_0+4I_W$ and every fixed neighborhood of it. The lower Schur block need not have positive Hermitian part. In fact, if also $Ng\to\infty$, at every fixed $\alpha>\alpha_*$ this block has a negative Hermitian direction with probability tending to one. The canonical source bound here uses the thermal kinetic gap and an absolute inverse on the low subspace. The interacting logarithmic coupling is outside this theorem.

## A simultaneous no-crossing estimate

Let $P$ be the real free thermal Fourier projection onto $|p|\le\rho=N^{-1/2}$, with all spin and color components, and put $Q=1-P$. Its dimension is at most $C(N\rho)^4=CN^2$. These projections commute with the spin operators and the charge pairing. They are fixed independently of $\alpha$ and of the field.

Use a parameter $s\in[0,1]$ and the original Wilson matrix
$$
 D_s=D_W(-\alpha s^2g^2;\exp(sg\,\operatorname{ad}A)),\qquad
 \Delta_s=D_s-D_0.
$$
Put $L=\max(1,\max_{x,\mu}|A_\mu(x)|)$, so $L=O_{\mathbb P}(\sqrt{\log N})$ by the marginal Gaussian variance bound and a union bound. Direct finite-range link differentiation gives
$$
 \sup_{s,|\alpha|\le A_0}\|\Delta_s\|\le CgL,\qquad
 \sup_{s,|\alpha|\le A_0}\|\Delta_s-sgD_1\|\le Cg^2L^2 .
$$
Here $D_1$ is the zero-field first derivative in the reference calculation. In the free high subspace, $G_0^Q=(QD_0Q)^{-1}$ has norm at most $C/\rho$, by the Wilson symbol. Put $J=|QD_0Q|$ and let $U_0$ be its free unitary polar factor. The free high matrix is normal and $U_0$ commutes with $J$. Since $gL/\rho=o_{\mathbb P}(1)$, the exact high inverse exists throughout the path and factors as
$$
 G_s=J^{-1/2}(U_0+J^{-1/2}Q\Delta_s QJ^{-1/2})^{-1}J^{-1/2},
$$
with the central inverse bounded by two.

We use three linear Gaussian matrices,
$$
 P D_1P,\qquad
 P D_1Q J^{-1/2},\qquad
 J^{-1/2} Q D_1P.
$$
Their individual Fourier coefficients follow from the [thermal vertex][coefficient], retaining the full spin and adjoint-color spaces. For each pair $q,-q$, split the whitened Fourier amplitudes into independent standard real Gaussians, with a bounded number of components per pair. Each resulting coefficient is a sum of at most two momentum shifts. Its unweighted norm is at most $C/(\sqrt V|\hat q|)$, by the unit norm of a single weighted shift and the bounded sine/cosine vertices. Self-conjugate modes have one real channel, with the same bound.

For the first Gaussian matrix, $q$ must have torus distance at most $2\rho$ from zero. Thus the sum of squared norms of the deterministic Gaussian coefficients is at most $C\rho^2$, by $\frac1V\sum_{0<|q|\le2\rho}\hat q^{-2}\le C\rho^2$. In either of the weighted matrices, at the high momentum $r$ the free factor $J(r)^{-1/2}$ has norm at most $C|r|^{-1/2}$. For all nonzero terms, $r$ is at torus distance at least $\rho$ and $r\pm q$ lies in $P$. If $|q|>2\rho$, the triangle inequality improves $|r|$ to at least $|q|/2$. Thus the bound on each squared coefficient gains at most the factor $C/(\rho+|q|)$, and the sum of squared norms is bounded by
$$
 \frac C V\sum_{q\ne0}\frac{1}{\hat q^2(\rho+|q|)}\le C .
$$
The last inequality follows by centered four-dimensional shell counting. The [rectangular Gaussian series bound][tropp] is applicable since the whitened coefficients are independent real Gaussians and all matrices are deterministic. Its variance parameter is bounded by the sum of squared coefficient norms. The dimension prefactor is at most $CV$, giving
$$
 \|PD_1P\|=O_{\mathbb P}(\rho\sqrt{\log N}),\qquad
 \|PD_1QJ^{-1/2}\|+\|J^{-1/2}QD_1P\|
     = O_{\mathbb P}(\sqrt{\log N}).
$$

Taylor's formula gives both weighted exact off-diagonal blocks of $\Delta_s$ the uniform bound $O_{\mathbb P}(g\sqrt{\log N}+g^2 L^2/\sqrt{\rho})=O_{\mathbb P}(g\sqrt{\log N})$. The exact high inverse factorization bounds the Schur product by $O_{\mathbb P}(g^2\log N)$, rather than paying a full $\rho^{-1}$ on the two first-order vertices. Therefore
$$
 \sup_{s,|\alpha|\le A_0}\|S_s-PD_0P\|
 \le O_{\mathbb P}(g\rho\sqrt{\log N}+g^2\log N)
 =o_{\mathbb P}(N^{-1}). \tag{1}
$$

The free thermal Wilson symbol obeys $D_0^\dagger D_0\succeq2W(0)$ in momentum space, and the thermal seam gives $W(0)\succeq(1-\cos(\pi/N))I$. Consequently $\sigma_{\min}(PD_0P)\ge c/N$. Equation (1) implies $\sigma_{\min}(S_s)\ge c/(2N)$ throughout the path on an event of probability tending to one. The high inverse exists throughout. No zero is crossed from the massless free antiperiodic operator, whose orientation is positive by continuation from positive mass. Since the original Majorana Pfaffian is real, it is positive along the whole path.

## All canonical Wick coefficients without low accretivity

The high Hermitian form is positive. For $v\in Q$, the free difference norm is bounded below by $c\rho\|v\|$, and replacing free shifts by the adjoint links perturbs that difference vector by at most $CgL\|v\|$. Subtracting the mass gives uniformly in the parameters
$$
 H_H=\operatorname{Re}(QD_sQ)\succeq
 (1-CgL/\rho)Q W(0)Q .
$$
The neglected mass relative to the high free Wilson form costs at most $C g^2/\rho^2$, which is absorbed in that error. For a unit original coordinate row $e$, the high Wick cost $e_QH_H^{-1}e_Q^\dagger$ is bounded by
$$
 (1+o_{\mathbb P}(1))V^{-1}\sum_{r\in Q}W(0,r)^{-1}
 \le 2G_0+o_{\mathbb P}(1).
$$
The free thermal sum converges by a four-dimensional shell bound near $r=0$. Also $\sup_e\|e_QG_0^Q\|\le C$, since the corresponding free squared inverse sum is bounded by the same sum up to an absolute factor. The right-factor resolvent formula $G_s=G_0^Q(I+Q\Delta_s QG_0^Q)^{-1}$ gives $\sup_e\|e_QG_s\|\le C$.

Use the determinant-one congruence of the [compact Schur proof][input] with $B_s=QD_sP$. It includes the Wilson off-diagonal terms. In the original Wick inverse the low rows are sheared into $e_P-e_QG_sB_s$. Instead of requiring the low real part positive, divide the skew low Wick inverse $S_s^{-1}C_P^{-1}$ by $CN$ to obtain a skew contraction, since (1) bounds $\|S_s^{-1}\|$ by $CN$. The resulting squared row cost from the low block is at most
$$
 CN\,\|e_P-e_QG_sB_s\|^2
 \le C N(\rho^2+gL)^2=o_{\mathbb P}(1)
$$
uniformly in the original row and the parameters. This uses the site-to-plane-wave overlap $\|e_P\|\le\sqrt{\dim P/V}=O(\rho^2)$ and $\|B_s\|\le CgL$. Use the accretive contraction for the high block and the scaled skew contraction for the low block in a direct sum. The exterior Gram argument bounds every canonical Wick Pfaffian with a maximum total squared row cost $2G_0+o_{\mathbb P}(1)<4$. The last inequality also follows from the exact rational Green bracket in [PR 183][input]. The oriented vacuum therefore attains the envelope simultaneously throughout the mass interval.

## Loss of the accretivity condition above the formal mass

Let $E\subset P$ be the two lowest, purely temporal thermal momenta with external momenta $p_4=\pm\pi/N$. Then $EW_1E=0$ exactly. Its diagonal entries use the omitted zero gauge momentum, and its two off-diagonal momentum channels have $q_4=\pm2\pi/N$ and zero spatial momentum. The transverse condition sets $A_4(q)=0$ there, while the spatial sine factors in the scalar Wilson vertex vanish.

A fixed-rank version of the Schur Taylor calculation suffices here. Set $X=ED_1Q$ and $Y=QD_1E$. The Fourier covariance gives
$$
 \|XG_0^Q\|+\|G_0^QY\|=O_{\mathbb P}(\sqrt{1+\log N}),
$$
by the Hilbert–Schmidt second moments on the fixed external rank. For example, each sum is bounded by a constant times $V^{-1}\sum_{q\ne0}(\hat q^2|p+q|^2)^{-1}$ with $p_4=\pm\pi/N$, $p+q\in Q$. The least nonzero gauge momentum is $2\pi/N$, so the torus triangle inequality gives $|p+q|\ge |q|/2$. Shell counting yields the logarithm. The inverse relation on the high block gives the same bound with $G_1$ on the exact links in place of $G_0^Q$.

For clarity, the subscript on $G_1$ here means $s=1$ in the coupling path. The change from $g^2 XG_0^QY$ to $g^2 XG_1Y$ costs $O_{\mathbb P}(g^3(1+\log N)^{3/2})$ by the two endpoint bounds and one high insertion $\Delta_1$. Replacing one outside block by its Taylor remainder costs at most the same amount, and replacing both costs $O_{\mathbb P}(g^4(1+\log N)^2/\rho)$. The direct low Taylor remainder is $O_{\mathbb P}(g^3(1+\log N)^{3/2})$. Both scale bounds are $o_{\mathbb P}(g^2)$ under $g\sqrt{N\log N}\to0$. Thus the exact Hermitian Schur polynomial on $E$ has the same second-order coefficient as in the reference calculation.

The free Wilson term divided by $g^2$ goes to zero if $Ng\to\infty$. For the fixed-rank compression $E K_N E$, the [Schur coefficient proof][coefficient] uses the same uniform vertex and Riemann-sum estimates at $\rho=N^{-1/2}$. Its individual-entry variance bound is $C(1+\log N)/N^4$. A union over the fixed number of entries suffices, hence $E K_N E=\alpha_*E+o_{\mathbb P}(1)$. Therefore the Hermitian part of the low Schur operator, compressed to $E$ at $s=1$ and divided by $g^2$, tends to $(\alpha_*-\alpha)E$. For $\alpha>\alpha_*$ this gives the advertised negative direction on the same backgrounds where the Pfaffian and all-degree envelope are controlled.

The proof uses the thermal boundary condition and includes all retained momenta. It does not control the same bad event under the canonical envelope weighting of the actual compact Wilson law. The scale separation and the $o(N^{-1})$ Schur perturbation in (1) do not hold by this argument at logarithmic coupling. The full physical response and the interacting critical mass remain open.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128
[coefficient]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/thermal_schur_mass.md

[tropp]: https://tropp.caltech.edu/papers/Tro11-User-Friendly-preprint.pdf

## Replay

Run OPENBLAS_NUM_THREADS=1 python3 -I -B verify_thermal_gap.py. It evaluates the dimensionless Fourier shell bounds on sides 12, 16, 24 and 32. A separate periodic-link, antiperiodic-fermion $6^4$ example uses a noncommuting period-two spatial background and exact two-momentum Wilson blocks. Its full low Schur Hermitian gap at the endpoint is approximately $-0.02574$, its low singular gap is $0.50074$, and the original coordinate source bound for both site parities is below $0.326$. This finite numerical check tests the source shear and the difference between an absolute inverse and an accretive estimate. The joint Gaussian limit follows from the analytic argument.
