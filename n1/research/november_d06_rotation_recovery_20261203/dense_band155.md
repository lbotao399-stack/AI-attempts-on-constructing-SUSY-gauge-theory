# R155: the actual dense-mask spectral projector is now affordable in the first intermediate band

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626, native Dot analysis. Work base 9eea2dd04ee9411dae9de74dc4cf719681b45be2, frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Same actual R134 positive polynomial representative after the complete originally signed H3 pressure unfolding; homogeneous real strict subpole, even all-AP, β=4 log N. **Growing** physical torus \(P\asymp\sqrt N\asymp a^{-1}\). Inputs: clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4, angular_band153.md 34f10ebeb6d1f4913c6a9076b62a0f976b66a844, annular_pressure_band154.md 5fc5e014931017c6fd802df89044d55f3f7d747c, annular_band_cross154.md 65a0bf7f737193cb2a7dd1215ef0269cb4d3d717, mask_local_marginal154.md 7a005567625368f5a7d9cf36e131d5ed0df8971c, this round's independent diffuse-source/Bochner comparison. No Codex, no overlap donor assumption. No assertion of actual rotational cancellation in the surviving slow modes.

Let \(K_D\) be the actual symmetric translation/proper-cube average of the four dense-mask heatbaths, \(J\) the corresponding average of the exact dilute subcolor heatbaths. These are positive self-adjoint contractions on the **same** law \(\mu_c\). Write \(E^D_\delta=1_{[1-\delta,1]}(K_D)\) in the centered space. Put \(k_0=a^{1/5}\beta^{-1/30-\eta}\), choose any bounded radial shell multiplier \(b\) supported on \(|p|\le k_0\), and consider the physical scalar fourth harmonic contrast
$$
 T(C)=a^{-2}P^{-4}\sum_p b(p/k_0) H_4(p)\widehat C(p),
 \qquad H_4(p)=\sum_i p_i^4-\tfrac12|p|^4 .
$$
This is the R153 actual intermediate anisotropy after the paid stencil and higher angular Taylor terms, not a bare unmarked E14 identity. Set \(L=a^{-11/10}\). For each admitted mass let \(q_p=N^{-2}\sum_x e^{iapx}(q_x-E q_x)\) (norm-square \(\widehat C(p)\)). There is a common deterministic even integer \(t\asymp L^2/(R^2\beta^2)\) for all modes, where \(R=O(\beta^2\log\beta)\) dominates the complete finite read. **Result:** one may replace \(\widehat C(p)\) in \(T\) by
$$
 \|E^D_\delta J^{t/2}q_p\|_2^2
$$
at total error \(o(1)\), for \(\delta=a^{7/4}\) (or any fixed exponent \(0<\zeta<9/5\) in \(\delta=a^\zeta\)). The source is genuinely projected into the dense operator band, not merely reported to have small Dirichlet energy. The prefilter \(J^{t/2}\) must stay; **J and \(K_D\) need not commute with one another**. This does not prove the projected contrast vanishes. The physical transfer matrix spectrum is not \(K_D\).

## 1. True far diffusive filter, common, with preserved covariance cap

Split each dense mask into at most \(M=O((1+R)^4)\) deterministic dilute subcolors (pad to equal multiplicity with empty update identities if needed). For every subcolor the current conditioned editable coordinates have **exact product law**, since no actual log word can see two selected links. Both the complete local read and the new dependence produced by conditional averaging fit the stipulated finite influence radius R after enlarging its constant. If two readers have disjoint active supports on a subcolor, their conditional covariance is zero *exactly*, regardless of the retained law. Thus for \(\langle f,(I-J)g\rangle\) at separation sufficiently greater than these complete reads one obtains literal zero, not just factorization of independent sites in \(\mu_c\). Iterate this equality while \(g\)'s support grows at most R per step; \(\langle f,J^j g\rangle=\langle f,g\rangle\) for \(j\le cL/R\) whenever their anchor distance is at least a fixed multiple of L. Include compatible mass centerings throughout.

A constant-size refinement also suffices: group the editable variables of each dense color in boxes of side comparable to R, and use constant coloring of the expanded box-neighbor graph so components in one subcolor are beyond complete read range. Conditional independence is between boxes, not inside them. See separate diffusive review for the proof; the displayed polynomial budget does not require this improvement. Average each whole schedule over translations and proper cube rotations before defining J and \(K_D\); this preserves locality, stationarity, self-adjoint positivity and the termwise Bochner comparison with the same M and rare bound (no union over schedules). For \(0\le z\le1\), \(z^t=\mathbb E[T_{|S_t|}(2z-1)]\) where \(S_t\) is the sum of t independent steps taking 0 with probability 1/2 and ±1 with probability 1/4 (the trigonometric characteristic identity). Each \(T_j\) has bounded op norm and pairs exactly like the identity through degree \(cL/R\). Scalar tail with \(t\asymp L^2/(R^2\beta^2)\) makes the difference at larger degrees \(O(e^{-c\beta^2})=\mathrm{sp}\), times bounded reader norms. Therefore the covariance \(C_t(h)=\langle q_0-Eq_0,J^t(q_h-Eq_h)\rangle\) equals C up to sp on all \(d(0,h)\ge C L\) on the actual torus. It has Fourier multiplier \(\widehat C_t(p)=\|J^{t/2}q_p\|_2^2\), and \(0\le \widehat C_t(p)\le\widehat C(p)\le M_m\) by positivity, contraction and translation commutation. This is crucial for paying the near part even though no closeness of local covariance was shown. The per-mode \(M_m\) is the actual selected-mass covariance cap (or the separably averaged version already in R153/R154).

## 2. Exact compact residual and arbitrary radial shells

For the same \(t\) fix \(m=\lfloor cL/R\rfloor\) with c sufficiently small. Form the finite polynomial
$$
 Q_m(J)=\mathbb E\big[1_{|S_t|\le m} T_{|S_t|}(2J-I)\big]
             +\mathbb P(|S_t|>m)\, I .
$$
The discarded walk-tail weight has been placed on the identity, not dropped. Hence \(Q_m(1)=1\), \(\|Q_m(J)\|\le1\), and \(\|Q_m(J)-J^t\|\le 2\mathbb P(|S_t|>m)=\mathrm{sp}\). The covariance residual from identity to \(Q_m(J)\) has **exact** spatial range \(C L\), by the pairing identity in §1 while Chebyshev degree is ≤m. It is real/even/proper-cube invariant. Its multiplier is bounded by \(2 M_m\), since each mode is the quadratic form \(\langle q_p,(I-Q_m(J))q_p\rangle\); the \(Q_m\)-to-\(J^t\) error per mode is ≤sp \(M_m\), not multiplied by V.

Thus apply R154 annular_pressure_band154.md §2 and the independently checked arithmetic estimate of contrast_review154.md to this residual (the proof uses only range, multiplier cap and proper symmetry, not the origin of its compact support). In particular its trigonometric multiplier is \(s_0+s_2 a^2|p|^2+O(M_m(aL|p|)^4)\) with \(|s_2|\le C M_m L^2\) by oversampling Bernstein and cubic symmetry. The two radial terms would cancel identically in the continuum \(H_4\) integral. On the actual momentum lattice their total error for arbitrary bounded radial \(b\) is \(\le C a^{-2}M_m k_0^8/(P k_0)\) by the R154 Gauss–Poisson/Parseval shell estimate on the smooth zero-spherical-mean profile of those radial Taylor terms. The arbitrary, not necessarily smooth, coefficient \(b\) is only applied **after** grouping by integer squared radius. The pointwise fourth-order remainder costs \(C a^{-2}M_m k_0^8(aL k_0)^4=o(1)\) on the selected calendar (the \(a\)-powers cancel and \(M_m=O(\beta^{1/3})\), with the given logarithmic margin). The same holds for already-reassembled proper-averaged physical torque with its original derivative/stencil budget when its R154 smooth angular factor and radial coefficients are used as stated there. No angle-dependent cutoff is allowed. This proves \(T(C_t)-T(C)=o(1)\), in fact uniformly over unit bounded radial selectors; one may choose each sign after integrating that shell, so the sum of absolute radius-shell errors tends to zero. In the simple smooth-window case an equivalent proof uses the four vanishing inverse Fourier jets and the covariance cap separately on a near cutoff. No compact-support transfer of the actual physics action is being claimed.

## 3. Orthogonality buys a squared, not linear, spectral error

The true dilute/dense Dirichlet comparison, proved by the masked conditional Poisson/Bochner argument, reads
$$
 \langle h,(1-K_D)h\rangle
 \le C M\langle h,(1-J)h\rangle+C\epsilon_N\|h\|_\infty^2,
 \qquad \epsilon_N\le C N^{-547/32}+\mathrm{sp}.
$$
It applies also to real/imaginary parts of \(h=J^{t/2}q_p\), which stays bounded by \(CN^2\) because J is Markov and the actual rooted mark is O(1). Functional calculus gives \(\langle h,(1-J)h\rangle\le C t^{-1}\|q_p\|_2^2\). By orthogonality of the dense spectral projector (which also commutes with translations),
$$
 \left|\|h\|_2^2-\|E^D_\delta h\|_2^2\right|
 =\|(1-E^D_\delta)h\|_2^2
 \le C\delta^{-1}(M M_m/t+\epsilon_N N^4).
$$
There are \(O((Pk_0)^4)\) modes in the smooth band and \(H_4=O(k_0^4)\); the resulting physical error is ≤ \(C a^{-2}k_0^8\delta^{-1}(M M_m/t+\epsilon_N N^4)\). The first term is \(O(\mathrm{poly}(\beta) a^{9/5}/\delta)\), since \(L^{-2}=a^{11/5}\). The weak exterior term is also paid. This proves the claim including the scope of the exact prefactor. Equivalently the same source now lives in an **actual** narrow dense spectral window, not only a source family with controlled mean Dirichlet energy. As a relative norm statement on individual modes it is not a stationary spectral gap and gives no transfer of sharp high-frequency modes, retained-E14 terms, or signed/grading closure. To finish this band one still needs angular cancellation of the projected actual slow pressure.
