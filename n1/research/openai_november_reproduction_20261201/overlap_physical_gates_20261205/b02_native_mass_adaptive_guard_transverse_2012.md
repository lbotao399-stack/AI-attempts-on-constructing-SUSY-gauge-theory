# B02 genuine mass-adaptive guard and transverse boundary exposure

Original adjoint overlap, \(\beta=4\log N\), literal AP with both cuts, physical \(D_m=m+(1-m)D_0\), full native Pf/Haar/Wilson/collar. Fixed reflected rectangle half fields, with the four actual **seam-integrated** rows at their actual mass m. This reduces the unresolved signed mass transport to a shrinking genuinely soft spectral band without changing any row law. It also identifies the exact transverse exposure rotation and covariance; no full low sign is proved.

## Surface error for matching the two host bulk derivatives

Put \(A=D_0^\dagger D_0\), \(A_m=m²+(1-m²)A\), \(b_m(x)=m²(1-x)/(m²+(1-m²)x)\), \(B_m=b_m(A)\) and let \(L(m)=1+\log(1/m)\) for small m. At each m take a true two-cut guard G(m) of rounded width \(J(m)=\lceil C L(m)\rceil\), deep host cores \(P^\circ,Q^\circ\). For m≥c/N and large N this guard fits. No differentiation of its changing dimension is needed: all derivative identities at a given m use that fixed decomposition and then integrate their actual pointwise estimates. The full derivative is exactly
\[
 \partial_{\log m}\log p_m(U)
 =\tfrac12\operatorname{Tr} b_m(A_{C}(U))
   +\tfrac12 X_G(U;m),\quad
 X_G=\operatorname{Tr}(\mathcal P_{G,m} B_m),\quad C=P^\circ+Q^\circ ,
\]
where the guard isometry projection is from the previous note (differentiate full determinant and its core Schur factor at this fixed split).

For each distinct fixed host half choose **one actual admissible completed configuration** with that same half, and reuse it whenever that host appears in any of the four entries. The host comparison uses no changing seam expectation; each reference diagonal core compression merely defines a constant. For two actual completions sharing that half, exact gapped Wilson sign-resolvent difference localizes \(\Delta A\) in two fixed-rate exponential time weights towards the complement (trace after compression to the interior core ≤\(C N^3 e^{-cJ}\)). Indeed \(\|P^\circ W_{\rm ext}\|_{\rm HS}^2\le C N^3 e^{-cJ}\) by summing nonconstant time depth through both cuts, while weighted K is uniformly bounded. For the true cross-core block, exponential time slice kernel norm and matrix slice dimension O(N³) similarly give Schatten trace \(C N^3 e^{-cJ}\), summing distances from both core boundaries, not full V volume. Thus \(A_C(U)\) differs in trace norm \(O(N^3 e^{-cJ})\) from the block diagonal pair of host reference core compressions. Both are positive contractions; \(b_m\) has Lipschitz ≤m^-2 on [0,1], so eigenvalue L1 majorization gives actual core trace error \(O(N^3 m^{-2}e^{-cJ})\). Taking C large pays \(O(N^3 m^a)\) for arbitrary prescribed a>0. These are **additive derivative** estimates. A surface-sized log density error \(O(N^3 m^a)\) would not justify replacing a physical seam law by a guard law; no such replacement is done.

Each host reference derivative appears once with plus and once with minus in the four genuine seam rows, so cancels exactly under their own expectations. Hence for the actual integrated contrast,
\[
 \partial_{\log m}\ell_\partial(m)
  =\tfrac12\sum_i \sigma_i E_{\rm actual\ seam,\ i,m}X_{G(m)}(U;m)
     +O(N^3 m^a).
\]
Integrated transport from comparison mass \(M\to0\) down to c/N costs boundary-reference error \(O(N^3 M^a)=o(N^3)\), uniformly. This avoids requiring guard width \(C\log N\) at all masses or any invisible matched seam law.

## High exposure is negligible; actual remaining band follows m

In a spectral basis of A, set \(s_j=\sqrt{a_j(A)}\) and \(\ell_j=\langle\phi_j,\mathcal P_{G,m}\phi_j\rangle\in[0,1]\), with \(\sum_j\ell_j=|G|=O(N^3 L(m))\). Then
\[
 X_G=\sum_j b_m(s_j^2)\ell_j,\qquad
 \sum_{s_j\ge\rho} b_m(s_j^2)\ell_j
 \le C\, |G|(m/\rho)^2.
\]
This bound is pointwise for the actual true guard and all seam configurations, not an ambient unweighted trace estimate. Choose \(\rho(m)=m L(m)^p,\ p>1\) (M small makes \(\rho\) below 1 throughout). Sum the actual four errors and integrate \(d\log m\) down to c/N. Total high-band absolute cost is at most
\[
 C N^3 L(M)^{\,2-2p}=o(N^3).
\]
Thus the remaining native sign criterion involves only \(s\le m [1+\log(1/m)]^p\) genuine boundary-exposed modes at each mass slice, with correctly variable transverse guard and exact actual conditional rows. At physical m=c/N this is the \(N^{-1}\operatorname{polylog}N\) soft band, not the min-gap×rank or the heavy-mass bulk count. No low-band sign/weighted occupation control is established. A sufficient transport is a one-sided lower bound on its **integrated signed** four-row mean with error \(o(N^3)\), since the already verified heavy comparison contrast is strictly negative and \(\ell(\mu)=\ell(M)-\int_\mu^M\partial_{\log m}\ell(m)\,d\log m\).

## Exact transverse rotations and true conditional response terms

Fix G while differentiating. Denote \(R=A_m^{-1}\), \(P=\mathcal P_{G,m}\), \(B=B_m\), \(X=\Tr(PB)\). Since \(P\) projects onto \(A_m^{-1/2}\operatorname{Ran}Q_G\), at fixed U its mass-direction derivative is
\[
 \partial_{\log m}P=-(I-P)BP-PB(I-P),\qquad
 \partial_{\log m}B=2B(1-B).
\]
This follows by differentiating the range generator \(F=A_m^{-1/2}Q_G\) with \(F'=-BF\). Thus exact history-wise
\[
 X'=2\Tr[P B(1-B)]-2\|(I-P) BP\|_{\rm HS}^2 .
\]
The first term is a nonnegative transition-band variance, suppressed for modes \(s\ll m\) or \(s\gg m\). The second is nonpositive **transverse guard leakage**, which can persist even if B is near a true low-mode projector. It does not have an assigned sign in the four-row difference. Under the actual m-dependent seam law, \(\partial_{\log m} E X=E X' +\tfrac12\operatorname{Cov}(X,\Tr B)\) exactly; the original gauge disorder/mass tilt term matters. Do not replace it by \(+\frac12\operatorname{Var}X\) when the host reference error is merely surface-sized.

At fixed mass vary a genuine localized gauge/pulse source \(\xi\), \(C_\xi=R^{1/2}(\partial_\xi A_m)R^{1/2}\), \(t_m=m²/(1-m²)\). Differentiation of the inverse compressed guard formula yields the exact local current variation
\[
 \partial_\xi X=-\Tr(PBP C_\xi)-2\Re\Tr[P B(I-P) C_\xi]-t_m\Tr(P C_\xi).
\]
One verification uses \(X=m²\Tr[S_G Q_G R(I-A)R Q_G]\): \(\dot R=-R\dot A_mR\), \(\dot S_G=S_GQ_G R\dot A_m RQ_G S_G\), and \(\partial_\xi(I-A)=-(1-m²)^{-1}\dot A_m\). The physical normalized source is
\[
 C_\xi=(1-m²)\big[(D_0 R^{1/2})^\dagger(\partial_\xi D_0 R^{1/2})+\mathrm{h.c.}\big].
\]
Thus there is one bounded leg \(D_0R^{1/2}\), with \(s/m\) gain in the extremely soft band (not in mixed hard/soft indices), and an actual **transverse** flux \(PB(I-P)\) rather than a commuting guard orientation. In the actual source-varying native conditional row also retain \(\operatorname{Cov}(X,\partial_\xi\log \rho_{\rm row}^{\rm unnorm})\), with true gauge/seam changes if any; for deep pulse changes across fixed matching boundaries this derivative is the true Pf source alone. These identities preserve all physical signs but do not supply a definite mixed source sign, a lower comparison of actual seam laws, or continuum RP restoration.
