# Odd native cutoff: a two-frequency Cartan profile resolves the orientation obstruction

This extends WARD_AP_ASYMPTOTIC_MODAL_SIGN.md on every sufficiently large \(N=3\bmod6\), with the same original heavy mass \(m=-1/2\), antiperiodic Wilson inverse, literal full E/B clovers of one Cartan bond, both spatial sums and all temporal origins averaged **before** forming determinants. Lags \(h=t-1,t,t+1\), \(t=N/3\), are unchanged. All formulas are before the common \(N^{-6}\) for the determinants.

For a cosine mode with angle \(\theta=2\pi j/N\), let \(c=\lim t\sin\theta\), \(C=\lim\cos(t\theta)\), \(S=\lim\sin(t\theta)\), and \(\alpha=1\) on the low branch \(\theta\to0\), \(-1\) on the edge branch \(\theta\to\pi\). Let \(K_N\) be the same exact AP spatial kernel in the parent and use its Laplace estimates; the kernel proof is independent of the parity of \(t\). For the centered derivative, the weighted cosine/sine limits are \(-3\alpha C/4\) and \(-3\alpha S/4\), respectively, since the two neighboring pole ratios are \(1/2\) and \(2\) and either neighbor's trigonometric leading term has factor \(\alpha\). The exact split-spin stencil then gives
\[
\begin{aligned}
 (t^2/K_N)T&\to (9\alpha c^2 C/8,\;9\alpha c^2 C/8-9\alpha c S/2),\\
 (t/K_N)B&\to (27\alpha C/8,\;-27\alpha C/8),\\
 (t/K_N)C_{\rm row}&\to (9C/2,\;-9C/2).
\end{aligned}
\]
Here \(B=s+T\) and \(C_{\rm row}\) denotes the native full center row, distinct from \(C\). In particular with \(L=(9/4)\alpha c(cC-2S)\), the limiting normalized coefficients \(t^3P/K_N^2\) and \(t^3\widehat\delta/K_N^2\) are \(-27\alpha CL/8\) and \(9CL/2\). These refer to the quartic angle coefficients, not the full determinants at arbitrary angle.

The pure mode \(j=1\) has \(\alpha=1,c=2\pi/3,C=-1/2,S=\sqrt3/2\), so \(CL>0\) and \(P<0,\widehat\delta>0\) eventually. For the opposite sign, set \(j_1=(N-1)/2\), \(j_3=(N-3)/2\) and use the single reflection-even profile
\[
 u_x=\cos(2\pi j_1x/N)+\sqrt{2/5}\,\cos(2\pi j_3 x/N).
\]
Orthogonality makes the leading temporal autocorrelation rows a sum with weights \(1,2/5\); this is not a sum of per-mode determinants. Both modes have \(\alpha=-1\). Since \(t\) is odd, the edge mode with \(\theta=\pi-l\pi/N\) has \(C=-\cos(l\pi/3)\), \(S=\sin(l\pi/3)\), \(c=l\pi/3\). For \(l=1,3\) the weighted averages that control the determinant are
\[
 C_{\rm combined}=-\tfrac12+\tfrac25=-\tfrac1{10},\qquad
 L_{\rm combined}=\tfrac94\left(\frac{\pi\sqrt3}{3}-\frac{31\pi^2}{90}\right)<0.
\]
Thus the combined edge profile has \(P>0,\widehat\delta>0\) eventually. All four limiting inequalities are strict. Both profiles are reflection invariant and arbitrarily small nonzero amplitudes inherit the leading signs and positive original sea orientation, as in the parent. The Wilson action for any such nonzero profile is a positive quadratic in the fundamental amplitude plus \(O(\epsilon^4)\), and strictly increases near zero. The two actions can therefore be matched exactly at all sufficiently small positive common action at each sufficiently large odd cutoff.

The adjacent outward AP pole verifier extends the exact cubature to odd spatial grid size (only the momentum zero node is unpaired). It checks the two-mode **row** combination with exact factor \(2/5\), not an approximate irrational amplitude. At \(N=99\) the edge quartic coefficients are \(P\simeq2.1242393804\,10^{-31}\), \(\widehat\delta\simeq4.8152840827\,10^{-32}\), while at \(N=123\) they are \(P\simeq1.1046022955\,10^{-36}\), \(\widehat\delta\simeq6.2306308876\,10^{-37}\). Small odd cutoffs need not have the same signs, and these checks do not supply an explicit all-large cutoff threshold. Taken with the even-cutoff result, the arbitrarily-small equal-action sign obstruction holds on **every sufficiently large admissible cutoff**, but only for fixed Cartan fields, not a signed ensemble average or an assessment change.
