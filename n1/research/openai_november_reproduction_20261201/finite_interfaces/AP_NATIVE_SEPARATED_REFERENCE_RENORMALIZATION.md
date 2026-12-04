# Native separated-reference renormalization for a local odd source

Keep the same original odd Hermitian balanced source A, gauge-covariant boundary factors, AP/ordinary thermal vacuum, and complete cofactor reading of AP_NATIVE_A_ONLY_CENTERED_ODD_BAND. Let physical spacing be a and T=Na. The statements below require the actual positive native transfer and its common oriented vacuum; an arbitrary fixed field or archived estimator without this positivity cannot be substituted. The fixed-flat positive free transfer is used only for calibration. For a finite collection of real Hermitian sources compatible with real polarization, use its positive matrix measure; every statement also applies to a single source without the family hypothesis.

## A native renormalization condition and exactly which normalization it gives

Write the native normalized separated Gram as G_a(t)=∫K_T(t,ω)dM_a(ω), where
\[
 K_T(t,\omega)=\frac{e^{-t\omega}+e^{-(T-t)\omega}}{1+e^{-T\omega}},
 \qquad t=ja,\quad \omega\ge0.
\]
Use an integer reference clock \(r_a\) with \(t_{0,a}=ar_a\to t_0\in(0,T_*/2)\), such that every source pair is disjoint there and at later pre-midpoint clocks. Require the original reference Gram \(G_{0,a}=G_a(t_{0,a})\) be strictly positive on the selected fixed finite-dimensional source basis. Choose \(Z_a=G_{0,a}^{-1/2}\) and \(H_a(t)=Z_a G_a(t)Z_a\). This is a gauge-native finite-volume normalization by the original separated read, not a statement that the unscaled local source has a nonzero continuum signal. Real linear combinations preserve the native gauge invariance and odd grading. The positive reference measure is
\[
 d\lambda_a(\omega)=K_T(t_{0,a},\omega)\,Z_a\,dM_a(\omega)\,Z_a,\quad
 \lambda_a([0,\infty))=I,\quad
 H_a(t)=\int R_a(t,\omega)\,d\lambda_a,\quad
 R_a=\frac{K_T(t,\omega)}{K_T(t_{0,a},\omega)}.
\]
At \(\omega=\infty\), use a bookkeeping atom only for *weak limits* of normalized finite-gap measures; disjoint later clocks do not see it. For \(t_{0,a}\le t\le T/2\),
\[
 0\le R_a\le1,\qquad
 e^{-(t-t_{0,a})\omega}\le R_a\le2e^{-(t-t_{0,a})\omega},
 \qquad
 1-R_a\le (t-t_{0,a})\omega .
\]
The upper bound uses the two direct/thermal-arc ratios with \(t\le T/2\); the ratio itself is a positive weighted average of \(e^{-(t-t_{0,a})\omega}\) and \(e^{+(t-t_{0,a})\omega}\), giving the sharper lower bound. The last bound follows by integrating \(-\partial_t\log K_T=\omega\tanh[(T/2-t)\omega]\in[0,\omega]\). Thus for \(t\ge t_{0,a}+\delta\) the high-energy contribution above \(\Omega\) has operator norm \(\le2e^{-\delta\Omega}\), with no uniform bound on the lattice operator norm of \(Z_a A\) required. The normalized later reads along any common weak compactification subsequence give well-defined Laplace-type kernels (including the thermal wrap); they lose any atom at infinity. Roots of the reference Gram and pseudospectral extrapolation cannot prove uniqueness of this subsequence or justify another normalization convention.

Reference tightness itself is exactly the absence of jump at \(t_0\), in the ordered sense
\[
 \lim_{\delta\downarrow0}\limsup_{a\downarrow0}
     \|I-H_a(t_{0,a}+\delta_a)\|=0,\qquad
 \delta_a=a\lfloor\delta/a\rfloor .
\]
Indeed, splitting at \(\Omega\) bounds this norm by \(\delta_a\Omega+\|\lambda_a((\Omega,\infty))\|\). Conversely,
\[
 (1-2e^{-\delta_a\Omega})\lambda_a((\Omega,\infty))
      \preceq I-H_a(t_{0,a}+\delta_a)
\]
whenever the left prefactor is positive. Fix \(\delta>0\), then \(\Omega\to\infty\), then \(\delta\downarrow0\). These checks can be done with genuinely measured pairs at matched mass and physical times. They do not assume lattice operator bounds after normalization, and constrain only this later-clock sector, not earlier source contact or two-boundary sewing.

## How to demand genuine band weight separately

Use the three-offset contrast \(Q\) of AP_NATIVE_A_ONLY_CENTERED_ODD_BAND (fixed \(1<q_L<q_U\), \(d/N\) tending to a positive constant) with all clocks at or after the reference clock. It obeys an inequality for the midpoint-weighted band measure; the midpoint factor is no larger than \(K_T(t_{0,a},\omega)\) if even N. For odd N its nearest-midpoint average has the same property when the reference is no later than the earliest used clock: the factor is \(K_T(a\lfloor N/2\rfloor,\omega)\) by symmetry. Therefore the exact relative witness is
\[
 Q_a\succeq \eta\,G_{0,a} \quad\Longrightarrow\quad
 \lambda_a(\omega_L<\omega<\omega_U)
       \succeq \frac{4\eta}{(q_U-q_L)^2} I .
\]
A one-vector inequality gives the corresponding scalar direction. Here the band endpoints are the actual lattice-to-physical endpoints of cosh(\(da\omega\)); to pass to a weak subsequence one may enlarge the limiting positive interval by fixed slack and use its closed interval so that the lower limit survives. Positive relative band mass is not tautologically supplied by the reference condition: all reference mass may escape or stay at zero. Conversely, neither a positive band nor mere normalization proves full reference tightness. A reference dominated by static background may fail the test despite nonzero dynamic mass.

Direct acceptance need not divide noisy readouts: certify the positive reference Gram and the common-sign oriented raw contrast \(Q_{\mathrm{raw}}-\eta G_{0,\mathrm{raw}}\) simultaneously, with separately certified positive native vacuum. Use coupled same-field read variance; the two signs use the original geometry and physical time. The source normalization power can be tracked using raw positive-vacuum step ratios \(G_{0,a}/G_{0,a'}\) with identical physical definitions, or generalized eigenvalues in a consistently labeled finite basis. Those ratios are measurements, not predictions from this definition. This prevents confusing a renormalized observable with proof of the free \(N^{-9}\) unscaled law in the interacting theory.

## Explicit free calibration and scope

For the already-directed fixed-flat \(N=36\) at \(m=0,\pm1/2592\), take \(t_{0,a}=12a\) and clocks 12,15,18. Its reported enclosure implies \(Q>3.65\,10^{-14}\), \(G_0<6.001\,10^{-13}\) on all three branches separately; thus \(Q>0.0608G_0\). With \(q_L=21/20,q_U=5\) the normalized reference band has mass \(>0.0155\). This compares two certified *actual fixed-flat* original observables, not a numerical interacting ensemble result. For the fixed-flat massless free sequence with \(N\) divisible by 12, \(N^9 G_0\to g_*>0\), so \(Z_N/N^{9/2}\to g_*^{-1/2}\). The previously directed \(N^9Q>5.42\) in the limit and \(g_*<39\) give normalized band liminf \(>0.0356\), directly without importing a wavefunction factor. On the genuine interacting path there are not yet certified \(G_0\), band contrast, cutoff progression, or relative scaling across masses. No change to X3, X4, or score is justified. This is a reproducible renormalization prescription and distinct sufficient check, not an RG computation predicting the interacting anomalous exponent.

The companion rational replay tests the AP ratio envelopes on integer clocks, reference-band transfer with both arcs, ordered-tail inequality at finite cutoff, and the fixed-flat calibration thresholds.
