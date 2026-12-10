# B08.5: the leading temporal-sideband sign does not require one harmonic parity

Use the actual static admitted checkerboard at the fixed spatial Bloch sector of the two retained AP frequencies \(\pm a\), \(a=\pi/N\). This argument uses the two physical low color blocks and normalizations of the time-dependent checkerboard reduction: \(h_i>0\), \(A_{i,\omega}=\omega C_4/(2h_i)+O(a^2)\) for \(\omega=O(a)\), \(C_4^2=I\), and an \(e_3\) temporal angular derivative between colors 1 and 2 equal to \(C_4(iX_3)_{ij}\widehat f_n/(h_i+h_j)+O(a|\widehat f_n|)\) for frequency difference \(2na\). These expansions follow on the constant spatial-color block by differentiating the gapped Wilson sign; the zeroth-order temporal link Wilson derivative is spin \(C_4 iX_3\), the temporal Wilson scalar vertex contributes \(O(a)\), and the sign divided difference on opposite chirality has denominator \(h_i+h_j\). Common midpoint phases can be absorbed by using the same Fourier convention at both legs. Use real \(f\) of fixed harmonic support, so \(\widehat f_{-n}=\overline{\widehat f_n}\) and no modular alias occurs at large \(N\). The exact direct second variation of the sign contributes \(O(1)\), not \(O(a^{-1})\).

For the leading quadratic hard return between retained frequencies \(+a\) and \(-a\), the intermediate color-2 frequency is \(a(2n+1)\). The two vertices contribute \(\widehat f_n\widehat f_{-1-n}\). The leading sum is zero:
\[
 \sum_{n\in\mathbf Z}\frac{\widehat f_n\widehat f_{-1-n}}{2n+1}=0 .
\]
Pair \(n\) with \(-1-n\); the numerator is unchanged and the denominator changes sign, with no fixed integer point. This establishes leading cancellation even if the pulse mixes odd and even harmonics. Exact off-diagonal vanishing for a same-parity pulse is stronger: a mixed-parity pulse can retain an \(O(1)\) off-diagonal second term, negligible compared with the leading \(a^{-1}\) sign margin.

The diagonal signed sum at \(+a\) is
\[
 \sum_{n\in\mathbf Z}\frac{|\widehat f_n|^2}{2n+1}
 =|\widehat f_0|^2-2\sum_{n\ge1}\frac{|\widehat f_n|^2}{4n^2-1}.
\]
At \(-a\) it has the opposite sign, and the unperturbed signed block also reverses. With \(\kappa=4h_1h_2/(h_1+h_2)^2\), the leading fractional quadratic shift is consequently \(\kappa(s/a)^2\,\mu(f)\), where
\[
 \mu(f)=2\sum_{n\ge1}\frac{|\widehat f_n|^2}{4n^2-1}-|\widehat f_0|^2 .
\]
A fixed strictly positive \(\mu\) gives the positive radial phase on both retained blocks, stable against the bounded per-profile coefficient error as \(a\to0\). It also tolerates a static bias only when the displayed strict weighted inequality holds; high harmonics buy less margin. For zero-mean \(f\) at fixed time-averaged square \(P=\sum_n|\widehat f_n|^2\), the optimal leading margin is \(P/3\), attained by any pure first harmonic. At fixed peak rather than RMS, a unit half-cycle square pulse has \(\mu=4/\pi-1\) in the continuum Fourier limit, larger than the unit cosine's \(1/6\). Indeed its odd coefficients have magnitude \(2/(\pi n)\) and \(1/[n^2(4n^2-1)]=4/(4n^2-1)-1/n^2\); the two odd sums are respectively \(\pi/8\) and \(\pi^2/8\). The discrete actual pulse limit uses its summable Fourier-power tail and the actual charged AP inverse bound \(C/a\), as in the checkerboard reduction. This does not claim global peak-constrained optimality.

All of this is a restricted same-history physical phase test. It does not bound the hard Green function or covariance on ambient nonstatic exteriors and does not prove a native pressure lower bound. No assessment change.
