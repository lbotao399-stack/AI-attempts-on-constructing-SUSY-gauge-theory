# Relative AP clock curvature from one positive marked read

For \(A_r=B^{(N-r)/2}OB^{r/2}\) with the original odd mark, define \(H(r)=\|A_r\|_{\rm HS,h}^2/Z_N>0\) and take \(r<t\le N/2\). In the positive AP two-image representation, \(\log H\) is convex in the continuous admissible clock and
\[
-(\log H)'(r)=\mathbb E_{\nu_r}\{g\tanh[(N/2-r)g]\}
\le\sqrt{\mathbb E_{\nu_r}g^2}.
\]
The centered difference for \(a>0\) with both shifts admissible is \(2H(r)\mathbb E_{\nu_r}[\cosh(ag)-1]\ge a^2 H(r)\mathbb E_{\nu_r}g^2\). Integrating the bound by convexity gives
\[
H(r)/H(t)\le
\exp\!\left((t-r)\sqrt{\frac{H(r-a)+H(r+a)-2H(r)}{a^2H(r)}}\right).
\]
At integral \(a\), the positive numerator has the exact native contraction
\[
Z_N[H(r-a)+H(r+a)-2H(r)]
 =\|B^{(N-r-a)/2}[B^a,O]B^{(r-a)/2}\|_{\mathrm{HS},h}^2.
\]
Expand its spectral entries using \((\lambda_i^a-\lambda_j^a)^2\) to retain both original unequal arcs. For \(a=1\), an \(O(1/R)\) relative commutator norm at \(r\asymp R\) certifies a bounded clock ratio for \(t-r=O(R)\), paying the [sharp marked gap cutoff](ODD_AP_SHARP_TWO_CLOCK_GAP_TAIL.md) without an absolute Gibbs quantile. This is a growing-clock weighted estimate, distinct from any equal-time norm. The required relative native curvature and absolute odd signal lower remain open.
