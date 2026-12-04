# Sharp compact AP band inference on a common physical clock grid

Use the original scalar gauge-native odd source, positive AP transfer, common oriented vacuum, and original separated reference of AP_NATIVE_SEPARATED_REFERENCE_RENORMALIZATION. To compare genuine cutoff histories, fix the same physical circumference \(T\) and grid \(\Delta=T/M\) (each lattice has \(N\) divisible by integer \(M\)); use the same matched source labels, AP seam and complete physical marks. Read at integers \(r=r_0,\ldots,\lfloor M/2\rfloor\), \(0<r_0<M/2\), with genuine disjoint source supports. This result is an inference from measurements **at each cutoff**, not a cross-cutoff identification of the transfer operator or a prediction of the interacting normalization.

## Exact scalar likelihood constraints and sharp lower band

Write \(\lambda\) for the probability measure after separated reference normalization at \(r_0\Delta\), \(x=e^{-\Delta\omega}\in[0,1]\), \(K=M-2r_0\). Take the compact measure \(\sigma(dx)=\lambda(dx)/(1+x^K)\) and define
\[
 A_r(x)=x^{r-r_0}+x^{M-r-r_0},\qquad
 m_r=G(r\Delta)/G(r_0\Delta)=\int A_r\,d\sigma,\quad m_{r_0}=1 .
\]
The denominator \(1+x^K\) and forward/reverse polynomial retain both actual AP arcs; \(x=0\) allows escaped UV only as a compactification endpoint, while \(x=1\) is genuinely static. A target band \(a<x<b\), \(0<a<b<1\), is the bounded positive physical energy interval \((-\log b/\Delta,-\log a/\Delta)\).

The exact smallest band mass compatible with these scalar clock data *in the compact transfer class* is the following finite convex optimization. Split \(\sigma\) into three nonnegative measures on the closed intervals \([0,a],[a,b],[b,1]\), and keep each one's monomial moments \(y_{j,k}\) for \(k\le K\). Constrain \(\sum_j L_{y_j}(A_{r_0})=1\) and \(\sum_j L_{y_j}(A_r)=m_r\) (or enforce their simultaneous measured intervals). Minimize \(L_{y_{\rm middle}}(A_{r_0})\). A minimizer may move any middle endpoint atoms into the outside measures without changing data or increasing objective, so this is the **open** band minimum. Both inclusion of an infinity atom and relaxation to available clock intervals are conservative for a fixed genuine gauge-ensemble observation.

For each measure on \([l,u]\), its exact moment cone at even degree \(K=2d\) is
\[
 (y_{i+j})_{0\le i,j\le d}\succeq0,\qquad
 \big(-y_{i+j+2}+(l+u)y_{i+j+1}-lu y_{i+j}\big)_{0\le i,j<d}\succeq0.
\]
For \(K=2d+1\) substitute the two localizing matrices \((y_{i+j+1}-l y_{i+j})_{0\le i,j\le d}\) and \((u y_{i+j}-y_{i+j+1})_{0\le i,j\le d}\). To check sufficiency, every polynomial of degree ≤\(K\) nonnegative on \([l,u]\) admits exactly the SOS parity decomposition tested by these matrices: substitute \(x=(l+uy^2)/(1+y^2)\), multiply by \((1+y^2)^K\), factor the resulting globally nonnegative real polynomial as a sum of squares, and split the squares into even/odd parts by averaging \(y\) and \(-y\). For even \(K\) the terms pull back to SOS plus \((x-l)(u-x)\) times SOS, and for odd \(K\) to \((x-l)\) and \((u-x)\) times SOS with the stated degree caps. Nonnegativity against every such test implies membership in the compact moment cone by separating hyperplanes; the cone is closed because bounded constant moment bounds total mass. This also covers singular feasible data without pretending a numerically PSD fit is an exact certificate.

For a simple independently replayable lower certificate, find rational \(c_r\) with \(P=\sum_r c_r A_r\) satisfying \(P\le0\) on the two outer intervals and \(P\le 1+x^K\) on \([a,b]\). Then \(\lambda(a<x<b)\ge\sum_r c_r m_r\) (the endpoints cannot create false positives). Certify in native raw units by testing \(\sum_r c_r G_r-\epsilon G_{r_0}>0\) simultaneously, including positive \(G_{r_0}\) and true oriented vacuum. This avoids separately dividing noisy correlators and permits same-path covariance for all the original clocks. The SDP can search for such contrasts, but it is not necessary to trust floating-point optimization outputs. Exact polynomial/Sturm or SOS validation suffices. No full positive gauge-law claim follows merely from positive moment feasibility.

## Explicit multi-scale free calibration, not an interacting result

Take \(M=12,r_0=1\), \(a=1/50,b=11/20\), so \(K=10\). The palindromic test in the degree-ten clock basis (with zero coefficients at degrees 0, 1, 9 and 10)
\[
 P(x)=-\frac{64}{(b-a)^2}x^2(1-x)^2(x-a)(1-ax)(x-b)(1-bx)
\]
lies in the exact AP clock span: coefficients below degree 5 multiply the corresponding paired clock, and the coefficient of \(x^5\) is divided by two for the midpoint. It vanishes at static and escaping endpoints, is nonpositive outside the requested band, and is at most one inside because \(x^2(1-x)^2\le1/16\), the two linear factors in \(ax,bx\) are in \([0,1]\), and \((x-a)(b-x)\le(b-a)^2/4\). This gives an actual certified lower contrast even when no near-unit local first-step defect is available. It uses clocks \(T/12,\ldots,T/2\) with the first two polynomial coefficients zero, but their measured reference/consistency data can still enter the optimal cone.

On the original fixed-flat gauge benchmark (identity links and seam, not a Gauss-projected interacting ensemble), use the balanced source \(C_A\) and finite dispersion from AP_NATIVE_FIXED_FLAT_ODD_BAND. The same fixed physical grid and the same dual polynomial give the following certified lower bounds, with 40-decimal directed spectral evaluation:
- At \(N=36\), for each \(m=0,\pm1/2592\), the actual reference-band mass is above \(2.0\times10^{-7}\) (dual lower endpoints about \(2.2493\) to \(2.2518\times10^{-7}\)).
- Along the massless fixed-flat \(N\) divisible by 12 sequence, the limiting reference-normalized contrast is above \(1.4\times10^{-4}\). The free \(N^9\) cancels in the ratio; this finite-volume comparison demonstrates how far two cutoff ratios may be from one another even at the same clock fractions. No matching exponent is assumed for the inference method or any interacting data.

The continuum replay uses the existing free dominated limit, all \(\|n\|_\infty\le12\), and separate per-clock tails bounded by \(2\sum_{k\ge13}(24k^2+2)b_r^{-k}\) with rational \(1<b_r<e^{\pi r/6}\) verified by directed Taylor bounds. It does not use the shorter-time bounds from an unrelated later reference. The companion also replays 4,779 polynomial interval checks of the palindromic clock identity and the analytic range test. For genuine interacting step-scaling: obtain same-physics raw reference values with their positive vacuum and complete clock intervals at each cutoff; compare their finite-band certificates without fitting an exponent, then separately infer any reference-amplitude ratio from the actual matched positive means. No interacting sample, across-cutoff measure convergence, or score increase follows here.
