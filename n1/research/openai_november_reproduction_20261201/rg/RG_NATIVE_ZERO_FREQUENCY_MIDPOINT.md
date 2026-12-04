# Original AP zero-frequency covariance from the midpoint and first Fourier mode

Use the genuine selfadjoint time-slice physical operators \(M,B\) and original AP trace normalization of RG_NATIVE_MATSUBARA_COVARIANCE.md. Center them by their original thermal means. Let \(K_r\) be their symmetrized real matrix Gram at clock \(r\), obtained from the original transfer with both AP orientations. In each gap \(\omega\ge0\), write \(q=e^{-\omega}\), \(z=N\omega/2\), \(u=\omega/2\), and let \(d\mu\) be the positive matrix measure giving \(K_0\). Thus the lag weight is
\[
 k_r(q)=\frac{q^r+q^{N-r}}{1+q^N}.
\]
This includes diagonal/degenerate-energy modes even after subtracting the mean. Define \(S_j=\sum_{r=0}^{N-1}\cos(2\pi jr/N)K_r\). The exact Fourier weights are
\[
 F_0=\tanh z\,\coth u,\qquad
 F_j= F_0 \frac{s}{s+a_j},\quad
 s=\sinh^2 u,\quad a_j=\sin^2(\pi j/N)\quad(j\ne0).
\]
At zero gap set \(F_0=N\) and \(F_j=0\); at \(q=0\) both limits are \(1\). The identity comes from summing the two geometric series in the original AP pair weight. All \(S_j\) are PSD, and \(S_0-S_j\succeq0\).

**For \(N\ge4\), and hence every admitted period**, let \(K_*=K_{\lfloor N/2\rfloor}\), the nearest physical integer midpoint Gram. Then
\[
 0\ \preceq\ S_0-NK_*\ \preceq\ 2S_1. \tag{1}
\]
For the lower bound \(k_r\ge k_{\lfloor N/2\rfloor}\) at every site. For the upper bound it is enough to show \(F_0-2F_1\le N\,{\rm sech}\,z\), as the nearest midpoint has weight \(\cosh((N/2-\lfloor N/2\rfloor)\omega){\rm sech}\,z\). If \(\zeta=s/a_1\ge1\) the left side is nonpositive; for \(0<\zeta<1\) its ratio to \(N\,{\rm sech}\,z\) is
\[
 \frac{\sinh z}{z}\,(u\coth u)\,\frac{1-\zeta}{1+\zeta}.
\]
The log is at most \(z^2/6+u^2/2-2\zeta\le0\), because \(\zeta\ge z^2/\pi^2\) and \(1/6+1/(2N^2)\le2/\pi^2\) for \(N\ge4\). Here \(\log(\sinh z/z)\le z^2/6\) follows by integrating \(\coth z-1/z\le z/3\); the latter is the nonnegative power-series inequality \((1+z^2/3)\sinh z\ge z\cosh z\). Also \(u\coth u\le\cosh u\le e^{u^2/2}\), and \(\log[(1-\zeta)/(1+\zeta)]\le-2\zeta\). At zero gap (1) uses equality of the entire static weight. The coefficient on \(N K_*\) therefore cannot be reduced universally. If only mode \(j\ne0\) is available, \(S_1\preceq (a_j/a_1)S_j\) whenever \(a_j\ge a_1\); for \(j'= \min(j,N-j)\), the cost is at most \(j'^2\). The verifier used the conservative rational replacement \(a_1=10/N^2\), which preserves the proof because \(1/6+1/(2N^2)\le1/5\).

One can bracket the mixed projected score directly by
\[
 |(S_0)_{MB}-N(K_*)_{MB}|\le2\sqrt{(S_1)_{MM}(S_1)_{BB}}.
\]
This uses only the PSD remainder in (1); no assumption that the mixed spectral measure is positive. Or use \(|(S_0)_{MB}|\le \sqrt{(NK_*+2S_1)_{MM}(NK_*+2S_1)_{BB}}\) when only diagonal inputs are accessible. The mixed physical clocks agree with original mass-cofactor/gauge covariances at every integer lag, including coincidence because \(B\) is multiplication independent of the fermionic source. On the strict chart their good-law counterparts differ by the native fixed-degree cofactor error, negligible even after summing all \(N\) lags. The **diagonal** mass Gram in the bound must be the original operator-product Gram: a two-mass raw Grassmann derivative at coincidence can differ by contact and cannot be substituted without the exact coherent correction. No independent exterior law or reweighted current is used.

Equation (1) isolates the missing temporal zero-frequency information in a *single ordinary macroscopic original clock* plus the first measured nonzero diagonal responses. In particular, nonzero-frequency data cannot see the static part even if known perfectly, and the midpoint can be certified directly on the same AP history. There are no measured values for this clock suite in the interacting campaign; only the transfer enclosure is proved. This is at fixed spatial endpoints or under a specified physical spatial test operator—not a uniform spatial collective bound without controlling the input Grams for that operator. No score change.

The exact checker passed 38,454 rational inequalities, including both period parities and (q=0,1).
