# Heavy polarization without charging every error to the minority channel

Use the definitions and original normalization of [the heavy polarization margin](WARD_HEAVY_POLARIZATION_MARGIN.md). Set \(S=I_{E+}+I_{B-}\), \(L=I_{E-}+I_{B+}\), \(d=J_{E+}-J_{B-}+J_{E-}-J_{B+}\). Let \(d\mu_s=\sinh\omega\,d\nu_{\chi,s}\) for the complete current \(\chi=E+B\), retaining the interference in each spin, and \(z=\tanh((N/2-t)\omega)\). The two-reader formula gives the exact combined contrast
\[
-2P/Z_N^2=\sum_{s=\pm1}\int[(S-L)z-sd]\,d\mu_s .
\]
Thus if \(S-L>0\) and \(|d|\le z_0(S-L)\), the contribution with \(z\ge z_0\) has the desired sign; the remaining weighted deficit is measured with the original low-gap current, not an unweighted intensity.

Let \(I_{\chi,s}=\int d\mu_s\), \(\Delta_\chi=\sum_s\int(1-z)d\mu_s\), \(d_I=I_{E+}-I_{B-}+I_{E-}-I_{B+}\), and \(\Delta_d=d_I-d\). Exact separation gives
\[
\begin{aligned}
-P/Z_N^2={}&(I_{B-}-I_{E-})I_{\chi,+}+(I_{E+}-I_{B+})I_{\chi,-}\\
&-\tfrac12\big((S-L)\Delta_\chi-(I_{\chi,+}-I_{\chi,-})\Delta_d\big).
\end{aligned}
\]
In a saturated clock \(z=1\), the same-spin dominance bounds alone pay the leading terms even with very unequal correct channels. For the actual finite AP clock, the displayed signed correction must be controlled: at \(\omega\ge g\), \(1-z\le2e^{-2(N/2-t)g}\), with smaller gaps still included separately. If either component is identically zero, the original two-reader determinant vanishes identically, so there is no strict result from only one component. No native weighted margin is asserted.
