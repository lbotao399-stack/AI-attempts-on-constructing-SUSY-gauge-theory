# First-pass heavy midpoint certification with the closest native clocks

Use the complete native \(G_r,D_r,H_s\) normalization in [the integer-clock note](WARD_HEAVY_MIDPOINT_NATIVE_INTEGER_CLOCKS.md), including its sign for \(D_r\), the same physical AP trace, and both folded orientations. These tests require fewer clock measurements than the higher-moment enclosure. They give abstract closed moment relaxations, not physical samples or a Ward sign by themselves.

## Even period: degree two and a closed-form scalar screen

Set \(x=\tanh(\omega/2)\), \(dT_s=dM_s/(1-x^2)\), \(T_{i,s}=\int x^i dT_s\). Since \(\cosh\omega=(1+x^2)/(1-x^2)\) and \(\sinh\omega=2x/(1-x^2)\),
\[
 A:=\tfrac12(G_0+G_1)=\sum_s T_{0,s},\quad
 B:=\tfrac12(G_1-G_0)=\sum_s T_{2,s},\quad
 D_1=2(T_{1,+}-T_{1,-}),\quad H_s=2 T_{1,s}.
\]
Finiteness follows from \(G_0,G_1\). In each spin impose the \(2\times2\) block Hankel condition on moments \(0,1,2\) and \(T_{1,s}-T_{2,s}\succeq0\). These are necessary and sufficient on the abstract closed interval by the explicit [degree-two matrix dilation](WARD_HEAVY_FOLDED_MIDPOINT_CONE.md). For \(S=H_++H_-\) their sum implies
\[
 G_1-G_0\preceq S,\qquad
 \begin{pmatrix}G_1+G_0&S\\S&G_1-G_0\end{pmatrix}\succeq0,\qquad S\succeq\pm D_1 .
\]
The first two margins use only the ordinary norm clocks. The third uses the original signed gamma clock.

In a single scalar direction, with \(G_1\ge G_0\ge0\), the **exact** closed admissible interval is
\[
 \max(G_1-G_0,|D_1|)\ \le S\le\sqrt{(G_1+G_0)(G_1-G_0)} .
\]
If the interval is empty the scalar nearest data are incompatible on any common spectrum. For sufficiency set \(C=S/2\), \(\Delta=D_1/2\). If \(B>0\), place mass \(C^2/B\) at \(x=B/C\), and the remaining \(A-C^2/B\) at \(0\). The bounds give admissible atoms and match the moments \(A,C,B\). Split this same positive measure in the proportions \((C+\Delta)/(2C)\), \((C-\Delta)/(2C)\) to realize the spin difference. If \(B=0\) the only candidate is \(C=\Delta=0\) with all mass at zero. This scalar test is exact for one direction; distinct directions need not share matrix measures, so use the branch PSD cones for the matrix certificate.

## Odd period: degree six from just two adjacent pairs

Set \(x=e^{-\omega/2}\) and \(dT_s=x^{-3}dM_s\) (finite by \(G_{3/2}\)). Use row polynomials
\[
\begin{array}{c|cc}
r & G_r\text{ on }\sum_s dT_s &D_r\text{ on }dT_+-dT_- \\\hline
1/2&(x^2+x^4)/2&(x^2-x^4)/2\\
3/2&(1+x^6)/2&(1-x^6)/2
\end{array}
\]
and \(H_s\) from \((x-x^5)/2\) on \(dT_s\). Apply the closed matrix Hausdorff interval constraints through degree six in each spin, i.e. the degree-three square Hankel and the degree-two \(x(1-x)\)-weighted Hankel, as in the [same-clock matrix construction](../continuum/FOLDED_CLOCK_MATRIX_MOMENT_CERTIFICATE.md). This avoids using the \(r=5/2\) reading or assigning a sign to an unmeasured gamma residual.

## If separate cones pass: couple them on one energy variable

Independent midpoint and first-clock cones can fit different latent spin spectra, even if both fit a common midpoint value. Use one pair of positive measures instead. For even \(N\) let \(h=N/2-t\), \(x=e^{-\omega}\), \(dT_s=x^{-h-1}dM_s\). Then \(I_s,J_s,H_s\) use the three polynomials
\[
 \frac{(1-x^2)(1+x^{2h})}{4},\quad
 \frac{(1-x^2)(1-x^{2h})}{4},\quad
 \frac{x^h(1-x^2)}2.
\]
The ordinary readings use \((x^{h+1-r}\pm x^{h+1+r})/2\) for \(r\le h+1\), with spin sum/difference as previously. Use the same exponents doubled for odd \(N\), \(x=e^{-\omega/2}\), \(dT_s=x^{-2h-2}dM_s\). These follow by multiplying the native \(\sinh\omega\cosh(h\omega),\sinh\omega\sinh(h\omega),\sinh\omega\) by the reweighting factor. Finiteness near zero follows from \(I_s\), whose polynomial is bounded below there, and away from zero from the ordinary nearest norm. Infinite-energy compact endpoints are relaxation points. At zero gap the ordinary mass remains, and all derivative-weighted polynomials are zero.

Try the nearest cone with certified original clock intervals first. Add outer clocks only when they sharpen the Ward interval, or use the common-energy cone when consistency matters. The included replay checked 17,112 exact rational identities across even and odd cases. It checks neither physical data generation nor the signed endpoint.
