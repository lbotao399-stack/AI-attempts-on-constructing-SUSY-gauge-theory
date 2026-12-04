# Implementing native heavy upstream and sharp-defect Grams by one Green glue

Keep \(m=-1/2,\ \beta=4\log N\), the original AP transfer and vacuum \(Z\), both ordered source endpoints (all coherent fermion signs, independent histories where required, and local contacts), and the closing projection. Select one spatial link on one native temporal cut. Its kinetic class convolution has \(\lambda_d(\beta)\) in representation dimension \(d\ge1\). The signed high-cut obstruction for the actual adjoint bad-angle indicator remains; it is not removed by an auxiliary full-volume pressure.

## A closed positive one-link kernel for the sharp-cut tail

Normalize the link Casimir \(\mathcal C=\sum_{i=1}^3 X_i^\dagger X_i\) to eigenvalue \(d^2-1\) (rescale the three invariant left derivatives if necessary). Let \(G=(I+\mathcal C)^{-1}\). Its *actual central convolution kernel* on SU(2) with normalized Haar is
\[
 g(\phi)=\frac{\pi-\phi}{2\sin\phi},\qquad 0<\phi<\pi.
\]
Indeed the character expansion is \(\sum_{d\ge1}\chi_d/d\) and \(\chi_d(\phi)=\sin(d\phi)/\sin\phi\). The sine series sums to \((\pi-\phi)/2\), in the Abel sense. Alternatively use the nonnegative mixture \(\int_0^1(-\log r)\,p_r(\phi)\,dr\) of normalized central probability kernels \(p_r=(1-r^2)/(1-2r\cos\phi+r^2)^2\), eigenvalue \(r^{d-1}\). It has eigenvalue \(\int_0^1(-\log r)r^{d-1}\,dr=d^{-2}\). This gives the same integrable nonnegative kernel without reliance on a formal series at zero. Near identity \(g(\phi)\sim\pi/(2\phi)\) and the Haar radial measure is \((2/\pi)\sin^2\phi\,d\phi\); the \(L^1\) norm inside angular radius \(\delta\) is \(O(\delta^2)\). No singularity occurs at \(\phi=\pi\).

Let \(P_d\) be the native exact dimension pin (kernel \(d\chi_d\)), \(Q_J=I-\sum_{d=1}^J P_d\), \(\mu_d\) the signed class eigenvalue of \(K_{\rm bad}\) for the sharp original adjoint-curvature event. From the [native sharp bad cut](WARD_HEAVY_NATIVE_LOCAL_BAD_PLAQUETTE_CUT.md), with \(\phi_0=\arcsin(1/480)\), \(e_*=1-\cos\phi_0\), one integration by parts gives \(|\mu_d|\le C e^{-\beta e_*}d^{-2}\). Therefore
\[
 0\preceq |K_{\rm bad}|Q_J\preceq C e^{-\beta e_*}GQ_J .
\]
The right is strictly local; it replaces one original temporal bond convolution with the positive operator \(GQ_J\), not every bond or the sea/vacuum theory. It can be read by the original shell of two reflected endpoint histories with a single glue
\[
 g_J(\phi)=g(\phi)-\sum_{d=1}^J\chi_d(\phi)/d .
\]
Its coordinate kernel need not be pointwise positive; its Fourier multiplier *is* nonnegative. All other link factors and endpoint weights (e.g. the actual adjacent \(S K_\beta^a h\) from the unsymmetrized source cut) remain. \(GQ_J\) commutes with both endpoint gauge actions, so use the original projection, orientation and denominator. The same coordinate formula with the unprojected \(g\) and \(J\) finite-irrep pin subtractions is an alternative implementation. The left/right cross tail is bounded by the polar trace norm of these corresponding native weighted Grams with the original polarization matrix. There is no need for the global regulator pressure or an unweighted \(I\) cut just to certify the sharp-defect high part.

Given more low interval data, there is a sharper exact enclosure for the positive high Gram of a family \(Y\):
\[
 \sum_{J<d\le L}|\mu_d|\,Y^\dagger P_d Y
 \ \preceq\ Y^\dagger |K_{\rm bad}|Q_JY
 \ \preceq\ \sum_{J<d\le L}|\mu_d|\,Y^\dagger P_dY
       + C e^{-\beta e_*}Y^\dagger GQ_LY .
\]
The one-dimensional \(\mu_d\) can be interval-integrated separately. Each \(Y^\dagger P_dY\), with common \(1/Z\) where intended, is an exact same-endpoint reflected pin reading. One can also retain the *signed* exact truncated cross values \(\mu_d R^\dagger P_d L\) and only use the Green envelope for the omitted part. The auxiliary data are explicit positive cut Grams; whether they are small relative to the physical Ward-current margin remains a numerical/analytic question.

## The exact raw upstream diagnostic using only four local cut forms

Let \(h\) be the actual upstream endpoint immediately before the known adjacent one-link convolution in the [interference diagnostic](WARD_HEAVY_UPSTREAM_GRAM_INTERFERENCE.md). It is formed by stopping the existing ordered product at that link; no inverse kinetic operator is applied. Let \(B_0=e^{|v|}F_0\) be the independent-link local comparator from the unsymmetrized leakage proof, frozen in this link (one may use a covariant staple reference with the same exterior). Include the same original normalization in every Hilbert–Schmidt column norm. For \(h\) in the regular core, the exact operator identity \(G+\sum_i X_i^\dagger G X_i=I\) gives
\[
 \|B_0^{1/2}h\|^2
 =\langle B_0^{1/2}h,G B_0^{1/2}h\rangle
   +\sum_{i=1}^3\langle B_0^{1/2} X_i h,G B_0^{1/2} X_i h\rangle .
\]
It only uses that \(B_0\) is independent of the varying link and the native left derivatives commute with \(G\). The positive form identity extends by spectral convergence (the derivative can be interpreted as distribution paired with \(G^{1/2}\) if needed). For finite coherent sources, compute \(X_i h\) by the actual product rule at this link. The kinetic factors commute with invariant derivatives; derivatives of the spatial multiplier and coherent source coefficients retain their full native clover/fermion terms. Generator indices can be rotated by a gauge action, but their complete contracted reflected sum is invariant. This measures the one-step upstream norm directly via one unmarked and three differentiated Green glues while keeping both source histories and the physical \(Z\). A derivative of a fake square root/uncoupled source does not implement it.

For an optional bounded kernel replay, replace \(G\) by the exact positive Abel regulators \(G_r\) with eigenvalues \(r^d/d^2\) (their coordinate kernel is \(\operatorname{Im}[-\log(1-r e^{i\phi})]/\sin\phi\)). \(G_r\) increases to \(G\) in the operator order. On \(Q_J\), \(0\preceq G-G_r\preceq[(1-r)/(J+1)]I\) since \(1-r^d\le d(1-r)\). The exact Green kernel is already locally integrable so no r extrapolation is needed if the corresponding cut can be evaluated directly.

This is an implementation-ready same-original-AP supplier for the previously undefined high and upstream controls, not a claim that their native measured size is sufficient. It does not compare the actual Ward readouts across altered global thermal laws and confers no score.
