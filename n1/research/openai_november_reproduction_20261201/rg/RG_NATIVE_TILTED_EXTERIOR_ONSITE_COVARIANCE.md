# RG lane: native exterior covariance for positive onsite marks

On a strict all-period angular good event, with \(|m|=O(\beta^{-1})\), native \(D\) satisfies \(\Re D\ge c(W+\beta^{-1})\) for covariant positive Wilson half-Laplacian \(W\). Keep the AP seam and signed partition. Let \(\nu_g\) be the native unmarked good law. All plaquette chord moments in \(L^p(\nu_g)\) are \(O_p(\beta^{-1/2})\) by the original one-face insertion and good/aux comparison. Consider a bounded number of full gauge-invariant positive fixed-rank onsite marks \(u_xP_x\), with \(P_x\) color scalar, positive Hermitian spin matrix compatible with the real Majorana Pfaffian orientation, and \(u_x\ge0\). The following applies to the original good tilted law, not the absolute Pfaffian law or independent exterior.

## Diagonal score bound and flat parametrix

The torus scalar Sobolev inequality \(\|f\|_4^2\le C(\|\nabla f\|_2^2+N^{-2}\|f\|_2^2)\) applied to the modulus of spin-color fields and diamagnetism imply
\[
 \|(W+\beta^{-1})^{-1/2}r\|_2\le C\|r\|_{4/3},\qquad
 |lD^{-1}r|\le C\|l\|_{4/3}\|r\|_{4/3}
\]
uniformly (same for the positively marked D). Thus diagonal blocks and positive Pfaffian log derivatives are uniformly bounded. For bounded total positive strength, the tilted/unmarked good probability density and its inverse are bounded by \(\exp(C\sum_x u_x)\); indeed all such log derivatives have magnitude \(C\) and their real parts are nonnegative by accretivity. Native plaquette Lp estimates therefore withstand this tilt for fixed \(p\).

Work in a nonwrapping radius \(2R\) cube about a site \(x\) at one mark; move the real AP seam away from the cube by scalar rephasing if necessary. Use coordinate-order axial gauge from its center. Gauge-fixed link chord at radius \(\rho\) is bounded by \(O(1+\rho)\) elementary face chords (commute the single unit difference through the later coordinate segments), so its tilted \(L^p\) cost is \(O_p((1+\rho)/\sqrt\beta)\). Each gauge face may be conjugated; no independence or product law is used.

The infinite-lattice free massless Wilson inverse is defined by Fourier transform (only zero \(k=0\)); its kernels for the right and left operator decay \(C(1+\rho)^{-3}\) by dyadic decomposition of the first-order symbol near zero and smoothness elsewhere. Let \(u,v\) denote these color-scalar trial Green columns for each center spin-color input, cut by a smooth spatial-and-temporal bump equal to 1 inside radius R and supported within radius \(2R\). If the original mark has strength \(u_x\) include it in both native and free operator and in the two trial Green solutions by the finite-rank onsite resolvent identity, retaining the same free decay uniformly for bounded \(u_x\), since the free diagonal resolvent is accretive. Distinct marks may be omitted in the trial and in the linear residual expressions when they lie outside the support; alternatively compare diagonals by the original weighted inverse estimate for separated other marks. Coercivity and the same \(L^p\) gauge control apply throughout positive interpolation.

With native residual right \(r=e-Du\) and left \(l=e^\dagger-v^\dagger D\), the exact Schur-like identity through the same native \(D\) is
\[
 e^\dagger D^{-1}e=e^\dagger u+v^\dagger r+lD^{-1}r .
\]
For spin test entries \(e\) may be different on the two sides. The \(L^4(\nu_{g,u})\) norms of the \(\ell^{4/3}\) norm of \(l,r\) are bounded by
\[
 C[R^{-1}+R/\sqrt\beta+\beta^{-1}(1+\log R)^{3/4}].
\]
The cutoff commutator lives on a shell and is \(O(R^{-4})\) per coordinate; the gauge term is the pointwise free \(O((1+\rho)^{-3})\) decay times the ribbon chord; mass term follows from the marginal sum of the unweighted free kernel to the \(4/3\) power. These are mixed-norm bounds by Minkowski, requiring only the one-face fourth chord moment, not factorization.

Contract now with the onsite gauge-invariant spin projector and take the color trace. The center trial value gives the exact flat reference score and one half of the diagonal trace is the Majorana log derivative. The linear \(v^\dagger r\) term from the free cutoff is \(O(R^{-3})\) by shell summation, and the one from \(m\) is \(O(\beta^{-1})\) since the free kernel is square summable in 4d. The gauge part uses \(\operatorname{tr}_{\rm adj}(U-I)=O(\|U-I\|^2)\) for the real orthogonal adjoint link; this follows from \(2\operatorname{tr}(I-U)=\|U-I\|_F^2\). The free columns and the inserted projector are color scalar, so this applies before any expectation and without a coordinate choice for spin indices. Thus in \(L^2\) that part is at most \(C\beta^{-1}(1+\log R)\) by the product of two free kernels and the ribbon bound. The quadratic \(lD^{-1}r\) term has \(L^2\) error at most the square of the displayed residual scale. Taking \(R=\lfloor\beta^{1/4}\rfloor\) gives \(L^2\) error \(O(\beta^{-1/2})\) against the deterministic free diagonal score. All estimates are exact native-law comparisons conditioned on the good chart.

## The resulting original exterior estimate

For two marks on distinct segments at separation \(\gtrsim\beta K\), local trial supports do not meet other marks. Conditional expectation onto the original tilted exterior contracts \(L^2\) and preserves constants. Thus for the original tilted exterior score means \(\bar f_x,\bar f_y\),
\[
 |\operatorname{Cov}_{\mathrm{tilted\ ext}}(\bar f_x,\bar f_y)|\le C/\beta .
\]
Combine with the already derived conditional mixed Hessian and conditional covariance \(O(\beta^2\varepsilon+\beta^3J e^{-cK})\) when useful. Even without the conditional factorization, on the same tilted good full law the fixed-field Hessian decays exponentially in separation and the unconditional score covariance is \(O(\beta^{-1})\). The same proof gives an \(O(\beta^{-1/2})\) covariance with a uniformly bounded gauge spectator, or \(O(\beta^{-3/2})\) with an unscaled plaquette action \(1-\operatorname{tr}(U_P)/2\), whose good \(L^2\) norm is \(O(\beta^{-1})\). These are site-level, absolute estimates; summation over a growing space-time volume or multiplication by a native inverse-current scale is not justified.

For fixed many finite-rank marks, the corresponding undivided partition/source derivatives on the bad set are finite degree cofactor expansions, bounded by \(\mathrm{poly}(\beta)e^{-c\beta^2}\) at the original unmarked normalized Z via the all-degree clipping. The good tilted partition is no smaller than good unmarked. Thus the full original \(\partial_{u_x}\partial_{u_y}\log Z_u\), if needed as a signed derivative ratio, differs from the good ratio by this exponentially small error. This does not extend the probabilistic conditional covariance to the bad signed set. No nonzero Ward sign, actual tuned mass, scale-uniform summed exterior mixing or score increase follows.
