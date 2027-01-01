# Actual overlap second-link Hessian scalar contact: exact resolvent and quantum-metric split

Signed /root/np_coefficient_rg, Dec28. Companion to original neutral two-assay anomaly/SD ledger. This isolates the actual remaining microscopic scalar term; no new physical VEV or sign claim. Use original adjoint overlap \(D=(1+\Gamma\epsilon)/2\), \(\epsilon=\operatorname{sign}H\), \(H=\Gamma D_W\), with Wilson kernel at the original mass parameter and smooth gapped collar. All gauge generators are the original additive normalized left Haar \(d_i\) with \(T^a=-i\sigma^a/2\); no new fit or deformation. The raw bare exponent is \(\mathcal B=\frac12\psi^T C D\psi\), actual density with \(w_g\).

## 1. Exact finite Haar-summed overlap Hessian

For hermitian gapped H, put \(R_\omega=(H-i\omega)^{-1}\). The sign identity \(\epsilon=\pi^{-1}\int_{\mathbb R}R_\omega\,d\omega\) is understood symmetrically; its first/second derivatives are absolutely convergent, and on an admitted finite lattice their kernels have the ordinary gapped-resolvent derivative bounds. With \(H_i=d_iH\),
\[
 d_i^2D=\frac{\Gamma}{2\pi}\int_{\mathbb R}
 (2R_\omega H_i R_\omega H_i R_\omega-R_\omega(d_i^2H)R_\omega)\,d\omega .
\]
This is the exact source Hessian in the gauge SD contact, not a zero-momentum external vertex.

Write \(H=H_{\rm diag}+H_{\rm hop}\) with the original on-site Wilson term and single-link nearest-neighbor hoppings. For each adjoint link, \(\sum_a d_{\ell,a}^2 U_\ell^{\rm adj}=-C_A U_\ell^{\rm adj}\) and the same for its inverse. Summing links therefore gives the exact finite relation \(\sum_i d_i^2H=-C_A(H-H_{\rm diag})\), \(C_A=2\). Differentiating the scale-invariant \(\operatorname{sign}(tH)=\operatorname{sign}H\) at t=1 gives \(\int R_\omega H R_\omega\,d\omega=0\). Hence the original gauge-Hessian scalar sum uses precisely
\[
 \boxed{\ \sum_i d_i^2D=\frac{\Gamma}{2\pi}\int_{\mathbb R}
 \left[2\sum_iR_\omega H_i R_\omega H_i R_\omega-C_A R_\omega H_{\rm diag}R_\omega\right]d\omega .\ }
\]
In a translation/covariance-invariant finite torus the one-point link sum divided by the number of sites is the same local scalar mean. For a varying local multi-reader profile the original individual-link formula, not a global Casimir simplification, must be used. Relative signs and the factor of two follow from differentiating the resolvent twice. This shows why substituting the linear Wilson-link Laplacian as if it were the overlap action Hessian is wrong: the quadratic resolvent insertion remains.

## 2. Exact finite scalar trace decomposition, including genuine off-diagonal acceleration

On the invertible \(\nu=0\) subset, the conditional raw fermion scalar contact is
\[
 \langle d_i j_i\rangle_U
 =\frac12\operatorname{Tr}(D^{-1}d_i^2D)
 =\frac12\operatorname{Tr}((\Gamma+\epsilon)^{-1}d_i^2\epsilon).
\]
This formula is merely evaluation of the undivided Berezin coefficient; at accidental zeros and any index use the Pfaffian minor/Grassmann form, not the conditional inverse. Let \(A=\Gamma+\epsilon\). The exact identities
\[
 \{A,\epsilon\}=A^2,\quad
 \{A^{-1},\epsilon\}=1,\quad
 \{\epsilon,d_i\epsilon\}=0,\quad
 \{\epsilon,d_i^2\epsilon\}=-2(d_i\epsilon)^2
\]
imply (relative to the \(\epsilon=\pm1\) eigenspaces)
\[
 (A^{-1})_{\rm diag}=\epsilon/2,\qquad
 (d_i^2\epsilon)_{\rm diag}=-\epsilon(d_i\epsilon)^2 .
\]
Thus the exact scalar evaluation splits into
\[
 \boxed{\ \langle d_i j_i\rangle_U
 =-\frac14\operatorname{Tr}(d_i\epsilon)^2+
 \frac12\operatorname{Tr}[(A^{-1})_{\rm off}(d_i^2\epsilon)_{\rm off}]\ } .
\]
The first term is nonpositive because \(d_i\epsilon\) is hermitian; the second is a real but not sign-controlled off-diagonal acceleration involving the true gauge-source Hessian. No proof that it vanishes under the actual Haar/Pfaffian weight is supplied by \(\epsilon^2=1\), chirality, or stress vacuum energy. The gauge-orbit derivative and a single link derivative are different. The undivided total scalar coefficient extends at accidental rank loss; the inverse expression is only an algebraic evaluation on the invertible subset, not an estimate of zero-mode neighborhoods.

One can further differentiate the exact finite Pfaffian score \(\frac12\operatorname{Tr}(A^{-1}d_i\epsilon)\); its derivative contains both this term and the usual quadratic inverse variation. It reproduces the connected fermionic two-insertion term, not an independent sign inequality. Thus the definite first term cannot be used alone to sign the neutral quartic mean.

## 3. Scope as an original next measurable scalar

Insert this complete second derivative, with its original gauge weight and Pf minor on every sector, into the exact undivided gauge SD identity of the companion:
\[
 \int w_g e^\mathcal B j_i^2=\int e^\mathcal B[d_i^2w_g-w_g\,d_i^2\mathcal B].
\]
The leading canonical-color Fierz of the adjoint current-square selects \(X_6\) (minus twice that raw primitive in the stated spin units); reading it as the original fixed physical uncentered scalar requires the actual source/receiver engineering, all centered lower contractions, and the original scalar identity records. This explicit bare Hessian formula is a concrete exact source for that missing scalar calculation, with no hypothetical modified gauge law. It does not determine its expectation or sign, nor the other independent neutral finite mean. No claim that the complete local scalar is exhausted by the definite projector-metric term.
