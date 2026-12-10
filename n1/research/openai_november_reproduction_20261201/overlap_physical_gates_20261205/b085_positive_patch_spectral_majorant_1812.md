# B08.5: a positive patch-local upper certificate for spectral leakage

Use the same actual Hermitian adjoint overlap \(A\), \(\|A\|\le1\), and genuine localized trial columns \(Y_0\) as in [the patch return](b085_patch_matrix_and_native_leakage_1712.md). The hard-return certificate there has a local polynomial matrix and two nonlocal source-weighted spectral Grams. Both Grams have deterministic **upper** certificates that are patch-computable, although these upper certificates need not be small.

For \(0<w\le1/4\) and integer \(d\ge1\) define the nonnegative polynomial in \(y\in[0,1]\)
\[
 p_{d,w}(y)=\left[
 \frac{T_d((1+4w^2-2y)/(1-4w^2))}
 {T_d((1+2w^2)/(1-4w^2))}
 \right]^2.
\]
For \(0\le y\le w^2\), the argument of \(T_d\) is at least the denominator argument \(>1\), so \(p_{d,w}\ge1\). On \(4w^2\le y\le1\), the argument lies between \(-1\) and \(1\), so \(p_{d,w}\le4 e^{-c d w}\), using \(\operatorname{arcosh}[(1+2w^2)/(1-4w^2)]\ge c_0 w\). Globally \(p_{d,w}\le e^{C d w}\) up to a universal prefactor (use the \(\cosh\) upper bound at \(y=0\)); retaining this overshoot is essential. Therefore for the actual physical operator
\[
 Y_0^*1_{[0,w]}(|A|)Y_0\preceq Y_0^*p_{d,w}(A^2)Y_0
 \preceq C e^{Cdw}Y_0^*1_{[0,2w)}(|A|)Y_0+4e^{-cdw}Y_0^*Y_0.
\]
The bounds are for the selected source, not for the number of low eigenvalues or an averaged proxy. For the two leakage terms take \(w=u,v\) whenever both are within the stated range. Or use a single certificate at \(v\) as a coarser upper bound for both. The near-edge indicator is a subprojection of \(1_{[0,v]}(|A|)\); dropping a subtraction is safe for an upper bound but can lose sharpness.

To compute each right-hand polynomial on a patch, use the same gapped Wilson sign approximation and Dirichlet restriction as in the patch return. The coefficients of \(p_{d,w}\) have \(\ell^1\) norm at most \(e^{Cd}\) uniformly in \(w\le1/4\) (the normalizing denominator is at least one). A sign-polynomial depth \(J\) with \(Ce^{Cd-c_0J}\le\epsilon\) certifies the local Gram to Loewner error \(\epsilon Y_0^*Y_0\); all paths in the product have length \(O(dJ)\). Add this positive error to the computed upper bound, without requiring a Dirichlet spectral gap. For a fixed large \(dw\), the high-spectrum error can be a prescribed small constant with bounded overshoot; trying to force it polynomially small in \(\beta\) by \(dw\sim\log\beta\) can make the low-band overshoot polynomially large as well. The unmodified source, regulator, and direct term must still be used, and actual trial columns may differ from the exact global sideband source. This makes a local sufficient leakage test measurable, not a proof that enough rough native patches pass it. No gate or score change.
