# An exact positive Wilson bridge test for the odd kinetic endpoint

Use the actual potential-centered transfer \(T'=A^{1/2} K A^{1/2}\) on its physical positive support, with \(A=vF\) and \(K\) the normalized, genuine full Wilson convolution on gauge links. This uses the full positive probability kernel of \(K\), not a presumed positive kernel for \(K^{1/2}\). If the native odd test was posed in the kinetic-centered representation, transport it simultaneously by the polar partial isometry; the overlap of a trial with that transported test must be estimated and is not fixed by this change of representation.

For an odd Hermitian gauge-invariant multiplication trial \(X\),
\[
 [T',X]=J+M-M^*,\qquad
 J=A^{1/2}[K,X]A^{1/2},\qquad M=A^{1/2}K[A^{1/2},X].
\]
These identities may first be interpreted on a finite common core with the indicated finite trace norms. With \(k(U,V)\) the symmetric normalized Wilson gauge kernel and \(\Delta(U,V)=X(V)-X(U)\), Jensen at fixed \(U\) and then integration give the operator inequality \(J^*J\preceq R\), where \(R\) is multiplication by
\[
 R(V)=A(V)^{1/2}\left[\int k(U,V)\Delta(U,V) A(U)\Delta(U,V)\,dU\right]A(V)^{1/2}.
\]
Indeed the norm-square of the integral acting on a trial test vector is bounded by the integral of its norm-squares under the probability \(k(U,V)dV\). The weight \(A(U)\) stays **inside** this two-field integral; a replacement by \(A(V)\) is not part of the inequality.

In the exact one-clock two-arc sum, define the contribution of \(J\) alone by
\[
 D_J=\frac1{2Z}\sum_{r=0}^{N-2}
 \|(T')^{r/2}J(T')^{(N-2-r)/2}\|_{\rm HS}^2,\qquad Z=\operatorname{Tr}(T')^N .
\]
Weighted scalar AM--GM in the spectral basis of \(T'\), and \(J^*=-J\), give
\[
 D_J\le\frac{N-1}{2Z}\operatorname{Tr}(T')^{N-2}R .
\]
The other two pieces have their corresponding endpoint estimates, or one may keep their full interference in the original defect sum. This reduction requires a genuine \(O(N^{-2})\) bridge energy in \(Z\)-normalized adjacent thermal units for a useful \(O(N^{-1})\) defect. An order-one unweighted Coulomb derivative budget would at best lead to a much larger heat-scale upper bound without extra physical estimates. Neither the matter term nor the physical overlap is paid by this identity.

One can retain the interference between the pieces rather than bound them separately. With \(F_U=A(U)^{1/2}\), the exact full commutator kernel is \(k(U,V)E(U,V)\), where
\[
 E(U,V)=F_UF_VX(V)-X(U)F_UF_V .
\]
The same Jensen inequality, followed by the skew-adjoint and spectral arguments, gives for the full defect
\[
 D(X,X)\le \frac{N-1}{2Z}
 \operatorname{Tr}\!\left[(T')^{N-2}
 \left(V\mapsto\int k(U,V)E(U,V)^*E(U,V)\,dU\right)\right].
\]
Here the operator in parentheses is multiplication by the given positive matrix. Compressing to physical Gauss states preserves the bound because \(T'\) and \(X\) commute with the Gauss projector. This is an actual positive Wilson bridge test of the *combined* matter and kinetic difference, with all original thermal factors retained. No heat-kernel substitution or asymptotically small bridge energy is assumed.
