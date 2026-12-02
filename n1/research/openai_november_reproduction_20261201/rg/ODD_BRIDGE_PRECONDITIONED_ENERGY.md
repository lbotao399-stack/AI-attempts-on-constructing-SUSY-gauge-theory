# The zero and small-energy cases of the odd positive bridge criterion

Use the symmetric normalized spatial Wilson kernel \(k(U,V)\) and the full positive matter multiplier \(A(U)\) of [the positive bridge test](ODD_POSITIVE_WILSON_BRIDGE_TEST.md). At finite cutoff assume \(F_U=A(U)^{1/2}\) is invertible and let \(X(U)\) be a Hermitian odd multiplication trial. The existing bridge is \(E(U,V)=F_UF_V X(V)-X(U)F_UF_V\). Define
\[
 Y(U)=F_U^{-1}X(U)F_U,\qquad H=(Y+Y^*)/2,\quad B=(Y-Y^*)/2.
\]
This is not an insertion or transfer replacement: the endpoint factors are exactly those of \(E\). Multiplication on the left by \(F_U^{-1}\) and on the right by \(F_V^{-1}\) yields \(Y(V)^*-Y(U)=H(V)-H(U)-B(V)-B(U)\). Hermitian and skew-Hermitian matrices are orthogonal in the real Hilbert–Schmidt inner product. Thus the squared norm of the preconditioned bridge is the sum of the two squared differences/sums with no cross term. Integrating against the genuine \(k(U,V)\,dU\,dV\) gives, exactly,
\[
 2\langle H,(1-K)H\rangle+2\langle B,(1+K)B\rangle .
\]
Here \(K\) is the normalized spatial Wilson convolution, symmetric and positive as an operator, acting componentwise. The last term is at least \(2\|B\|_2^2\); the first is at least \(2\,{\rm gap}(K)\|H-\bar H\|_2^2\) by its spectral gap on the complement of constants. At finite cutoff a strictly positive continuous kernel on the compact product has a gap, for example by subtracting the positive constant lower bound. The same argument can be applied before restriction to Gauss-invariant test states.

In an eigenbasis of \(A(U)\), with eigenvalues \(a_i>0\), one has \(B_{ij}=\sinh((\log a_j-\log a_i)/2)X_{ij}\). Since \(|\sinh z|\ge|z|\) for real \(z\), the integrated squared preconditioned energy also bounds \(\frac12\int\|[X,\log A]\|_{\rm HS}^2\). The scalar Wilson factor in \(A\) drops out of the commutator. 

Exact zero means \(B=0\) and \(H\) constant. Indeed \(B(U)=0\) says \(F_U^{-1}X(U)F_U=F_U X(U)F_U^{-1}\), hence \([X(U),A(U)]=0\), and then \(H(U)=X(U)\). Conversely a constant trial commuting with all \(A(U)\) gives exact zero. More generally any field-dependent trial that commutes pointwise with \(A(U)\) obeys \(E(U,V)=F_U[X(V)-X(U)]F_V\); kinetic/matter cancellation does not reduce this pointwise expression beyond the ordinary field variation.

If \(f_*=\inf_U\sigma_{\min}(F_U)>0\), the unweighted Hilbert–Schmidt bridge integral of \(\|E\|^2\) is at least \(f_*^4\) times the displayed sum. This finite statement has no uniform \(f_*\) or thermal trace comparison. In particular the orthogonality calculation is in the real unweighted Hilbert–Schmidt norm of the preconditioned bridge, not in the actual Fock-weighted normalized physical thermal trace. The actual \(O(N^{-2})\) bridge upper bound and native overlap remain open.
