# A mixed Wilson half-step test for native odd overlap and one-clock defect

Use the same actual physical Gauss Hilbert spaces and ordinary AP thermal trace as the [one-clock test](ODD_ONE_CLOCK_VARIATIONAL_TEST.md) and [positive bridge](ODD_POSITIVE_WILSON_BRIDGE_TEST.md). Put \(B=A^{1/2}K^{1/2}\), \(T=B^\dagger B\), \(T'=BB^\dagger\), \(Z=\operatorname{Tr}T^N=\operatorname{Tr}(T')^N\). The polar partial isometry \(U\) identifies the positive supports. Use bounded Hermitian odd \(O\) on the native kinetic side and bounded Hermitian odd \(X\) on the potential side, preserving the physical subspaces. For the spectral formulas we restrict to their corresponding positive supports (or assume injectivity on the physical spaces). The criterion below requires finiteness of its two Hilbert–Schmidt norms. Write \(\widetilde O=UOU^\dagger\), \(k=N-1\), and define the mixed defect with no polar inverse:
\[
 E=XB-BO,\qquad
 M(X,O)=Z^{-1}\big(\|(T')^{k/2}E\|_{\rm HS}^2+\|ET^{k/2}\|_{\rm HS}^2\big).
\]
In the matched spectral representation, \((EU^\dagger)_{ij}=\sqrt{\lambda_j}X_{ij}-\sqrt{\lambda_i}\widetilde O_{ij}\). Symmetrizing \(i,j\) by Hermiticity gives \(M\) as the sum over \(i,j\), divided by \(4Z\), of
\[
 (\lambda_i^k+\lambda_j^k)\Big[
 (\sqrt{\lambda_i}+\sqrt{\lambda_j})^2|X-\widetilde O|_{ij}^2
 +(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2|X+\widetilde O|_{ij}^2\Big].
\]
Since the product of the first coefficient and the first squared factor is at least \(\lambda_i^N+\lambda_j^N\), it follows that \(M\ge\tfrac12\|X-\widetilde O\|_\rho^2\) in the actual zero-clock norm of \(T'\). In particular \(M\le\varepsilon^2\|O\|_\rho^2/2\) gives the actual overlap \(\langle X,\widetilde O\rangle_\rho\ge(1-\varepsilon)\|O\|_\rho^2\).

Minimizing the spectral quadratic over all Hermitian potential-side operators gives
\[
 (X_*)_{ij}=\frac{2\sqrt{\lambda_i\lambda_j}}{\lambda_i+\lambda_j}\widetilde O_{ij},
 \qquad M_*=\frac1{2Z}\sum_{ij}
 (\lambda_i^k+\lambda_j^k)\frac{(\lambda_i-\lambda_j)^2}{\lambda_i+\lambda_j}
 |\widetilde O_{ij}|^2.
\]
The optimum solves \(T'X_*+X_*T'=2BOB^\dagger\), with spectral solution also given by \(2\int_0^\infty e^{-sT'}BOB^\dagger e^{-sT'}\,ds\). On the positive support this defines a normal unital completely positive map from the kinetic operators (interpreting the integral in the weak sense; the identity maps to the support projection). Positivity of the integrand for positive \(O\) and the finite identity integral justify boundedness; grading and Gauss equivariance are preserved. No assertion is made that the unconstrained optimum is local.

The original kinetic-side one-clock defect \(D(O,O)=C_O(0)-C_O(1)\) has weight \((\lambda_i-\lambda_j)(\lambda_i^k-\lambda_j^k)/(2Z)\) in the same indices. Its termwise ratio to the \(M_*\) weight (when unequal \(\lambda_i,\lambda_j\)) is
\[
 \frac{(1+r)(1+r+\cdots+r^{k-1})}{1+r^k},\qquad
 r=\frac{\min(\lambda_i,\lambda_j)}{\max(\lambda_i,\lambda_j)}.
\]
This lies in \([1,k]\): after expanding the numerator it is \(1+r^k+2\sum_{j=1}^{k-1}r^j\), and \(r^j+r^{k-j}\le 1+r^k\). Hence \(M_*\le D(O,O)\le (N-1)M(X,O)\) for every admissible \(X\). A bound \(M=O(N^{-2})\|O\|_\rho^2\) would simultaneously prove native \(O(N^{-1})\) relative one-clock defect and actual overlap. In fact the positive spectral sum makes \(C_O(t)\) log-convex in \(t\). For \(t\ge1\), \(C_O(t)/C_O(0)\ge[C_O(1)/C_O(0)]^t\); hence for \(M\le c C_O(0)/N^2\), the midpoint-to-contact ratio has \(\liminf\ge e^{-c/2}\) (use either neighboring integer when needed). Absolute native source normalization and the mixed estimate itself on the tuned trajectory are still missing. All norms here are actual two positive thermal traces and use the complete original half-step, not a model of its kernel or a claim of physical gap from the spectrum of \(K\).
