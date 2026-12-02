# A macroscopic gauge-invariant tree-dressed odd trial and its noise obstruction

On the full spatial gauge-link/Fock Hilbert space, choose a nearest-neighbor spanning tree with root \(x_0\). For a real fixed spinor and an orthonormal real color basis let \(u_j(U)(x)=N^{-3/2}\operatorname{Ad}(U^{\rm tree}_{x\leftarrow x_0})e_j\), suppressing the spin factor. The three profiles are orthonormal for every \(U\) and supported on the whole volume. \(O(U)=i\prod_j c(u_j(U))\) is a Hermitian odd involution. Under site gauges the profiles transform covariantly with a common root frame rotation of determinant one; their Clifford three-blade is hence an equivariant multiplication operator on the physical state space. This addresses the bare support issue of the [free onsite obstruction](ODD_FREE_CRITICAL_SUPPORT_OBSTRUCTION.md), not the native thermal overlap.

Under the original normalized spatial Wilson kernel at fixed input \(U\), write \(V_e=H_e U_e\) with independent central inverse-symmetric \(H_e\). Let \(M_{ij}=\langle u_i(U),u_j(V)\rangle\) and \(a_1=\mathbb E\chi_1(H)/3\) for the adjoint. Expand the squared Frobenius norm as a double sum over vertices \(x,y\). In the trace pairing, the noisy tree path common prefix cancels by orthogonality. Then the two independent suffixes from their last common vertex are averaged in the adjoint, each link giving \(a_1 I\); the deterministic suffixes cancel with the corresponding original transports. Thus
\[
 \mathbb E[\|M\|_{\rm F}^2\mid U]=3N^{-6}\sum_{x,y}a_1^{d_{\rm tree}(x,y)}
     \le C(1+\kappa)^3/N^3 .
\]
For the last bound the tree distance is at least torus graph distance, and \(a_1=1-4/\kappa+O(\kappa^{-2})\) at large \(\kappa\) by the radial Haar moments and the normalized adjoint character. On compact \(\kappa\) ranges the supremum of \(|a_1|\) is strictly less than one, so a three-dimensional geometric shell bound works uniformly after enlarging \(C\). The trace on the *uniform normalized Fock space* of the two Clifford blades is \(\det M\) by pair contractions, and \(|\det M|\le\|M\|_{\rm F}^2/3\) because each singular value is at most one. Therefore the same draw satisfies
\[
 \mathbb E\operatorname{tr}_{\rm F}|O(V)-O(U)|^2
 \ge 2-C(1+\kappa)^3/N^3
\]
uniformly in \(U\). At logarithmic coupling the simplest tree-dressed macroscopic trial changes by order one in this norm under one spatial Wilson draw. This is not the actual matter- and Gauss-weighted thermal norm of the bridge and is not a no-go for other covariant smearings or the tuned interacting theory.
