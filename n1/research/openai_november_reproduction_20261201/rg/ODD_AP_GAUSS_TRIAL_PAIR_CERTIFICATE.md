# Gauss-preserving trial pair for the native odd bin weight

Fix a rooted spatial spanning tree. Parallel transports from every site to the root identify its adjoint color with root color. On a globally singlet free fermion vector \(\xi\), the tree-dependent color rotation \(\Gamma(R_{\rm tree}(U))\xi\) transforms equivariantly under local gauge transformations: the residual common root rotation acts trivially. Multiplying by a gauge-invariant scalar gauge wavefunction \(\phi(U)\) with \(L^2\) norm one gives an isometric embedding into the local Gauss space. The uniform onsite triple determinant intertwines exactly with this embedding, since each adjoint rotation has determinant one. A fixed tree need not be translation equivariant; certify the effect of momentum projection rather than assuming it is isometric. The electric derivatives of the tree dressing and the gauge-covariant hopping error remain in the actual native energy residual.

For a direct lower test of [the random-bin odd weight](ODD_AP_RANDOM_BIN_NATIVE_GAP_READS.md), let \(\psi,\eta\) be unit physical even/odd vectors at the same spatial momentum. Let \(P,Q\) be their native parity/momentum spectral projectors to one common energy interval \(I\) of diameter at most \(\Delta/2\), with upper edge \(E_+\). If \(|\langle\eta,O\psi\rangle|\ge a\), \(\|O\|\le1\) and the sum of projection leakage norms is at most \(\epsilon<a\), then
\[
L_\Delta\ge\frac12\,\frac{e^{-NE_+}}{Z_N}(a-\epsilon)^2.
\]
The factor \(1/2\) is the triangular random-bin weight on any pair in that interval. Bound the native marked Hilbert–Schmidt block below by its projected matrix entry between these vectors; every retained entering state has Gibbs weight at least the displayed factor. For a trial vector with a chosen energy center inside \(I\), its leakage is at most its native energy residual norm divided by the distance to the complement of \(I\).

The free three-fermion estimate would suggest a projected entry scale of order \(\Delta^3\) for a suitable normalized packet. To transfer it by this route requires errors \(o(\Delta^3)\), not merely \(o(1)\), and a native Gibbs weight lower bound or an orthogonally aggregated family of entries. A gauge embedding ensures Gauss law and source intertwining but does not establish either energy residual or thermal weight.

The canonical electric Laplacian exposes the cost of the tree dressing explicitly. For real \(\phi\), vary one tree link \(e\) by the three invariant directions. In the dressed coordinates the variation rotates the whole descendant subtree \(S_e\), up to an orthogonal rotation of the three generator axes. Thus the tree contribution to the quadratic form is
\[
\sum_a\|\nabla_{e,a}(\phi\,\Gamma(R_{\rm tree})\xi)\|^2
=\|\xi\|^2\sum_a\|\nabla_{e,a}\phi\|^2+
\|\phi\|^2\langle\xi,\sum_a (Q_{S_e}^a)^2\xi\rangle,
\]
with norms integrated in link Haar and \(Q_{S_e}\) the subtree color charge. The cross term has zero real part because the rotation derivative is skew-adjoint. Nontree links have no charge term in this dressing. Global singlet removes only the charge of the whole tree. This computes the canonical Laplacian cost; applying it to an actual Wilson transfer Hamiltonian needs its corresponding energy-form comparison.
