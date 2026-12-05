# A native Kramers-pair diagnostic for the quenched mass-contact pole

This turns the conditional simple-zero warning in RG_NATIVE_FLOWED_CHART_COMPLEMENT into a diagnostic on the original AP Wilson–Majorana operator. No example of such a zero in the unrestricted physical law is asserted. Use \(Q=\gamma_5D\) in the real adjoint original charge convention of WILSON_REPAIRED_DEFECT_PFAFFIAN_INERTIA. Then \(Q\) is Hermitian and commutes with the fixed antiunitary \(J\), \(J^2=-1\). Real scalar on-site mass sources at the two physical marked sites \(x,y\) have Hermitian insertions \(A_x=\gamma_5P_x\), \(A_y=\gamma_5P_y\), also \(J\)-even, with \(P_x,P_y\) the unmodified site projections.

At a real configuration where a single complex two-dimensional Kramers pair has a zero, and the rest of \(Q\) has a separated gap in a sufficiently small neighborhood, let \(\lambda\) be the branch eigenvalue of this pair and \(\Pi\) its exact rank-two spectral projector. A rank-two gapped Kramers block stays scalar in its moving \(J\)-invariant subspace and \(\lambda,\Pi\) are smooth in the real parameters. At every point in this neighborhood the native local eigenvalue derivative is
\[
 \chi_x=\partial_{m_x}\lambda=\tfrac12\operatorname{Tr}(\Pi A_x),\qquad
 \Pi A_x\Pi=\chi_x\Pi.
\]
The second identity follows because a \(J\)-even Hermitian endomorphism of a single pair is scalar (an eigenvector and its orthogonal \(J\) partner have the same eigenvalue). The derivative follows by differentiating the restricted trace or the eigen-equation. These are local chiral densities of the actual kernel pair, not an unsigned count of near modes. The sign is immaterial for integrability, but must be kept for any signed cancellation.

The oriented original Pfaffian is \(p=\lambda q\) with smooth nonzero real \(q\), by the same Kramers factorization used for Pfaffian orientation. Let \(R\) be the gapped complementary inverse of \(Q\), so \(Q^{-1}=\Pi/\lambda+R\). The actual quenched separated mass reader, in its trace convention, is
\[
 H_{xy}=\tfrac12\operatorname{Tr}(Q^{-1} A_x Q^{-1} A_y)
       =\frac{\chi_x\chi_y}{\lambda^2}+O(|\lambda|^{-1}+1).
\]
This is also \(\tfrac12\operatorname{Tr}[D^{-1}P_xD^{-1}P_y]\) by the original \(\gamma_5\) multiplication. The double pole coefficient uses the exact same pair and both physical insertions.

At a regular zero hypersurface \(\nabla_U\lambda\ne0\) in an interior real gauge coordinate chart, write \(\lambda\) as a local normal coordinate. The original Wilson density and Haar volume are smooth positive there. If \(\chi_x\chi_y\ne0\) anywhere on the zero patch, a smaller patch has a nonzero constant-sign residue, and the contribution of each sufficiently small dyadic collar to \(\int |p H_{xy}|\,dW\) has a uniform strictly positive lower bound (at that fixed cutoff). This follows from \(|p|\,|H_{xy}|=|q\chi_x\chi_y|/|\lambda|+O(1)\). Exponential smallness of a nonzero distant density at finite \(N\) does not give absolute integrability. Conversely, if the product is identically zero on the whole local zero hypersurface, it is \(\lambda\) times a smooth bounded function on a smaller compact chart by the integral form of Hadamard's lemma. The \(|p|\)-weighted quenched absolute reader is then locally bounded. Pointwise cancellation at an isolated field is not this divisibility condition.

No pole occurs in the original **undivided** separated source coefficient:
\[
 p_{xy}
 = p\left[
       \left(\tfrac12\operatorname{Tr}Q^{-1}A_x\right)
       \left(\tfrac12\operatorname{Tr}Q^{-1}A_y\right)
             -H_{xy}
     \right].
\]
The two equal double poles cancel exactly; the left side is the original bordered Pfaffian polynomial. Consequently the marked connected ensemble can keep its genuine covariance term or evaluate the polynomial numerator and normalized disconnected subtraction. It cannot use a quenched complement Hölder bound merely because this polynomial is regular. An integrable gap or a proven local density cancellation would separately justify a quenched grouping.

This diagnosis applies on the actual gauge/fermion chart if the simple pair and transversality assumptions are established. It neither posits physical zeros nor assumes a universal \(|p|\)-law on borrowed gauge samples. The 2,480 exact checks use a finite real Kramers-symmetric subclass with rational projectors, two different site projections and skew Pfaffians; the native operator step rests on its original antiunitary symmetry rather than on the fixture.
