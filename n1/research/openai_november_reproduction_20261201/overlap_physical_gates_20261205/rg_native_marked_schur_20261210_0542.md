# Native distributed Schur return and low-mode mark conditioning

For a genuine thermal angular edit with velocity bounded uniformly per link, let \(\mathcal L\) be the distinct edited links and \(\chi(x)=\sum_{\ell\in\mathcal L}e^{-c\,d(x,\ell)}\) (scalar in site-spin-color). \(\|\chi\|\le C\) even for distributed support since the link multiplicity per cell is bounded. For the exact Hermitian overlap pencil continued complex analytically, \(E(z)=A(z)-A(0)\) obeys the stronger factorization
\[
 E(z)=\chi^{1/2}\big[zB_1+z^2 B_2(z)\big]\chi^{1/2},\qquad
 \|B_1\|+\sup_{|z|\le c_0}\|B_2(z)\|\le C ,
\]
independent of k,V. Indeed the holomorphic Wilson endpoint resolvent identity gives the block kernel bound \(C|z|\sum_\ell e^{-c(d(x,\ell)+d(y,\ell))}\) for the exact sign difference. Both Wilson resolvents have uniform fixed-scale off-diagonal exponential bounds even at complex z, since the original Wilson pencil has a fixed gap, the two Riesz contours are fixed, and the perturbation is finite range with operator norm \(O(|z|)\). After division by \(\sqrt{\chi(x)\chi(y)}\), write the majorizing kernel as \(F F^\ast\) with \(F_{x,\ell}=e^{-cd(x,\ell)}/\sqrt{\chi(x)}\). Its row sums are \(\sqrt{\chi(x)}\le C\) and column sums are bounded by \(\sum_x e^{-cd(x,\ell)/2}\le C\); apply Schur. The second derivative estimate follows by analytic Cauchy on a fixed slightly larger parameter disk. This is the actual operator, without a truncated overlap, frozen internal Wilson factors, or change of measure.

Let \(P\) be the spectral low block of the true \(A(0)\), \(Q=I-P\) with hard gap u, and write \(M=P\chi P\). On the nonempty mark \(\chi>0\) and \(M\) is positive definite at finite volume. Define \(F_P=\chi^{1/2}P M^{-1/2}\), an exact isometry. Then with the exact Schur \(S(z)\) above the fixed hard floor,
\[
 M^{-1/2}S(z)M^{-1/2}
 =M^{-1/2}S(0)M^{-1/2}+zJ+O(|z|^2/u),
 \qquad J=F_P^\ast B_1 F_P.
\]
The genuine hard return factors as \(M^{1/2}F_P^\ast [zB_1+z^2B_2]\chi^{1/2}QH(z)^{-1}Q\chi^{1/2}[zB_1+z^2B_2]F_P M^{1/2}\), giving the bound with **no** inverse \(\min M\), no k, and no factor r in the operator remainder. Consequently if \(\sigma_{\min}(J)\ge j\), \(0<\rho\le c u j\), and \(\|M^{-1/2}S(0)M^{-1/2}\|\le\rho j/4\), the exact determinant on \(|z|=\rho\) has modulus at least \(\det M\,(\rho j/2)^r\). This uses an actual operator comparative bound and only costs \(O(r)\) from the factor 2, unlike a nuclear remainder criterion requiring its trace below one. For an exact zero baseline the second condition is automatic; for a near-zero baseline it is a real weighted condition, not supplied by the unweighted soft count.

One log supplier **is** fully proved for true native projected modes. For any rank-r projector \(P=\Psi\Psi^\dagger\) on the 12V site-spin-adjoint space, Cauchy–Binet gives a set I of r actual site-spin-color rows with \(|\det\Psi_I|^2\ge1/\binom{12V}{r}\). Choose one edited link incident to each distinct site in I (total at most r), absorbing a fixed e^-c factor if endpoints in the link metric are not distance zero. Then \(P\chi P\ge c P1_I P\) on P and
\[
  -\log\det M\le r\log(1/c)+\log\binom{12V}{r}
  \le C r[1+\log(12V/r)].
\]
This is invariant under changing the basis inside P, is deterministic on the actual spectral subspace, and is \(O(V(\log\beta)^2/\beta)=o(V)\) at the native shell count from the positive-regulator partition comparison when \(r=O(V\log\beta/\beta)\). It does not give a useful individual lower singular value of M. Nor is a field-adapted selection of links equivalent to a fixed native Haar fiber. The link-set index can be partitioned into at most \(\sum_{k\le r}\binom{4V}{k}=e^{o(V)}\) cells at that r; this only gives a subextensive selection entropy, not transversality, baseline, or conditional interval prevalence. 
There is also a deterministic conditioning statement without falsely claiming a uniform minimum eigenvalue. Since \(0<M\preceq C_0 I\) and \(\log\det(C_0 M^{-1})\le C r[1+\log(12V/r)]\), the number of eigenvalues \(M<C_0 e^{-L}\) is at most
\[
  C\,r[1+\log(12V/r)]/L.
\]
For \(L=\beta^\delta\), \(0<\delta<1\), and \(r=O(V\log\beta/\beta)\), the discarded conditioning rank is \(O(V(1+\log\beta)^2/\beta^{1+\delta})=o(V/\beta)\). On the remaining mark spectral subspace the **compressed** normalized baseline has norm at most \(C_0^{-1} e^{\beta^\delta}\|P A(0)P\|\). This is negligible if the selected low band is ultrasoft, \(\|P A(0)P\|\le e^{-\beta^\gamma}\) with \(\gamma>\delta\). This last estimate is only on the good mark compression. The bad mark subspace can couple to it and may contain arbitrarily small physical singular values; a bound on its dimension alone does not bound its determinant loss. In particular no usable full determinant follows by replacing this bad subspace with zero or forgetting the Schur coupling.

Main open target: actual normalized slope \(J\) and weighted baseline on enough original q* fibers (or a genuine multiband argument). No pressure or score claim.