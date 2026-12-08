# Ward toron aperture: quadratic bound for the genuine hard Pfaffian ratio

Use the literal AP adjoint-overlap operator near the admitted flat Cartan toron where the charged adjoint temporal holonomy cancels the AP phase. The actual low eigenspace \(P_0\) at the toron has complex rank eight and the reference hard complement has gap \(c_0/N\). This note compares the **actual hard-cluster Pfaffian** along a coherent flow on a small toron neighborhood. It is not a comparison for a typical thermal background or for the entire massless Pfaffian, which can vanish.

Let \(U\) be in a sup-link ball of radius \(c/N\) around the toron and let \(T_v\) be the composition of the admissible smooth coherent left multiplications of amplitudes \(v/N\) along the chosen uniform Cartan and charged directions. Keep the total sup aperture sufficiently small on interpolation. The overlapped donor sign is analytic there by its fixed gap, so a residual interpolation \(s\mapsto U_s\) followed by \(T_v\) obeys uniform operator bounds of order \(N^{-1}\) for first derivatives in \(s,v\) and \(N^{-2}\) for second and mixed derivatives. The interpolation \(U_s\) uses the literal short link logs from the toron to \(U\). For complex parameter differentiation, backward link transport is continued by the inverse, not by complex conjugation of the parameter.

Put \(Q_0=1-P_0\), \(B=Q_0 D Q_0|_{Q_0}\), and let the actual low and hard invariant subspaces of the normal real-history \(D\) be given by \(P(U)\) and \(1-P(U)\). Low eigenvalues have modulus \(O(c/N)\). A spectral circle of radius comparable to \(N^{-1}\), and resolvent identity there, give \(\|P(U)-P_0\|\le Cc\). In actual low/hard coordinates write the inclusion of the fixed hard subspace as \(\binom{L}{H}\). Then
\[
 B=H^\dagger D_H H+L^\dagger D_L L,\qquad
 H^\dagger H=I-L^\dagger L,\qquad \operatorname{rank}L\le8 .
\]
In particular \(H\) is invertible with singular values uniformly close to one, only eight of which may differ from one. Since \(\|D_H^{-1}\|\le CN\) and \(\|D_L\|\le Cc/N\),
\[
 \frac{\det B}{\det D_H}=|\det H|^2\det(I+E),
 \qquad \operatorname{rank}E\le8,\quad \|E\|\le Cc^3 .
\]
Thus the log moduli of the two determinants differ by \(O(1)\), not by a volume-sized error. The hard Pf factor is the positive square root of \(|\det D_H|\) in the fixed actual cluster convention.

At the reference the first variation of \(\log|\det B|\) vanishes in the **coherent directions**: for the charged variations, global Cartan conjugation forces the invariant trace linear form to be zero; for a uniform Cartan variation, paired momentum inversion on the charged covariant grids gives zero. Indeed at the resonant toron each charged covariant temporal momentum grid is periodic, and the excluded zero mode is invariant under each coordinate inversion; the free singular symbol is even under those inversions. The neutral spectrum is unchanged under a uniform Cartan variation. We do not assume stationarity of \(\log|\det B|\) in the residual direction.

By the four-dimensional free momentum count, the first and second inverse Schatten sums for the reference hard subspace are \(O(N^4)\). The fixed compression satisfies the same bounds along these interpolations by Weyl's singular-value inequality and the \(O(c/N)\) perturbation against the reference hard gap. The determinant Hessian identity thus implies
\[
 |\partial_s\partial_v\log|\det B||+
 |\partial_v^2\log|\det B||
 \le C N^{-2}\big(\|B^{-1}\|_1+\|B^{-1}\|_{\rm HS}^2\big)
 \le C N^2
\]
for each unit coherent parameter direction. Integrate the mixed derivative from \((0,0)\) to the given residual point and the second derivative along its coherent ray. Then compare \(B\) to \(D_H\) at the two endpoints by the rank-eight identity. Uniformly throughout the prescribed smaller aperture the actual hard log Pf ratio is \(O(N^2)\), improving the direct Weyl-only \(O(N^3)\) ratio cost. This controls a **relative hard weight on the same coherent orbit**, never replacing the original hard factor by the fixed compression in the squared physical mark.

For Haar-preserving coherent flow averaging this still leaves an \(e^{C N^2}\) loss on the toron chart. The original signed Ward current at the prescribed cutoff, the massless normalized prevalence and the score gate are not established by this comparison.
