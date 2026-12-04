# Native separated AP odd norm with spatially inhomogeneous seam layers

Start from a reference history in AP_NATIVE_REFLECTED_TIME_DEPENDENT_ODD: even cutoff, \(|m|=|\mu|/N,\ |\mu|\le1\), genuine time-dependent homogeneous small adjoint spatial links, identity temporal links and gauge seam, AP fermion seam, and exact time reflection of the first half. Keep the same canonical onsite cubic source and its reflected adjoint at the original physical clocks. Denote its exact fixed-history bound by \(r_0\ge216e^{-1296}N^{-9}\). Replace any collection of whole spatial-link slices on the first half away from the source splitting factors, then reflect the modified half. Every replacement is an actual \(SU(2)\) Wilson link field, not a perturbed effective transfer. At distance \(d\) from the *outer end* of its subproduct (the end opposite the source), set
\[
 D_t=\sum_{\text{spatial bonds }e}\|\operatorname{Ad}U'_e(t)-\operatorname{Ad}U_e(t)\|,\qquad
 W=\sum_t 16384^{d(t)}D_t .
\]
Distances are counted in transfer factors. A different placement of the split can equivalently leave its half-factors unchanged. Then for the actual reflected pair and its *own* AP partition,
\[
 r\ \ge\ 216 e^{-1296-221184W}N^{-9}.
\]
This extends the time-dependent class to spatially inhomogeneous, arbitrarily strong local defects at its first and last full slices, and beyond them with the stated weighted budget. For instance one may replace any fixed number of links on either terminal slice by arbitrary noncommuting rotations, or order \(N\) of them by distinct rotations of size \(O(N^{-1})\). The former covers actual fixed large local plaquette excursions without a perturbative expansion, though the resulting rigorous constant is very small.

## One-body to relative Fock condition number

Let \(F\) be the actual positive slice Fock density and \(S(F)\) its canonical Nambu conjugation. This conjugation respects multiplication and adjoints in the doubled coefficient Hilbert space (using the transposed coefficient convention gives the same singular-value bound). This follows by acting on the CAR generators and, for adjoints, taking the adjoint of \(F\gamma F^{-1}\); the CAR bilinear preservation converts the inverse transpose to the Majorana real conjugate. The scalar vacuum factor maps to identity and is immaterial. For an invertible Gaussian \(A\), its positive polar square \(A^\dagger A\) is Gaussian with one-body conjugation \(Q^\dagger Q\), \(Q=S(A)\). Diagonalize its quadratic Hermitian logarithm into independent fermion occupations. Its signed one-body log eigenvalues are pairs \(\pm2\log\sigma_j(Q)\) with \(\sigma_j(Q)\ge1\). The logarithm of the Fock condition number of \(A^\dagger A\) is the sum of those positive log eigenvalues, by maximizing and minimizing over all occupations. Taking its square root gives
\[
 \log\kappa(A)=\sum_j\log\sigma_j(Q)\le\sum_i(\sigma_i(Q)-1)_+\le\|Q-I\|_1.
\]
The last inequality is singular-value trace-norm perturbation (and is valid without \(Q\) normal). Thus the *relative* multiplier is controlled by single-particle trace norm, rather than by the condition numbers of two extensive Fock densities.

## Exact native link sensitivity and placement

Use the pinned canonical factorization \(S=L^\dagger B L\), \(L=\left(\begin{smallmatrix}I&0\\P&I\end{smallmatrix}\right)\), \(B=\operatorname{diag}(b,(b^{-1})^T)\), from AP_NATIVE_WIENER_FROZEN_ORBIT_ODD_BAND. For any spatial \(SU(2)\) links in this mass window the directional covariant shifts are unitary. Hence \(I/2\preceq b\preceq8I\), \(\|P\|\le3\), \(\|L^{\pm1}\|\le4\), \(\|S^{\pm1}\|\le128\). An individual link difference in a directional shift is supported in one site block with spin-color dimension six, so \(\|\Delta T_i\|_1\le6\sum_{e\parallel i}\|\Delta\operatorname{Ad}U_e\|\). The adjoint shifts have the same trace norm differences. The one-half factors in \(b\) and \(P\) then give \(\|\Delta b\|_1,\|\Delta P\|_1\le6D_t\). The inverse identity gives \(\|\Delta b^{-1}\|_1\le24D_t\); the transpose is isometric. Telescoping all three factors yields
\[
 \|\Delta S\|_1\le 2(4\cdot8\cdot6)D_t+16(6+24)D_t=864D_t .
\]
For \(G=F'F^{-1}\), \(\|S(G)-I\|_1\le128\cdot864D_t=110592D_t\). For a left relative multiplier on an ordered product \(P\), write \(P'P^{-1}\) as the ordered product over replacements of conjugates \(H G H^{-1}\), where \(H\) is the actual outer suffix after that factor, listing conjugates from innermost replacement to outermost replacement in written left-to-right multiplication. This is telescoping, not a simultaneous diagonalization. Its one-body condition number is \(\kappa(S(H))\le16384^d\). The relative bound therefore scales as \(110592\,16384^dD_t\), and submultiplicativity sums the weighted defect budget. Taking adjoints, since the elementary full factors are positive, gives the identical bound on a right relative multiplier at the other end.

## Original AP denominator

Write the reference marked and unmarked halves as \(X=M_2 U M_1\), \(Y=M_2M_1\). The two actual relative multipliers \(A=M'_2 M_2^{-1}\), \(B=M_1^{-1}M'_1\) transform both to \(AXB,AYB\), respectively. The spatial gauge and temporal transition scalar factors at the changed links are common to the two actual norms and cancel in their ratio. The exact reflected AP gluing is unchanged, so
\[
 \frac{\|AXB\|_{\rm HS}^2}{\|AYB\|_{\rm HS}^2}
 \ge\frac{\|X\|_{\rm HS}^2}{\|Y\|_{\rm HS}^2(\kappa(A)\kappa(B))^2}.
\]
The combined exponents from the relative estimate above give the claim. Any scalar normalization differences in \(A,B\) cancel exactly. In particular, the proof does not transport a lower bound via an absolute approximation in Hilbert–Schmidt norm, which would need an error \(o(N^{-9/2})\). It uses the same original onsite operator, both physical half-arcs, and no frozen reference denominator in the ratio.

This is an actual fixed-history statement before integrating inequivalent halves. It is not a sector probability, a Gauss-integrated odd norm, or an interacting tuned mass result. The exponentially weighted distance is a genuine restriction of the current estimate; it supplies no control for extensive perturbations at physical distance from the end. The algebra checker passed 1,376 exact checks and verifies exact ordered telescoping, trace-bound constants, and relative two-sided norm transfer on noncommuting rational fixtures; no numerical Wilson integration is asserted.
