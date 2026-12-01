# Complete onsite screening quotient and the sharp residual electric cost

Use original SU(2) canonical \(X_j=K_j^{1/2}A_jK_j^{1/2}\) with \(A=vF_m\), real signed near-pole cap, and the static spin-\(j\) carrier at one site \(x\) of the nonsinglet temporal dumbbell (\(j=1,2\)). Sources remain those of the original neutral physical trace outside the charge interval. In what follows all charge spaces use the original endpoint Gauss projection, not the unprojected gauge Hilbert space.

## 1. Exhaust the gauge-independent screening system before charging electric cost

The canonical onsite Fock module \({\cal F}_x=8V_0\oplus12V_1\oplus4V_2\). The local Fock-carrier module is therefore
\[
 \begin{array}{c|ccccc}
 j &\#V_0&\#V_1&\#V_2&\#V_3&\#V_4\\ \hline
 1 & 12&24&16&4&0\\
 2 & 4&16&24&16&4
 \end{array}.
\]
For every output copy of spin \(k\le2\), choose one reference input copy in \({\cal F}_x\) and the equivariant matrix-unit isometry from that copy to the output copy. Extend by zero on the rest, with identity on the spatial links and spectators. The resulting finite system of local intertwiners \(S_\mu:\mathcal H_0\to\mathcal H_j\) obeys
\[
 \sum_\mu S_\mu S_\mu^\dagger=P,\qquad P=\mathbf1_{k\le2}
          \text{ on }{\cal F}_x\otimes V_j^* .
\]
The summands are orthogonal range projections; the same input copy may be used repeatedly. Each component is a fixed local CAR polynomial, genuinely allowed through both Gauss projections by equivariance. This is a *complete* onsite neutralization frame, unlike any particular pure-creation soft checkpoint. The remainder \(Q=I-P\) is independent of gauge links and commutes with \(K_j\). It consists exactly of local total spins \(k=3\) for \(j=1\), and \(k=3,4\) for \(j=2\). All gauge-independent onsite intertwiners into the charged space factor through \(P\). Their finiteness leaves no unaccounted additional onsite threshold.

## 2. Exact optimal electric suppression at fixed residual spin

Resolve the six spatial link spins \(\ell_e\) incident on \(x\) with their independent Peter–Weyl projections. The actual Gauss invariant at \(x\) requires spin \(k\) in their tensor product, hence \(\sum_e\ell_e\ge k\). The electric Casimir is \(\sum_e\ell_e(\ell_e+1)\). Writing \(n_e=2\ell_e\) and minimizing its convex discrete sum under \(\sum n_e\ge2k\) gives
\[
 \begin{array}{c|cc}
 k&\text{minimizing incident labels}&\text{Casimir minimum}\\ \hline
 3 & (\frac12,\frac12,\frac12,\frac12,\frac12,\frac12)&9/2\\
 4 & (1,1,\frac12,\frac12,\frac12,\frac12)&7 .
 \end{array}
\]
These are attainable on the actual periodic gauge space, not merely triangle-inequality relaxations: fuse the incident labels to the maximal spin \(k\) at \(x\), close the half-integer legs in pairs through the exterior by disjoint paths with the same spins, and cap the spin-one spokes of the second configuration by onsite triplets at the two neighboring endpoints. For \(N\ge36\) the paths can be chosen through a small box avoiding \(x\), and the unaffected links are spin zero. The local spin-\(k\) Fock-carrier then closes the Gauss invariant. This makes the positive electric cost **sharp only after the complete onsite screening quotient**, consistent with the exact spin-zero kinetic examples before quotienting.

Let \(\lambda_\ell(\beta)\) be a one-link Wilson heat eigenvalue, proportional to \(I_{2\ell+1}(\beta)\) with common proportionality. Define \(\widetilde K_{\star^c}\) to retain the actual spectator convolution and to act on all star labels by the scalar \(\lambda_0^6\). Then
\[
 Q_k K_j Q_k\ \preceq\ \zeta_k(\beta)\,Q_k\widetilde K_{\star^c}Q_k,\quad
 \zeta_3=(\lambda_{1/2}/\lambda_0)^6,\quad
 \zeta_4=(\lambda_1/\lambda_0)^2(\lambda_{1/2}/\lambda_0)^4 .
\]
Indeed \(I_n(\beta)\) decreases in nonnegative order and is log concave in integer order. One proof of the latter is that \(I_n\), up to a shared positive factor, is the convolution of a Poisson weight sequence with its reflection. Each Poisson weight with its natural support is log concave; equivalently the \(2\times2\) Toeplitz minors on that support are nonnegative, and the convolution preserves these minors by Cauchy–Binet and limits of finite sums. For fixed sum of \(n_e\), balancing them maximizes the product; reducing any excess sum only helps since heat decreases with spin. The displayed balance is attained in the configurations above. At weak bare coupling \(\zeta_3=\exp[-9/\beta+O(\beta^{-2})]\), \(\zeta_4=\exp[-14/\beta+O(\beta^{-2})]\), from the standard fixed-order Bessel expansion. In particular the **strict** residual heat suppression tends to one; it is not an \(N\)-independent numerical contraction on its own.

## 3. Structural quotient step for the actual common sea

The canonical \(X_j\) does not preserve \(P,Q\); common spatial action and local Fock mixing are fully retained. Write \(X_{PQ}=PX_jQ\) etc. Positivity of \(X_j\) gives the exact factorization
\(X_{PQ}=X_{PP}^{1/2}V X_{QQ}^{1/2}\) with \(\|V\|\le1\) on the supported subspaces (from the positive two-by-two block form). Therefore, for real \(z>\|X_{QQ}\|\), the exact screened resolvent is
\[
 P(z-X_j)^{-1}P =
 [\,z-X_{PP}-X_{PQ}(z-X_{QQ})^{-1}X_{QP}\,]^{-1}
\]
whenever the displayed resolvents exist, and \(0\preceq\) its residual self-energy \(\preceq \frac{\|X_{QQ}\|}{z-\|X_{QQ}\|}X_{PP}\). This resums every crossed return to the complete screened subspace and uses the very same \(F_m\); it does not discard a complement history. It also identifies the needed **physical** normalization of the residual gap. The electric result gives only \(\|X_{QQ}\|\le\max_{k\in Q}\zeta_k\ \|\widetilde X\|\), where \(\widetilde X=\widetilde K_{\star^c}^{1/2}A\widetilde K_{\star^c}^{1/2}\) is the auxiliary star-kinetic-removed sandwich of the *same* \(A\): precisely \(X_{QQ}=D\widetilde X D\) for \(D=Q(K_\star/\lambda_0^6)^{1/2}\). This is not a form inequality relative to neutral \(\|X_0\|\), a current-conditioned thermal energy, or the full Wronskian. In fact \(\widetilde X\) is not asserted trace class, because the star modes have lost their smoothing. Since \(A\) may mix \(k\), one must first combine the \(Q_3,Q_4\) pieces on the supported \(Q\) space, not insert heat diagonalization through \(A\). Vanishing of the sea sign in positive canonical traces is never inferred for a fixed seam gauge field. A uniform normalized bound on \(X_{QQ}\) (or its actual marked charge descendants) is the quantitative requirement to use the resolvent in the target trajectory.

There is a separate obstruction to extending this frame by **every** gauge electric intertwiner that preserves each star spin \(\ell_e\). On a fixed star label whose local neutral space is nonzero, normalized based electric generators and representation matrix units can be useful kinetic-commuting maps. But the charged space admits a label with a single nonzero spoke of spin \(2+j\) and all other spokes zero, using onsite Fock spin two at \(x\). The local neutral Gauss space at that star label is zero. The charged label is globally realizable: at its neighboring vertex use a spin-two Fock occupation to absorb two units and continue an outgoing spin-\(j\) edge, capped at another vertex by a spin-\(j\) Fock state. This is a usual finite spin network, with all three original Gauss constraints satisfied. Hence a complete kinetic-commuting screen system cannot be obtained merely by adjoining based generators on fixed star labels. To reach these actual unmatched labels requires a link-spin-changing network or a source-specific estimate of their weight. Unrestricted local charge dressing of that kind already has unbounded one-step relative form (the plaquette high-spin obstruction). This explains why the sharp residual electric cost alone does not close the nonsinglet tail at the original current scale.

## 4. Exact Schatten threshold for all crossed histories, without a factor per crossing

For the unmarked propagation inside the original charged interval there is a source-independent summation inequality:
\[
 \|X_j\|_{\mathfrak S_N}
 \le \|X_{PP}\|_{\mathfrak S_N}+\|X_{QQ}\|_{\mathfrak S_N}.
\]
Indeed \(X_j=X_j^{1/2}P X_j^{1/2}+X_j^{1/2}Q X_j^{1/2}\). Each positive summand has the same nonzero spectrum as the corresponding compression, so Schatten triangle applies directly. This handles all \(P\leftrightarrow Q\) transitions in the true \(X_j^r\), with no combinatorial enlargement like \(2^r\) and no source-dependent change of transfer. The complete CAR frame gives a finite volume-independent control of the first compression in terms of the neutral thermal denominator: stack the finite local maps to a row \(\mathbb S\) with \(\mathbb S\mathbb S^*=P\). The proof of the one-step CAR relative bound applies to the finite stack, giving \(\mathbb S^* X_j\mathbb S\preceq C_{\mathrm{fr}} (I_d\otimes X_0)\), \(d\) the frame size. Its nonzero spectrum equals that of \(X_{PP}\), so \(\|X_{PP}\|_{\mathfrak S_N}/Z_0^{1/N}\le C_{\mathrm{fr}} d^{1/N}\). No favorable numerical value for \(C_{\mathrm{fr}}\) is inferred; unlike the single pure-creation path, the complete frame includes both creation and annihilation matrix units.

In particular, put \(a_N=\|X_{PP}\|_{\mathfrak S_N}/Z_0^{1/N}\) and \(b_N=\|X_{QQ}\|_{\mathfrak S_N}/Z_0^{1/N}\). If the actual same-sea estimates paid \(a_N+b_N\le (4+m)^2(1-\varepsilon)\) at pole scale, the exact charged-interval Schatten comparison would bound the complete nonsinglet rooted temporal dumbbell weight by \((1-\varepsilon)^r\), times the original bounded exterior source factors and fixed spatial prefactor. This criterion concerns **thermal vacuum** normalization; source-specific current-relative bounds and contact crossings are not consequences. The remaining quantitative invoice is specifically the full \(Q\)-sector Schatten norm at its actual neutral thermal denominator, not the original unrestricted charged/free ratio; hard electric suppression at fixed link spins or an unweighted \(K\) bound cannot alone pay it.

### Sharper same-sea contraction for the pure-creation part of the frame

One can improve the previous \(\alpha^{-j}\) bound on the actual pure-creation checkpoint to \(2^{-j}\) before applying any thermal trace. In the original canonical \(b\), the onsite block is \((4+m)I\) and its link row consists of the six distinct neighbor blocks of norm \(1/2\), all proportional to unitary adjoint transports. Hence \(\|b_{x,\bar x}\|^2=3/2\). The principal complement has \(b_{\bar x,\bar x}\succeq(1+m)I\) throughout the compact bare cap. Its ordinary positive Schur complement gives
\[
 (b^{-1})_{xx}\ \preceq\
 \left(4+m-\frac{3}{2(1+m)}\right)^{-1}I\ \preceq\ \frac12 I .
\]
Every one-particle test in the pure creation \(S_j^+\) is supported at \(x\), so \(\|b^{-1/2}u\|\le 2^{-1/2}\|u\|\) for these tests even though their image is nonlocal. The same finite nuclear norm of the spin-two tensor applies to the transformed test vectors. Thus \((S_j^+)^*X_j S_j^+\preceq2^{-j}X_0\) on the **actual positive common sea**, without an auxiliary link cut. This improves the already summable pure-creation component but does not apply to its annihilation-complement frame or the high-spin quotient.
