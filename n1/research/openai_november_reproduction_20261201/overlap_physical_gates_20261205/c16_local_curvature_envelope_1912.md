# C16 actual local curvature envelope, without global flattening

This is a supported-vector estimate on the full original overlap operator and a native local event. It does not replace the dressed Schur complement across arbitrary rough exteriors.

Let \(S_\mu\) be the covariant unitary shifts, including AP, \(\Delta_\mu=S_\mu-I\), \(L_U=\frac12\sum_\mu\Delta_\mu^\dagger\Delta_\mu\), and \(W=L_U-I+T\) the Wilson kernel at height one with skew first difference \(T\). Assume the original uniformly bounded, uniformly gapped Wilson support. Let \(\epsilon(z)\) be the maximum adjoint plaquette defect within a fixed finite distance of \(z\). Constants below are independent of volume. For suitable constants \(C,c>0\), set
\(\widetilde\epsilon(x)=\sum_z e^{-c d(x,z)}\epsilon(z)\). Then
\[
 D^\dagger D\succeq c L_U-C\,\operatorname{diag}\widetilde\epsilon.
\]

**Local error calculus.** A finite-range covariant shift commutator, allowing adjoints, has matrix entries bounded by a constant times local plaquette defects, because exchanging successive shifts changes only one plaquette transport. The common AP boundary sign does not change its magnitude. Finite products and sums of such terms with bounded, uniformly exponentially decaying operators have errors of kernel type
\[
 |E(x,y)|\le C\sum_z\epsilon(z)e^{-a[d(x,z)+d(z,y)]}
\]
with a possibly smaller fixed exponent. Such an error is dominated in quadratic form by \(C\,\operatorname{diag}\widetilde\epsilon\), by the weighted Cauchy–Schwarz inequality in the exponentially summable \(y\) and then the \(z\) sum. Its square \(E^\dagger E\) obeys the same bound since all \(\epsilon(z)\) are uniformly bounded and the other exponential tails are summable. This also applies after multiplying on either side by any uniformly exponentially local operator.

**Wilson algebra.** Writing \(L_\mu=\Delta_\mu^\dagger\Delta_\mu/2\), the diagonal-direction cancellation \(L_\mu^2+\sin_\mu^2=2L_\mu\) gives
\[
 W^\dagger W
 =I+\frac12\sum_{\mu<\nu}(\Delta_\mu\Delta_\nu)^\dagger
                     (\Delta_\mu\Delta_\nu)+E .
\]
To check the factor, the cross terms before reordering are \(L_\mu L_\nu+L_\nu L_\mu\); each product is the displayed gradient product divided by four up to commutators. The commutators of \(W^\dagger W\) with \(W\) and with \(\Delta_\mu\) are themselves local errors, either by commuting shifts in the polynomial expressions or by the same cross-term expansion. The operator \(B=I+\frac12\sum(\Delta_\mu\Delta_\nu)^\dagger(\Delta_\mu\Delta_\nu)\) is at least \(I\). Holomorphic resolvent identities on contours separated from the spectra, and uniform exponential resolvent decay for the gapped finite-range endpoints, preserve the error type. Hence \(|W|-\sqrt B\), \([W,F]\), and \([\Delta_\mu,F^{\pm1}]\) are errors for \(F=|W|^{-1/2}\). In particular \(|W|-I\succeq-C\,\operatorname{diag}\widetilde\epsilon\).

For \(D=(I+W|W|^{-1})/2\), grouping the polar and adjoint terms gives \(D^\dagger D=\frac12F(|W|+L_U-I)F+E\). Since \(F\) and \(F^{-1}\) are bounded and local, the error envelope remains valid after this congruence. The identity \(\Delta_\mu u=F^{-1}\Delta_\mu Fu+[\Delta_\mu,F^{-1}]Fu\) then bounds \(\langle Fu,L_U Fu\rangle\) below by \(c\langle u,L_Uu\rangle-C\sum_x\widetilde\epsilon(x)|u(x)|^2\). This proves the estimate; no sup-link closeness to a global gauge reference is needed.

**Actual local payoff.** For vectors supported well inside a ball with raw plaquette defects \(\le\epsilon_*\), the envelope on their support is \(O(\epsilon_*+e^{-cL})\) if the ball has buffer \(L\), regardless of its rough exterior. Actual retained gauge-transported rows in bounded clusters give
\(\|u\|^2\le C_0(\langle u,L_Uu\rangle+\|Q_{\rm ret}u\|^2)\) by telescoping to a retained root on each cluster with true path transports. Hence fixed \(\epsilon_*\) small and \(L\) large give a cutoff-uniform gap of \(D^\dagger D+\alpha Q_{\rm ret}^\dagger Q_{\rm ret}\) on supported vectors even when the adjacent varying rows are omitted. On the physical positive-mass law, the native curvature expectation bound \(CV/\beta\) and torus translation symmetry give \(\Pr[\exists p\in{\cal S}:\epsilon_p>\epsilon_*]\le C|{\cal S}|/(\beta\epsilon_*^2)\) for deterministic \({\cal S}\). In particular a fixed number of prescribed radius-\(O(\log\beta)\) buffered neighborhoods are good with probability \(1-O((\log\beta)^4/\beta)\). The actual global low-space response can still propagate through the rough complement: the supported-vector gap is not the gap of the Schur form obtained by minimizing over that complement.

**All-vector weighted port version.** On the same buffered event take \(J=e^{-a d(\cdot,S)}\), with \(a>0\) fixed sufficiently small and \(S\) the designated star sites. Let \(\zeta=J\theta\), where \(\theta\) is one inside half the interior radius and supported where the supported-vector gap applies. Then \(\|\zeta-J\|_\infty\le Ce^{-cL}\). Exponential locality gives
\(\|[D,J]u\|\le Ca\|Ju\|\), by Schur's estimate for the kernel \(D(x,y)(J(y)-J(x))/J(y)\), whose magnitude is at most \(Ca d(x,y)e^{-(c_0-a)d(x,y)}\). For retained rows the same argument with their bounded support gives \(\|Q_{\rm ret}Ju-J_{\rm coarse}Q_{\rm ret}u\|\le Ca\|Ju\|\), where \(J_{\rm coarse}\) uses the respective row root. Trading \(J\) for \(\zeta\) only costs \(Ce^{-cL}\|u\|\), since both operators are uniformly bounded. Apply the supported-vector gap to \(\zeta u\) and absorb \(Ca\|Ju\|\) to get, for the true \(T_{\rm fix}=D^\dagger D+\alpha Q_{\rm ret}^\dagger Q_{\rm ret}\) (and with any further positive terms),
\[
 \|Ju\|\le C\left(T_{\rm fix}[u]^{1/2}+e^{-cL}\|u\|\right)\quad\text{for all }u .
\]
This limits screening into the rough complement without imposing support restrictions on the test vector. The additive term persists. A radius \(L\asymp\log\beta\) makes it any fixed inverse power of \(\beta\) on the stated high-probability event, but the present shape does not yield \(N^{-p}\) for fixed \(p>0\), or a normalized complete second-layer inverse.
