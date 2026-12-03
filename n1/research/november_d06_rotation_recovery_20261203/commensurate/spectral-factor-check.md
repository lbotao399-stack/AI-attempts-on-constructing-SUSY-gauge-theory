# From one signed generator estimate to every spin rotation

Assume the finite normalized signed source functional \(T\) exists. Use one compact guard for the entire orbit of a fixed separated physical roster, including its source stencils, lifted AP chart and prescribed spin frames. Write \(\rho\) for the simultaneous action on the test and each dual label. Fix a rotation-uniform test seminorm \(p_r\). Assume the calibrated one-generator defect is at most \(\epsilon p_r(F)\) on this test space, with spatial cubic identities or their actual estimated defects included. All differentiations below act on the test. Smoothness of \(u\mapsto T(\rho_uF)\) holds for finite sums of test values and jets. For a continuum functional it follows from distributional continuity.

On either pure \(G=SU(2)\) factor, let \(S\) be the two extracted rotations about the perpendicular axes \(i+j\) and \(i-j\), together with their inverses. Each element is a fixed word using two tilted letters and spatial lifts. The word estimate is
\[
 \sup_{s\in S,u\in G}|(L_s-I)D_F(u)|\le C_0\epsilon p_r(F),
 \qquad D_F(u)=T(\rho_uF),\quad L_sD(u)=D(su).
\]
Each extracted unit quaternion has algebraic entries. Lean proves that every positive power has nonzero imaginary coefficient. Its cyclic closure is its axis circle, and the two perpendicular circles generate \(SU(2)\). The algebraic spectral gap theorem therefore supplies a gap for this fixed symmetric set. [Bourgain and Gamburd, *A spectral gap theorem in SU(d)*](https://doi.org/10.4171/JEMS/337)

Let \(P\) be the lazy symmetric Markov operator and \(\Pi\) projection to Haar constants, with Haar mass one. Write \(q<1\) for the \(L^2\) operator norm of \(P\) on mean-zero functions. Choose \(N\) such that \(\sqrt2q^{N/2}\le1/2\). Interpolating the \(L^2\) bound \(q^N\) and the \(L^\infty\) bound \(2\) for \(P^N-\Pi\) gives its \(L^4\) bound \(1/2\) by Riesz–Thorin. For \(\Pi f=0\) this implies
\[
 \|f\|_4\le 2\|(I-P^N)f\|_4
 \le 2N\|(I-P)f\|_4
 \le 2N\max_{s\in S}\|(I-L_s)f\|_4 .
\]
The second inequality telescopes powers of the \(L^4\) contraction \(P\).

Choose a fixed left-invariant frame \(X_i\), whose derivatives are along \(u\exp(tX_i)\). They commute with left translations and
\[
 X_iD_F=D_{d\rho(X_i)F},\qquad \Pi X_i D_F=0 .
\]
The last equality follows from right invariance of Haar under \(u\mapsto u\exp(tX_i)\). Apply the preceding \(L^4\) inequality to \(D_F-\Pi D_F\) and \(X_iD_F\). On a fixed compact chart each \(d\rho(X_i)\) contains the orbital derivative and the actual infinitesimal dual spin action in every slot, so \(p_r(d\rho(X_i)F)\le C_Kp_{r+1}(F)\). This gives
\[
 \|D_F-\Pi D_F\|_{W^{1,4}(G)}\le C\epsilon p_{r+1}(F).
\]
Morrey's inequality on the compact three-manifold \(G\) bounds the sup norm, whence
\[
 \sup_{u\in G}|D_F(u)-D_F(e)|\le 2C'\epsilon p_{r+1}(F).
\]
For \((u,v)\in SU(2)\times SU(2)\), apply the first factor estimate to \(\rho_{(1,v)}F\), then the second factor estimate to \(F\). The two errors add and compact rotation-uniform seminorms control the transformed test with the same single derivative. The constant depends on the gap for these generators, the roster, the guard, and the seminorms. It is independent of the cutoff once the assumed generator bound is.

A direct Hilbert-space variant uses the same \(L^2\) spectral inequality on \(D_F-\Pi D_F\) and its first and second invariant derivatives. Each nonempty invariant derivative has zero Haar mean. The embedding \(H^2(SU(2))\hookrightarrow C^0\) gives \(C\epsilon p_{r+2}(F)\) and the same two-factor argument. Both estimates require an independent bound on the original signed one-generator defect on the common physical trajectory.
