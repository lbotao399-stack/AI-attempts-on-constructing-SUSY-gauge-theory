# X3: typical covariant Rayleigh obstruction under the original absolute source law

Keep the original AP overlap absolute law, Wilson/collar and saturated odd source of the 09:12 and 09:42 notes. Put \(V=N^4,\ \beta=4\log N\). This is an obstruction to the proposed *nearest-link covariant softness* of the actual propagated reader, not a lower spectral bound on the overlap Dirac operator or its contacted Schur complement.

## 1. Two magnetic clovers cost no more than the native gradient

For a based leaf plaquette \(P=a+b\in SU(2)\), with imaginary \(b\), its adjoint rotor satisfies the exact identity
\[
 \|(\operatorname{Ad}_P-I)z\|^2=4\|b\times z\|^2 .
\]
For real \(z\), split into components parallel and perpendicular to \(b\); the perpendicular chord of the rotation by twice the quaternion angle has length \(2|b|\). Extend to complex colors/spectators by summing real and imaginary parts. Let the oriented leaf be a path \(x_0=x,\ldots,x_4=x\), and let \(T_k\) be its unitary step. The product \(T_3T_2T_1T_0\) is the based rotor (or its inverse if the transport convention reverses the stated plaquette, without changing the norm). The AP factors cancel on each elementary closed leaf, even when the leaf crosses the seam. Telescoping gives
\[
 \|(\operatorname{Ad}_P-I)J(x)\|^2
 \le4\sum_{k=0}^3\|J(x_{k+1})-T_kJ(x_k)\|^2 .
\]
Indeed the difference from transporting \(J(x)\) around the path is the sum of the four errors transported to the endpoint, and unitarity preserves each norm. The same error on a reverse link equals the forward one. Each literal magnetic clover \(C_{1j}\), \(j=2,3\), is a fixed bounded linear combination of four *based* imaginary leaves at its site. Apply Cauchy across the four weights, then count bounded edge incidence over all roots and orientations. Thus for every field and every reader,
\[
 F_U(J):=\sum_{x,j=2,3}\|C_{1j}(x)\times J(x)\|^2
 \le C_{\rm geo}\,Q_U(J),
\]
with \(Q_U(J)\) the original nearest-link covariant lattice energy including the AP seam, and \(C_{\rm geo}\) cutoff independent.

## 2. Small second singular value tube without an upper-norm cutoff

Write \(M(x)=(u,v)=(\sqrt\beta\,C_{12},\sqrt\beta\,C_{13})\). In the genuine axial comparison of 09:12, subject to the existing chronological conditioning on a transversely nonadjacent target grid, \(u,v\) are independent translated rescaled thermal coordinates, with a uniformly bounded two-dimensional marginal onto every plane on their inner branches. Either discarded heat tail costs \(Ce^{-c\beta}\). For \(|u|\ge |v|\) and \(u\ne0\), the singular-value identity and \(\sigma_1^2\le |u|^2+|v|^2\) imply
\[
 \operatorname{dist}(v,\mathbb R u)
 =\frac{|u\times v|}{|u|}
 =\frac{\sigma_1\sigma_2}{|u|}
 \le\sqrt2\,\sigma_2.
\]
The opposite length ordering exchanges \(u,v\). Conditioning on the longer vector is not needed: bound the probability of each rank event by discarding its length condition *after* using the deterministic implication, and then condition on that column only. The zero columns have zero inner-branch continuous marginal probability. This gives a uniform conditional bound \(p_\kappa\le C\kappa^2+Ce^{-c\beta}\) for \(\sigma_2(M)\le\kappa\), independent even of arbitrarily large adapted offsets. Unlike a determinant threshold, this directly tests the smaller singular value without a trace upper bound.

Fix \(0<a<1\), put \(\kappa_N=N^{-a}\), so \(p_{\kappa_N}\le N^{-\gamma}\) for a fixed \(\gamma>0\) and large \(N\). Seven-color the transverse slices just as at 09:42 and remove the fixed number of axial boundary slices, \(O(N^3)\) sites. For a specified set of same-color indices, the causal argument gives probability at most \(N^{-\gamma |S|}\) that all fail (condition backwards over chronological slices; each probability bound is uniform in the past). A union bound over all subsets in each color, with at most \(7\cdot 2^V\) choices, and the original law comparison \(d\mu_{\rm abs}/d\nu\le e^{CV}\) show that the failure set \(B\), including the omitted boundary, satisfies
\[
 |B|\le A V/\log N
\]
except with \(\mu_{\rm abs}\)-probability \(e^{-c'V}\), by taking fixed \(A\) large. No per-field original independence or comparison of reader-weighted rare events is being assumed.

## 3. Combine with the genuine four-dimensional observation inequality

On \(G=B^c\) the least eigenvalue of the magnetic commutator sum is exactly \(\sigma_2(M)^2/\beta\) (third singular value zero), hence \(F_U(J)\ge N^{-2a}\|\mathbf1_G J\|^2/\beta\). Apply the periodic scalar norm diamagnetism and four-dimensional Sobolev estimate of 09:42 to the actual failure set:
\[
 \|\mathbf1_B J\|^2
 \le C_S\sqrt{A/\log N}\big(\|J\|^2+N^2Q_U(J)\big).
\]
These are uniform pathwise inequalities for all readers chosen after seeing the full field. If \(Q_U(J)\) exceeds \(c_0\sqrt{\log N}\,\|J\|^2/N^2\) there is nothing to prove. Otherwise choose fixed \(c_0>0\) sufficiently small depending on \(C_S\sqrt A\); for large \(N\) the displayed bad mass is at most half the total. Then section 1 gives
\[
 Q_U(J)\ge \frac{N^{-2a}}{2C_{\rm geo}\beta}\|J\|^2,
\]
strictly larger than the supposed upper branch for all sufficiently large \(N\), because \(a<1\). Therefore on a single original absolute-source event of probability \(\ge1-e^{-c'V}\),
\[
 \boxed{\quad \nabla_U^*\nabla_U\succeq c_0\sqrt{\log N}\,N^{-2} I\quad}
\]
on the full adjoint-color nearest-link site-reader space, with genuine AP seam or periodic unitary transport. A nonzero physically propagated \(J(U)\) on this event cannot satisfy the proposed \(O(N^{-2})\) Rayleigh bound with uniform constant. Even allowing an arbitrary soft part does not reinstate that step: below any fixed \(K/N^2\) the relevant spectral projector is zero for large \(N\).

The result does not exclude physical overlap low modes: the Dirac/Schur operator is not this positive covariant Laplacian, and spin-curvature terms can contribute at the thermal scale. It also does not control the measure weighted again by \(\|J\|^2\), the signed odd phase, physical mass or score. It changes the next step: exploit a genuinely Dirac-adapted energy or a blocked positive source control rather than demand impossible fine nearest-link covariant softness.
