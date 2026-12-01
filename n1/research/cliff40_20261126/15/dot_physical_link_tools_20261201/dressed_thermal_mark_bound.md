# Exact thermal bounds for the two coherent channels of local Wilson currents

Retain the complete canonical Wilson–Majorana Fock multiplier \(F=e^R M e^{R^\dagger}\), \(M=\det(b)\Gamma(b^{-1})\), \(R=-c^TA_{\rm can}c/2\), \(A=vF\) and kinetic-centered transfer \(X=K^{1/2}AK^{1/2}\). Every denominator below is the original signed thermal partition \(Z_N=\operatorname{Tr}_{\rm phys}X^N\). The following is an absolute separated-current bound. It does not divide by \(c_2(t)\) or estimate a complete Ward contact or signed difference.

## 1. Full-Fock coherent slots

With \(L=e^RM^{1/2}\), \(LL^\dagger=F\), and polar decomposition gives
\[
 \|F^{-1/2} H F^{1/2}\|=\|L^{-1}HL\|.
\]
For a linear annihilator \(H=c(f)\), conjugation by \(e^R\) is trivial; for \(H=c^\dagger(f)\) it adds the annihilator with coefficient obtained from \(A_{\rm can}f\), with no higher commutator. Conjugation by \(M^{1/2}\) gives one-particle factors \(b^{\pm1/2}\) or their transposes, each bounded uniformly. The same bound for the reverse conjugation follows by taking adjoints:
\[
 \|F^{\pm 1/2} c^\#(f)F^{\mp1/2}\|
 \le C_F \|f\|,\qquad
 C_F=4\max\{\sqrt{7+1/2592},\alpha^{-1/2}\},\qquad
 \alpha=2591/2592.
\]
Here \(\|A_{\rm can}\|\le3\) by its three directional hopping blocks. This acts on the complete occupation space.

The required original pin is from the **outer-product coherent integral**, not from a normal kernel evaluated at its free boundary variables. In the original canonical overlap, write
\[
 F=\int d\bar z\,dz\,\exp[-\bar z b z+r(z)+\bar r(\bar z)]
                   |z\rangle\langle\bar z| .
\]
The orientation is fixed by \(F=I\) at \(b=I,\ r=0\). Diagonal \(b\) gives its unoccupied/occupied one-mode factors \((b_i,1)\), hence \(\det b\,\Gamma(b^{-1})\); closure by unitary covariance gives general \(b\). The two pure quadratic terms act from the left by \(e^R\) and from the right by \(e^{R^\dagger}\), exactly as in the pinned multiplier. Multiplying a canonical integration variable \(z_i\) uses \(c_i|z\rangle=z_i|z\rangle\) and inserts \(c_i\) **to the left** of \(F\); multiplying \(\bar z_i\) uses \(\langle\bar z|c_i^\dagger=\langle\bar z|\bar z_i\) and inserts \(c_i^\dagger\) **to the right** of \(F\), with the original Grassmann ordering sign. This follows before doing the slice integral; no \(b^{-1}\)-weighted pin is substituted. The two channels are separate. A magnetic clover coefficient is bounded gauge multiplication. Thus a magnetic marked transfer has \(X^{1/2} U X^{1/2}\) form, with \(\|U\|\) bounded by \(C_F\) times its local spin/color coefficient norm. Indeed write \(A^{1/2}K^{1/2}=V X^{1/2}\) and use the \(A\)-relative operator between the polar contractions; no inverse power of \(K\) is used.

## 2. The two temporal leaves on each side and the canonical-force remainder

In open temporal gauge around the source, the four oriented time-space clover leaves use the outgoing or incoming spatial edge relative to the clover base, at the time step above or below the source. Their kernels are the same one-link Wilson factors \(k(U',U)=e^{\beta(q(U'U^{-1})-1)}\). Use the left generator at an outgoing edge's base and the right generator at an incoming edge's base. Differentiation on the corresponding endpoint gives the based traceless plaquette vector multiplying the kinetic factor; for \(q(W)=\frac12\operatorname{tr}W\), \(t^a=i\sigma_a/2\), and \(W=qI+i\sum w^a\sigma_a\), the derivative of \(q\) is \(-w^a/2\) under \(W\mapsto e^{s t^a}W\). Orientation, opposite endpoint and normalization determine the sign and scalar factor on each leaf. Neither forward nor backward derivative is deleted. Allowed derivatives \(D_e^a\) commute with the central \(K\) and may be slid through the adjacent \(K^{1/2}\). The original overlap is gauge independent in the open gauge; a seam can be placed elsewhere at these disjoint sites, with the same antiperiodic trace and Gauss projection.

Let \(H^a=c^{a\#}(f)\), with the spinor coefficient fixed. This constant gauge-coordinate matrix commutes with \(D_e^a,K\). The indicated coherent slot places \(H^a\) to the left or right of \(A\); the adjacent kinetic mark places \(D_e^a\) on the left or right of the kinetic-centered slot, with the sign from its leaf. Sum over its color contracted with the gluino. For matching slots this is directly a bounded multiple of \(B_e X\) or \(X B_e\), with \(B_e=\sum_a D_e^a H^a\). For opposing slots, the exact algebra is
\[
 \sum_a D_e^a X H^a = X B_e+\sum_a[D_e^a,X]H^a,\qquad
 \sum_a H^a X D_e^a = B_e X-\sum_a H^a[D_e^a,X].
\]
The remainder terms are \(X^{1/2}U X^{1/2}\): use \([D_e^a,X]=K^{1/2}(D_e^a A)K^{1/2}\), the relative canonical-force bound \(4\beta+24/\alpha\), and both sides of the CAR bound. Thus this reordering retains rather than replaces the temporal electric mark's derivative-on-state part. The signs of individual clover leaves are required for any sign calculation; the absolute estimate below instead sums all constituent bounds.

Crucially \(B_e\) is gauge invariant. The right or left generator is based at the same vertex as \(H^a\); its adjoint index contracts there. No intermediate charged thermal partition occurs:
\[
 B_e^\dagger B_e,\ B_eB_e^\dagger
 \preceq 3\|f\|^2 C_e.
\]
This is the CAR norm and Cauchy–Schwarz in three colors; \(B_e\) and its adjoint commute with the link Casimir, so powers obey the same bound. Spin blends are finite sums, not a discarded projection. This estimate is for disjoint source sites/slices. If an electric variation differentiates another source or if coherent insertions coincide, explicit plaquette and CAR contacts must be accounted for separately.

## 3. Exact match to the original two-step marked column

The source transfer theorem at immutable f368a97, [equations (4)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md), fixes the odd pin directions and the \((u,v)\) spinor convention. In canonical units the \(\sqrt{2\kappa}\) relation is already incorporated in the overlap and no independent source renormalization is introduced; if one instead keeps hopping-normalized fields, retain their literal prefactors in (8).

To keep the exact inherited time powers, let \(T=A^{1/2}KA^{1/2}\), \(L_K=K^{1/2}A^{1/2}\), and \(L_K=W T^{1/2}\). On the physical Hilbert space the polar is unitary (both its factors have dense range and trivial kernel); then \(W T W^\dagger=X\). A two-step marked slot \(A^{1/2}K A_H K A^{1/2}\) equals \(L_K^\dagger (K^{1/2} A_H K^{1/2})L_K\). If a single kinetic edge is differentiated, commute that derivative with \(K\) in the marked edge first, so the same factorization puts the derivative at the corresponding side of this middle slot; the outer \(L_K\)'s are unchanged. Thus under \(W\) an original \(T_{\chi}\) summand becomes \(X^{1/2}J X^{1/2}\), with \(J\) exactly the one-slot term decomposed above. In the original disjoint ordinary current form
\[
\operatorname{Tr}_{\rm phys}(T^{N-j-2}T_{\chi_a}^{\dagger}T^{j-2}T_{\chi_b}),
\]
the Hilbert–Schmidt amplitude is consequently \(X^{(j-1)/2}J X^{(N-j-1)/2}\); neither the thermal time nor either arc is changed. The actual original normalization attached to the spatial sum and spinor inner product is \(N^3 Z_N\).

## 4. Absolute normalized thermal bound

For \(a\ge1\), \(p=N/a\ge1\), the Araki–Lieb–Thirring trace inequality and bounded spectral approximation give, on the physical Hilbert space,
\[
 \|B_e X^{a/2}\|_{2p}^{2p}
 \le\operatorname{Tr}_{\rm phys}[(B_e^\dagger B_e)^p X^N]
 \le (3\|f\|^2)^p\operatorname{Tr}_{\rm phys}[(1+C_e)^{\lceil p\rceil}X^N].
\]
The same is true for \(B_e^\dagger\). For \(a=j-1,\ b=N-j+1\), combine Schatten Hölder with \(\|X^{b/2}\|_{2N/b}=Z_N^{b/(2N)}\):
\[
 \frac{\|X^{(j-1)/2}B_e X\,X^{(N-j-1)/2}\|_2}{\sqrt{Z_N}}
 \le \sqrt{3}\|f\|
 \left[\frac{\operatorname{Tr}_{\rm phys}[(1+C_e)^{\lceil N/(j-1)\rceil}X^N]}{Z_N}\right]^{(j-1)/(2N)} .
\]
Use \(a=N-j-1\) for \(X B_e\). A relative bounded marked factor \(X^{1/2}U X^{1/2}\) gives at most \(\|U\|\) by the same Hölder formula. At \(j=N/3+O(1)\), the exponents are uniformly bounded and `physical_local_casimir_moments.md` therefore yields an explicit polynomial absolute estimate. The kinetic derivative for a clover leaf has prefactor proportional to \(1/\beta\); the commutator remainder has cost proportional to \((4\beta+24/\alpha)/\beta\). A sum across a spatial slice may be bounded by the triangle inequality with a spatial-volume factor per summed insertion. The barred Majorana source and the separate \(\gamma_0\) pairings are then controlled by bilinear Hilbert–Schmidt Cauchy–Schwarz. This does not establish covariance cancellation, same-current normalization at \(N^3 Z_N c_2(t)\), or either endpoint sign.
