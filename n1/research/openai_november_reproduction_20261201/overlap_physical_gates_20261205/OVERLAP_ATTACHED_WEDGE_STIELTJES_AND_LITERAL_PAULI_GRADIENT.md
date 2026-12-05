# Same-history attached wedge Stieltjes test and exact literal spatial Pauli gradient

5 Dec 2026. Continuation of fixed-root B08.5 blind-sector comparison. This note gives checkable sufficient joint moments, not an ambient estimate or a new Ward denominator. Also derives a literal spatial clover/source by-parts identity distinct from the actual overlap kinetic-energy inequality.

## 1. Coherent two-pole amplitudes are off-diagonal in the skew singular pairs

Use the exact fixed low/high Majorana Schur with high-complement Pf \(p_H\), low skew S and actual top \(p_A=p_H p_S\). Retain both actual effective fine rows and retained rows \(z_{\chi_1},z_{\chi_2},z_{s_1},z_{s_2}\) after full Gaussian completion at the original finite width. On nonsingular S choose unitary skew canonical form, with singular pairs \(\sigma_j>0\) and oriented unit skew pair forms \(\omega_j\) such that the actual low contraction 2-form on external labels is \(\sum_j \sigma_j^{-1}\omega_j(z_\cdot,z_\cdot)\). Phase/sign of \(\omega_j\) is fixed by the true inverse, not by selecting positive currents. A measurable tie convention suffices; grouping equal singular values gives basis-independent signed sums. Then the actual \(\ell^2/2\) coefficient is
\[
 \sum_{j<k}\frac{(\omega_j\wedge\omega_k)
            (z_{\chi_1},z_{\chi_2},z_{s_1},z_{s_2})}{\sigma_j\sigma_k}.
\]
There is no repeated-pair \(j=k\) term. This is the ordered Grassmann identity combining the retained/local and mixed/mixed contractions before any absolute bound. A single low pair can contribute a two-row cofactor but not a four-row coefficient. At singular fields use the direct polynomial complementary cofactors; on an exactly singular sector its raw contribution must be included separately even if the top probability of the sector is zero.

Here is a scale-resolved, **source-attached** sufficient comparison with the actual positive top law \(\nu=W p_A/Z_{\rm top}\), not with a gauge-only measure. Denote \(x_j=\sigma_j/a\). For a specific marked pair A (two of the four labels), let \(b_j^A=|\omega_j(z_A)|\). For the complementary high pair B let \(h_B\) be its actual high-only quadratic coefficient, and \(h_B^\circ=h_B-\mathbb E_\nu h_B\). Define positive one-measure and centered high-weighted measure
\[
 M_A(x)=\mathbb E_\nu\sum_{x_j\le x} b_j^A,\qquad
 M_{A|B}(x)=\mathbb E_\nu[|h_B^\circ|\sum_{x_j\le x} b_j^A].
\]
Define the two-measure \(M_2(x,y)\) by summing the absolute four-row wedges over \(j\ne k\) with \(x_j\le x,x_k\le y\), with 1/2 if counting both orders. These all use the same actual field, same literal roots, and same \(p_A\). No disconnected expectation substitutes for the paired spectral measure. One can also retain their signed counterpart to exploit cancellation; upper criteria below use absolute values. From exact Wick/Pf layering:
- the relevant \(\mathrm{Cov}(h,\ell)\) is bounded by sums of \(a^{-1}\int dM_{A|B}(x)/x\);
- the true two-pole term is bounded by \(a^{-2}\iint dM_2(x,y)/(xy)\);
- the remaining disconnect in the Wilsonian log is bounded by products of \(a^{-1}\int dM_A/x\) for the actual complementary marks (or compute them signed).
All terms keep their real Grassmann coefficient signs before this bound. No relabeling of the original \(\chi\) reader or substitute denominator. For instance a bound \(M_{A|B}(x)\le \varepsilon a|J_N|x^{1+\eta}\), \(M_2(x,y)\le \varepsilon a^2 |J_N|x^{1+\eta}y^{1+\eta}\) for \(0<x,y\le1,\eta>0\) alone gives \(O_\eta(\varepsilon|J_N|)\) for these low-tail contributions, where \(J_N\) is a **specified actual nonzero native Ward comparator in the same history**, not an artificial lower. Disconnected products and modes with x>1 require their own exact estimates. More generally use the critical two-scale envelopes with a detector parameter, rather than a power stronger than the physical smooth profile.

For truncation at x,y≤τ, exact Stieltjes layer cake is
\[
 \iint \frac{dM_2(x,y)}{xy}
 =\frac{M_2(\tau,\tau)}{\tau^2}
 +\int_0^\tau\frac{M_2(x,\tau)}{\tau x^2}\,dx
 +\int_0^\tau\frac{M_2(\tau,y)}{\tau y^2}\,dy
 +\int_0^\tau\int_0^\tau\frac{M_2(x,y)}{x^2y^2}\,dx\,dy .
\]
Positivity gives this even if an integral diverges; \(M_2\) here is the cumulative of the restricted measure. Use the analogous single integral. This is sharper than a square of one-pole inverse moments, since arbitrarily small isolated single pairs do not force a double divergence. As an exact complement, in any hit of a \(\sigma=0\) stratum use the surviving \(p_H\) times complementary pair products of the Pf polynomial directly, not a Stieltjes integral against a zero-density field. Remaining true information is precisely a coupled lower-tail/attached-orientation estimate relative to J_N, not plaquette pressure or marginal holonomy alone.

## 2. Literal Pauli–curvature source exact spatial by-parts identity

For a rooted oriented elementary spatial plaquette, let \(T_\mu,T_\nu\) be the actual adjoint covariant shifts (signed shifts can encode each of the four clover leaves). Set \(M=T_\mu T_\nu,\ N=T_\nu T_\mu,\ P=MN^{-1}\) the actual rooted adjoint plaquette multiplication. Then
\[
 \frac{P-P^{-1}}2=[T_\mu-I,T_\nu-I]\,\frac{M^{-1}+N^{-1}}2.
\]
Proof is multiply \((M-N)(M^{-1}+N^{-1})=P-P^{-1}\); the commutator is exactly \(M-N\). In SU(2) quaternion convention \(U_p=\cos\theta+\sin\theta n,\ n^2=-I\), the fundamental antihermitian clover leaf \(F_p=(U_p-U_p^{-1})/2\) has \((\mathrm{Ad}U_p-\mathrm{Ad}U_p^{-1})/2=\cos\theta\,\mathrm{ad}_{F_p}\). Indeed adjoint rotation angle is \(2\theta\), while \(\mathrm{ad}_{F_p}\) is \(2\sin\theta\) times the rotational generator in this convention. Divide by cos θ on admissible small plaquettes (bounded away from zero); actual conventional clover prefactors are fixed outside.

To recover the **literal color vector** rather than replace its adjoint action by an unrelated matrix, choose a local orthonormal transported color frame \(e_b(x)\). Casimir gives \(F_p=C_A^{-1}\sum_b[e_b,\mathrm{ad}_{F_p} e_b]\) in the same coordinates. For a literal polarized spin row with scalar-smear coefficient \(\varphi(x)\) and test spinor ψ, move the fixed spin tensor \(\sigma_{\mu\nu}\), bracket adjoint, \(\varphi\) and \(1/\cos\theta\) to the test to define \(f_b\). Set \(g_b=(M^{-1}+N^{-1})e_b/2\). The original leaf pairing against ψ equals exactly
\[
 \sum_b\big\{\langle (T_\mu-I)^\ast f_b,(T_\nu-I)g_b\rangle
          -\langle (T_\nu-I)^\ast f_b,(T_\mu-I)g_b\rangle\big\},
\]
up to the original fixed Pauli and leaf factors and the Casimir factor already in \(f_b\). This is ordinary covariant spatial summation by parts on exact shifts, no AP time shift and no altered sharp-time smear for the magnetic spatial leaves. The support of each test is extended by only its actual neighbor stencil. An arbitrary local chart can be extended outside the support; transition cutoffs are differentiated and must be kept.

The two gradients are joint: \(\nabla f_b\) contains the actual \(\nabla_U\psi\), covariant frame gradient and deterministic smear derivative, while \(\nabla g_b\) contains translated frame gradients and local commutator transport. Differentiating the scalar \(1/\cos\theta\) costs \(O(\kappa^2)\) at a common small plaquette chord cap κ. Thus a genuine source estimate follows if **both** true tested kinetic gradient and auxiliary transported-frame gradient are small in the relevant source-weighted measure. The test ψ for the Stieltjes measure is the actual Schur-attached pair vector \(F_L e_j\) on the physical fine Hilbert space, not a bare Wilson donor eigenvector; propagation through \(F_L\) cannot be omitted. In a small smooth global connection this can improve the literal source estimate. In the previously verified modulated UV family \(\|\nabla e_b\|\) at literal small-field gauge scales as h and such frame-gradient products are O(h²); the exact nonzero quadratic clover mean shows those terms **cannot be discarded** by integration by parts. A local cold link bound or a delocalized physical low mode alone therefore does not establish the coupled Stieltjes tail sought here. No claim for temporal \(F_{0i}\) without retaining its time-smear/adjacent-mark contact.
