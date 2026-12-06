# B08.5 actual staple contrast resolved by Clifford channel

At fixed U use the exact midpoint-staple split from the preceding packet, and the original positive reader Ω=Π_g F Π_g, m=Tr Ω, K=JΩJ†, J=(1+|M|)^−1/2(1−D†) of the native Ky Fan lemma. All source and raw-weight factors stay those of the original marked integrals. This is specifically the exterior staple contrast, not the link Stein divergence. Set \(d_*(U)=\max_e[2(k_e-h_e)]^{1/2}\). A “contrast” below means only the \(v_{0,e}b_{p,e}^{\rm vec}\) part of the exact midpoint split, not the original complete curvature.

## Clifford resolution of the true contrast

Write the Wilson curvature \(C=C_0+C_1+C_2\), with \(C_0\) the scalar commutator with an exterior \(a_i^\dagger\) and its adjoint; \(C_1=\sum_j\gamma_j[L,d_j]\) with \(d_j=(T_j-T_j^\dagger)/2\); and \(C_2\) the two-gamma commutators. For each native path term substitute \(q_p\mapsto v_{0,e} b_{p,e}^{\rm vec}\) *in its based frame*, undo the same orientation and gauge transport, and sum the four incidences with weight 1/4. This yields \(C_j^{\rm ctr}\) exactly; subtracting the link-local mean source is equivalent because \(\sum_{p\ni e} b_{p,e}^{\rm vec}=0\). Coefficients are scalar in spin except the displayed gamma factors. Every term is a bounded finite path, punctuated by a multiplier of norm ≤C d_* (the true collar bounds \(q_0^{-1}\)); thus diagonal multiplier/sparse shift factorization bounds the operator norm by \(C d_*\), independently of cutoff. The curvature blocks have their actual orientations and AP factors. In \(C_0^{\rm ctr}\) the exterior \(a_i^\dagger\) can remain on the left in every term: split the commutator path before multiplication by \(a_i^\dagger\), expand the adjoint by taking the adjoint of the complete split. Define \(\mathcal P_2\) to be the Clifford-grade-two Hilbert-Schmidt projection acting only on the spin blocks and \(\Gamma=\gamma_5\). Then
\[
\begin{aligned}
|\operatorname{Tr} C_0^{\rm ctr}K|
 &\le C d_*(\operatorname{Tr}K)^{1/2}(\operatorname{Tr}KL)^{1/2},\\
\operatorname{Tr} C_1^{\rm ctr}K &= \operatorname{Tr} C_1^{\rm ctr}K_-,\quad
 K_-=(K-\Gamma K\Gamma)/2,\\
\operatorname{Tr} C_2^{\rm ctr}K &= \operatorname{Tr} C_2^{\rm ctr}\mathcal P_2 K,\qquad
|\operatorname{Tr} C_2^{\rm ctr}\mathcal P_2 K|\le C d_*\|\mathcal P_2 K\|_1.
\end{aligned}
\]
The scalar estimate uses factorization \(a_i^\dagger B_{ij}+B_{ij}^\dagger a_i\) with \(\|B_{ij}\|\le Cd_*\), and \(\sum_i a_i^\dagger a_i=2L\). All traces are finite-dimensional physical matrices. Even an exactly chiral-even reader may have nonzero grade two; chirality and spin-isotropy must not be conflated.

## Actual odd dressing bound with a curvature insertion

Let \(T=M^\dagger M\), \(S=\sqrt T\), \(f(S)=(1+S)^{-1/2}\); write \(\widetilde X=\Gamma X\Gamma\). The chiral-even and chiral-odd parts Ω± satisfy Ω+≥0. The exact identities are
\[
T-\widetilde T=2 C_1,\qquad \widetilde{D^\dagger}=D,\qquad
 J-\widetilde J=(f(S)-f(\widetilde S))(1-D^\dagger)+f(\widetilde S)(D-D^\dagger).
\]
For every positive Ω, let \(\mathcal Q=\|(f(S)-f(\widetilde S))(1-D^\dagger)\Omega_+^{1/2}\|_2\). This is not an unspecified spin remainder: it has exactly one inserted actual \(C_1\) in the convergent integrals
\[
S-\widetilde S=2\int_0^\infty e^{-tS} C_1 e^{-t\widetilde S}\,dt,\quad
f(S)-f(\widetilde S)=-\pi^{-1}\!\int_0^\infty
s^{-1/2}(1+s+S)^{-1}(S-\widetilde S)(1+s+\widetilde S)^{-1}\,ds .
\]
The first is the Sylvester equation on the true gapped Wilson modulus; the second follows from the scalar Stieltjes functional calculus and the exact resolvent identity. In particular \(\mathcal Q\le C\|C_1\|\sqrt m\); a stronger pin-sensitive estimate can use this same ordered double integral rather than a supremum.

Split \(K_-= [J\Omega_-J^\dagger+\widetilde J\Omega_-\widetilde J^\dagger]/2+
[J\Omega_+J^\dagger-\widetilde J\Omega_+\widetilde J^\dagger]/2\).
With \(\|J\|,\|\widetilde J\|\le1\), Hölder yields
\[
\|K_-\|_1\le\|\Omega_-\|_1+
  \sqrt m\,[\mathcal Q+2(\operatorname{Tr}\Omega D^\dagger D)^{1/2}].
\]
In the second term use overlap normality and the even parity of \(D^\dagger D\), so that its trace against Ω+ equals its trace against Ω. For the true shifted projector with \(A=D+\alpha P\), \(\alpha=O(b^{-1})\) and \(\|P\|=O(1)\), the last trace is at most \(C(g+1)^2m/b^2\) by the same physical subspace estimate as the Ky Fan lemma. One-gamma staple contrast thus retains a new factor of actual chiral-odd reader, actual curvature insertion, or soft energy. For the genuinely bare \(D_m=mI+(1-m)D\), \(D_m^\dagger D_m\) commutes with Γ, so an even F gives Ω_-=0 if the spectral projector and any deflation are themselves chosen Γ-invariant. This is not assumed for the local renormalized shifted P or for arbitrary physical mixed marks.

Under original native integration multiply each displayed pointwise bound by \(Ww/Z_A\) with \(w=p_A\) or D2 as appropriate. This provides a same-normalizer supplier distinguishing the dressed Dirichlet, relative chiral, one-curvature-pinned, and bivector pressures. There is no implicit gauge averaging, scalar spin trace, source deletion, or replacement of original denominators. The signed two-gamma term is still genuinely present, and the individual native integrated pressures and Stein divergence remain unproved. No core score gate is closed.

## Bare coherent reader: the \(D\) term can vanish exactly

An optional stronger bound on the genuinely bare chirally invariant sector uses a commutator rather than paying the full soft term. For even Ω define \(Q=(1-D^\dagger)\Omega(1-D)\). Normality gives the exact rewriting
\[
 Q-\widetilde Q=[D-D^\dagger,\Omega]
                  +D^\dagger[\Omega,D]-D[\Omega,D^\dagger].
\]
Consequently, if the actual Ω commutes with D (e.g. the bare unmarked F=1 spectral projector, with a commuting choice of deflation), then \(Q\) is even. In that case \(K=f(S)Qf(S)\) acquires its odd part *only* from \(f(S)-f(\widetilde S)\), i.e. the displayed genuine one-curvature insertion; no \(b^{-1}\) term need be paid. For genuine bare \(\Omega=\Pi F\Pi\) with \([\Pi,D]=0\), all the commutators in this displayed formula are \(\Pi\)-compressed \([F,D]\) or \([F,D^\dagger]\). The norm can use these exact pinned source commutators rather than the whole gradient; for a coarse slowly varying multiplication F, this explicitly identifies where its Lipschitz scale enters. This optional improvement does not presume that the renormalized shifted physical reader satisfies bare commutation or that the bivector pressure is controlled.
