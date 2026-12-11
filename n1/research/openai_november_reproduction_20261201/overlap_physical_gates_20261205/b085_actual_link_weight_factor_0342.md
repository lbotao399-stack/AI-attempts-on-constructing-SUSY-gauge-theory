# B08.5 research: physical edit factor in the chord-weighted local mark

2026-12-11 03:42 UTC. Exact endpoint factorization for the original adjoint overlap on the strict gapped Wilson collar. The weight is the actual edited links and their chord lengths, not an independent random mark. Applied to the physical protected response from 03:12. No score claim.

Let \(W_i\) be the two Hermitian Wilson kernels with the original boundary conditions and the same fixed spin/color coordinates. Both endpoints obey \(|W_i|\ge\delta\). The Wilson kernel's nearest-neighbor terms give the exact decomposition \(W_1-W_0=\sum_\ell B_\ell\), one Hermitian block supported on the endpoints of each edited link \(\ell\), with \(\|B_\ell\|\le C d_\ell\) where \(d_\ell\) is its actual adjoint chord. Use torus graph distance with the actual boundary identifications, and \(S_\ell(x)=e^{-\kappa\,\operatorname{dist}(x,\partial\ell)}\) acting scalarly on spin/color. Define the common original-history mark
\[
 \Xi(x)=\sum_\ell d_\ell S_\ell(x)^2 .
\]
The fixed collar and fixed range imply \(\operatorname{Tr}\Xi\le C\sum_\ell d_\ell\) without dependence on volume. In particular distant transported bridges are not charged a global amplitude at every site.

**Endpoint factorization, without an admissible connecting path.** Set \(R_i(y)=(W_i-iy)^{-1}\) and \(E=(\operatorname{sgn}W_1-\operatorname{sgn}W_0)/2\). Then
\[
 E=-\frac1{2\pi}\sum_\ell\int_{\mathbb R}R_1(y)B_\ell R_0(y)\,dy .
\]
The difference is absolutely convergent in operator norm, by the true Wilson endpoint gap and resolvent identity. For \(M_\ell=S_\ell^{-1}\), weighted conjugation by either \(M_\ell\) or \(M_\ell^{-1}\) changes \(W_i\) in norm by at most \(C(e^\kappa-1)\): distance changes by at most one across a Wilson link, and bounded degree gives a row/column sum bound uniform in all fields and cutoffs. Choose fixed \(\kappa>0\) with this at most \(\delta/2\). Both conjugated resolvent norms are then at most \(2/\sqrt{\delta^2+y^2}\) by Neumann inversion. Since \(M_\ell B_\ell M_\ell=B_\ell\), each edit term has the exact form \(S_\ell T_\ell S_\ell\), with \(\|T_\ell\|\le 2\|B_\ell\|/\delta\). Replace each \(T_\ell\) by its Hermitian part if needed: their total remains unchanged because \(E\) is Hermitian. Sum the forms using weighted Cauchy–Schwarz across the true edited links to get
\[
 E=\Xi^{1/2}T\Xi^{1/2},\qquad \|T\|\le C/\delta .
\]
If all chords vanish, \(E=0\) and the factorization is interpreted that way. This \(E\) is precisely the change of the bounded Hermitian overlap \(A_i=(\Gamma+\operatorname{sgn}W_i)/2\); no mass-dependent finite-range truncation was used.

**True marked low response.** In the 03:12 notation, put \(M_i^\Xi=\operatorname{Tr}(\Xi G_i^2)\), \(B_i^\Xi=\operatorname{Tr}(\Xi A_i^2G_i^2)\). Factoring the exact overlap edit as above bounds the signed propagating contraction by
\[
 (C/\delta)\big(\sqrt{B_1^\Xi M_0^\Xi}+\sqrt{M_1^\Xi B_0^\Xi}\big).
\]
For the protected leakage \(L_{i\gets j}=\|G_i^{1/2}A_i^+EP_j\|_2^2\), the same argument gives
\[
 L_{i\gets j}\le (C/\delta)^2
 \|\Xi^{1/2}P_j\|_{\rm op}^2\operatorname{Tr}\{\Xi\,G_i(A_i^+)^2\}.
\]
One can instead apply the Hilbert–Schmidt norm to \(\Xi^{1/2}P_j\) and the operator norm to \(G_i^{1/2}A_i^+\Xi^{1/2}\), taking the better bound. Keep the actual difference of the two leakage terms when averaging. All norms use the actual same two histories, including zero-projector legs. The Wilson sign gap controls the localization of the edit, not the physical overlap Green inverse or the probability of a useful edit; none of the resulting native marked moments is asserted uniformly bound here.

Numerical diagnostic only: 500 finite alternating-mass, nearest-neighbor ring pairs with real symmetric kernels, varying a single endpoint link, compared direct eigensystem sign changes with the conjugated norm estimate. Proof is the resolvent argument, not this diagnostic.
