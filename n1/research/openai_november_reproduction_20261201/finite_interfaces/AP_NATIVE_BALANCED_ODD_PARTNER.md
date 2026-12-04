# A paired-source native short-clock test for slow odd propagation

Keep the original potential-centered positive AP transfer and original signed vacuum as in [the balanced odd floor](AP_NATIVE_BALANCED_ODD_SHORT_FLOOR.md). Work only inside the compact bare interval where this transfer construction is verified; the spectral identities below do **not** assume the strict subpole estimate. For a gauge-invariant Hermitian balanced blade \(U\), put \(D=F^{-1}UF\) and set
\[
 A=(D+D^\dagger)/2,\qquad B=(D-D^\dagger)/(2i).
\]
Both are actual Hermitian odd slice marks, with the same full Majorana Bogoliubov coefficients and original Grassmann contact completion. Taking the skew rather than Hermitian part of the same formula preserves exponential spatial localization and the degree-one/three representation. Explicitly,
\[
  2i B=F^{-1}[U,F^2]F^{-1}.
\]
The scalar spatial gauge weight in \(F^2\) cancels from this expression. This identity describes the operator to be inserted; it is not an upper estimate on its norm or gauge-integrated read near a pole.

## Two raw reads at one and the same short clock

The exact intertwining \(D^\dagger T=TD\) implies
\[
 (A-iB)T=T(A+iB),\qquad
 (\lambda_q-\lambda_p) A_{pq}=i(\lambda_p+\lambda_q) B_{pq}.
\]
For a nonzero thermal pair with gap \(g=|\log(\lambda_p/\lambda_q)|\) in lattice units, the squared matrix elements thus differ by the factor \(w(g)=\tanh^2(g/2)\), including \(w(0)=0\). Kernel pairs, if any, have \(w(+\infty)=1\) and drop out at strictly interior clocks. This identity requires the original native \(T\), not a proxy transfer or a symmetric quadratic approximation to it.

For several balanced blades, denoting the real polarized Grams by \(A_j,B_j\), use the positive folded contact measure \(M_A\) of the Hermitian \(A\) family. Pairwise multiplication by a scalar independent of the source label gives the simultaneous matrix identities
\[
 A_j=\int K_j(g)dM_A(g),\qquad
 B_j=\int K_j(g)w(g)dM_A(g),\qquad
 K_j(g)=\frac{e^{-jg}+e^{-(N-j)g}}{1+e^{-Ng}}.
\]
In particular \(0\preceq B_j\preceq A_j\) on the real coefficient space. Both original AP arcs are present separately in **each** read. Let \(0<j<N\), let \(0<G<\infty\), and put \(w_G=w(G)\). Because \(w(g)\) increases, 
\[
 M_A([0,G])\succeq
 \int_{[0,G]} K_j(g)dM_A(g)
 \succeq A_j-\frac{B_j}{w_G}.
\]
At any \(\ell\) with \(0<\ell<N\) and \(u=\min(\ell,N-\ell)\), the original far-clock Gram obeys
\[
                   A_\ell \succeq e^{-uG}\left(A_j-\frac{B_j}{w_G}\right).
\]
These follow pointwise from \(0\le K_j\le1\), from the sign of \(1-w/w_G\) on the complement, and from \(K_\ell(g)\ge e^{-uG}\) within the slow window. A large \(B_j\) does not rule out a smaller but positive slow component; this is a one-sided sufficient certificate, not a necessity for arbitrary critical behavior.

For an exact rational test choose \(r=1-a/N\) with fixed positive rational \(a<N\), \(G=-\log r\), and \(w_G=[(1-r)/(1+r)]^2\). For any source subspace with
\[
 B_j\preceq (1-\eta)w_G A_j,\qquad A_j\succeq cI,\qquad \eta,c>0 ,
\]
the integrated slow window has weight at least \(\eta c\) and the macroscopic \(A_\ell\) has floor \(\eta c r^u\). This is a same-mass two-mark test at one time separation; it uses neither a literal equal-time insertion nor a long-clock numerical measurement. The balanced blade supplies \(A_1\ge1/4\). More generally, take distinct-site blades \(U_x\) built from disjoint local Clifford supports. They anticommute, and any real linear combination with squared coefficients summing to one is an involution. The balanced proof then gives \(A_1\succeq I/4\) for the polarized family, because the bound did not use a uniform norm of \(D\) across profiles. This makes the generalized eigenvalue of \(B_1\) relative to \(A_1\) an explicit directional statistic at each candidate mass. Large source spaces can use a fixed real normalized profile or a family known to satisfy the intended spatial locality; a wide coefficient space does not itself establish locality in physical units.

## Exact original signed measurement and strict-strip falsification

Polarize the prescribed \(A\) and \(B\) insertions using the actual original degree-one/three operators and all equal-time CAR contractions. Their raw short separated reads have total Grassmann degree up to six. A certified contrast \(w_G\mathcal A_j-\mathcal B_j\) is evaluated with the same original gauge weight and the same oriented AP Pfaffian/source seam at both insertions and for all marks. The quantity is divided only by the integrated signed vacuum, or the oriented raw matrix inequality can be checked before that positive division. This avoids a difference of nearby clocks but still requires absolute error below the true \(O(N^{-2})\) relative partner scale. Neither pointwise Pfaffian divisions, unsigned sea estimators, nor fieldwise positivity of source polynomials is justified. The paired identity concerns the integrated physical trace.

The same construction gives a rigorous sanity check on the actual strict subpole strip. Choose \(G=b_1/\beta\) with a fixed sufficiently small \(b_1>0\), and \(\ell=\lfloor N/3\rfloor\). The [balanced AP screening](AP_NATIVE_BALANCED_ODD_SHORT_FLOOR.md) gives \(A_\ell\le C N^q e^{-\kappa\ell/\beta}\), hence \(M_A([0,G])\le e^{\ell G}A_\ell\) is superpolynomially small. The complementary part of the exact partner read satisfies
\[
 B_j\succeq w_G\left(A_j-e^{\ell G}A_\ell\right).
\]
Thus at every fixed short clock with the proven floor the ratio \(B_j/A_j\) is at least \(c_1/\beta^2\) eventually, far above the critical \(N^{-2}\) scale. For orthonormal real profiles of the fixed-site blade family at \(j=1\), the same statement holds in Loewner order whenever one uses the screening bound uniformly on those profiles. Such uniformity follows for polynomial-size families: the individual exponentially localized coefficients, summed with the profile, acquire at most a polynomial \(\ell^1\) factor, while both marked insertions still occupy a single distinct time slice and the fixed-degree original signed matching bound applies. This does not imply that any prescribed clover has the same partner or lower bound. No actual above-strip mass is certified, and a passing slow-direction test still does not by itself give an interacting continuum hierarchy or change a score.

[Exact polarized transfer and rational window replay](check_ap_native_balanced_odd_partner.mjs).
