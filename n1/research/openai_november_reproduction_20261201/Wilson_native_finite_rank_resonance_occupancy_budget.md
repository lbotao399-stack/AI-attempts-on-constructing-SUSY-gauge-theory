# Exact finite-rank native resonance occupation budget under the full Wilson–Pfaffian law

This is a full-law necessary comparison for a genuine physical spectral projector, complementary to the scale-integrated four-mode lower criterion and the literal curvature-frame availability theorem. It is neither a frozen-field estimate nor a generic statement about coordinates of a nonorthogonal Schur block. It preserves the actual bare mass and \(\beta_N=4\log N\), both original AP arcs, actual compact gauge measure, and existing Ward/matching conditions. No alternative mass or independent clock draw is introduced.

## Translation-equivariant physical resonance projection

Let \(H_{U,m}=\gamma_5D_{U,m}\) be the Hermitian original Wilson operator on the full AP spin-color Hilbert space. At fixed \(m\), let \(P_{U,m}\) be a measurable orthogonal projection commuting with \(H_{U,m}\), covariant under lattice translations and selected independently of the positions of the external marks. For example, an actual native spectral window chosen by the full gauge-field spectrum qualifies; a chart-supported collection of arbitrary nonorthogonal Schur basis vectors need not. Let \(E\) be an invariant resonance event with \(\operatorname{rank}P\le r\). It may be selected by different actual eigenvalues for different \(U,m\), and may depend on \(m\). For a deterministic set of sites \(B\) write \(\Pi_B\) for the full spin-color projector to \(B\).

The full original positive Wilson–Pfaffian law is translation invariant, as is the absolute normalization if the original signed law changes sign. Temporal translations are honest unitary shifts on the AP sections (the \(N\)-th power is minus identity), and preserve the absolute Pfaffian and the original common vacuum. The gauge fields themselves transform by the ordinary periodic translation. Thus for any nonnegative translation-invariant scalar test weight \(w(U,m)\),
\[
 \mathbb E\big[w\,\operatorname{tr}(P\Pi_B)\big]
  =\frac{|B|}{N^4}\mathbb E\big[w\,\operatorname{rank}P\big].
\]
This holds at each mass and likewise after any actual scale mixture using its own exact vacuum weight; it follows by unitarily translating the single-site trace and summing all sites. It does not replace the original law by a random detector model. In particular, on \(E\) the average clock support available to a genuine fixed-rank orthonormal mode packet is at most \(r|B|p_E/N^4\), where \(p_E\) is its positive or absolute scale-vacuum occupancy. If \(V\) is an orthonormal frame for a constant rank-\(r\) packet and \(\sigma_{\min}(\Pi_B V)\ge v\), then \(\operatorname{tr}(P\Pi_B)\ge r v^2\); hence the joint event with this support property has actual probability at most \(p_E |B|/(N^4v^2)\). Two separated support tests can only lower it, regardless of how their correlations are arranged. Source windows or curvature conditions selected at those fixed sites may themselves break translation invariance; the estimate is applied to the invariant parent event \(E\) before imposing them, and remains a valid upper bound on any subset.

## Bound on the actual original source contribution

Use the original two linear clover–gluino marks at the chosen AP clocks, with coefficient vectors supported in \(B_L,B_R\) and physical full norms \(\le J_L,J_R\). These can depend on \(U,m\), and the bounds include the explicit chosen physical normalization. For instance, a literal clover current spatial Fourier mark with one unit \(\ell^2\) momentum profile and no additional lattice-spacing factor has \(\|j\|\le C\) because the fundamental clover curvature is uniformly bounded. If the physical definition includes an \(N\)-dependent factor, use it literally in \(J_L,J_R\). Fixed conjugation matrices in \(M^{-1}=H^{-1}\gamma_5 C^{-1}\) are local unitaries and preserve support and norm.

At each \(U,m\) define the exact native resonant spectral contribution by inserting \(P H^{-1}P\) in that original contraction, with the true remaining part in the signed complement. Where \(H\) is invertible (otherwise take a limiting cofactor with an appropriate restricted bound), suppose the absolute resonant eigenvalues are \(\ge\epsilon_{U,m}>0\), with \(\epsilon_{U,m}\) translation invariant. Then
\[
 |j_L P H^{-1}P\gamma_5 C^{-1}j_R|
 \le \frac{J_L J_R}{\epsilon_{U,m}}
 \sqrt{\operatorname{tr}(P\Pi_{B_L})\,\operatorname{tr}(P\Pi_{B_R})}.
\]
Indeed \(\|P\Pi_B\|^2\le \|\Pi_B P\|_{\mathrm{HS}}^2=\operatorname{tr}(P\Pi_B)\). This is independent of curvature/orbit phases, and preserves the complete source against the actual physical resolvent. Cauchy–Schwarz with the same positive vacuum weight \(w=\mathbf 1_E/\epsilon_{U,m}\), followed by the exact projection trace budget, bounds the entire normalized averaged resonant piece by
\[
 \boxed{\;
 J_LJ_R\,\frac{\sqrt{|B_L||B_R|}}{N^4}
       \mathbb E\left[\mathbf 1_E\,\frac{\operatorname{rank}P}{\epsilon_{U,m}}\right].\;
 }
\]
If the partition is signed, apply this to the absolute measure and multiply by the actual \(Z_{\rm abs}/Z\) (or their scale-integrated versions). This is only an upper bound on the resonant contribution; it does not set the complete signed complement to zero. In particular if physics claims the resonant packet supplies a nonzero part of the full answer, with the complementary signed contribution independently controlled, this upper budget is necessary. It holds also for a fixed pair selected from the literal curved native dictionary after intersecting \(E\) with a positive-quotient cone: although that subset is not invariant, absolute contribution is bounded by the invariant parent window.

If \(|B_L|,|B_R|\le CN^3\) are full fixed-thickness clock regions, \(J_L J_R=O(1)\) in the chosen normalization, \(\epsilon_{U,m}\ge c/N\) on \(E\), and \(r\) is fixed, the bound is \(C r p_E\). Thus a bounded-rank packet with \(p_E\to0\) **cannot** by itself deliver a nonvanishing original physical current in this normalization. A mere \(p_E\gtrsim\epsilon\sim1/N\) (adequate in the abstract four-mode Schur criterion if the wedge \(t_*\) could stay order one) is insufficient for these genuine orthonormal spatial-clock modes: their physical two-leg budget costs \(1/N\). At fixed one or finitely many unsmeared spatial sites in each clock, the constraint is stronger by up to \(N^{-3}\), with the caveat of the actual external normalization factors. Escapes include a genuinely growing spectral multiplet, smaller absolute eigenvalues, substantial occupancy, a large actual external normalization, or a separate signed complementary contribution. Arbitrarily rescaling a selected Schur basis does not evade or prove the physical budget. No assertion is made that the necessary occupancy or mode coherence holds at the actual Ward-tuned mass.

## Native mass slope cannot be imported from a coordinate pole

At fixed actual \(U\) and bare \(m\), \(H'_{U,m}=\gamma_5\) exactly. Any differentiable simple (or consistently symmetry-reduced) physical eigenvalue has \(\lambda'(m)=\langle\psi,\gamma_5\psi\rangle\) in its normalized eigenvector; for a degenerate eigenspace the first-order branches are the eigenvalues of compressed \(\gamma_5\). In particular no physical eigenvalue crosses faster than one, and a definite branch crossing slope is a chirality condition. This does not equate a coordinate derivative \(x'(m)\) in a doubled avoided-crossing normal form to an eigenvalue slope exactly at its center, where a branch can have zero slope. In a fixed compatible skew Schur splitting with \(M'=C\), exact differentiation gives \(A'=V^\top C V\) with the same source-bearing extension \(V\); one must carry its physical metric \(V^\dagger V\), not infer orthonormal occupancy from dimension alone. No special mass is selected beyond the already admissible physical trajectory.

Shared exact replay `check_Wilson_native_mode_curvature_and_rank_budget.mjs` passed 324,844 finite-field and integer identities, including true adjoint Wilson shifts, both AP seam orderings, ordered curvature anticommutator and full expansion, and the rank/site translation budget on exact translation orbits. These are algebraic checks, not ambient occupancy sampling.

## One-sign chirality supplier for literal source injection at an already matched mass

There is also a precise use of a native mass slope as *part* of an injection proof. Suppose a physical orthonormal resonance frame \(V\) at the same admitted mass has compressed chirality \(V^\dagger\gamma_5 V\succeq s\,I\). This occurs only if the genuine mass tangent in that spectral packet is positively biased; do not substitute a Schur coordinate slope. For any \(z\),
\[
 \|P_- Vz\|^2\le (1-s)\|z\|^2/2,\qquad
 \|\Pi_B P_+ Vz\|^2\ge
 \|\Pi_B Vz\|^2-(1-s)\|z\|^2/2.
\]
If the actual restriction \(\sigma_{\min}(\Pi_B V)\ge v_B\) has already been shown and the positive-chiral literal curvature Gram has eigenvalues at least \(g_+\) at those sites, the original full native supercurrent frame therefore gives
\[
 \sigma_{\min}(U_B)^2\ \ge\ 8g_+\max\{0,\ v_B^2-(1-s)/2\}.
\]
Negative definite compressed chirality gives the symmetric other-sign claim. This is a sufficient one-Hodge-sign test for the physical source at the exact same mass and clocks, useful if the native branch is almost chirally saturated and the opposite Hodge Gram is tiny. A nonzero scalar crossing slope by itself does not give a positive lower at a particular clock; the explicit leakage term and the actual fixed-clock restriction cannot be omitted. Nor does this replace the missing signed complement or imply such a strongly chiral multiplet on the actual RG trajectory.
Independent audit checked AP signed translations and the original bounded source norm assumption with actual positive/TV denominator. The estimate is for a true orthogonal spectral projector, not general Schur data.