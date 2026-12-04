# Exact seam-conditioned covariance of the full center-strip Ward tape

Consider the actual cyclic fundamental center fiber at fixed adjoint links and fixed off-strip fundamental exterior from WARD_NATIVE_CENTER_TIME_STRIP_TRANSFER. Keep the native AP fermionic prescription, oriented Pfaffian and all source/contact coefficients; no requirement of flatness, reflection, ferromagnetism or zero center flux. The conditional positive Wilson factors are the original transfer matrices \(T_t(a,b)\). Since the adjoint Pfaffian and oriented bordered color-spin polynomials are constant on each center fiber, put their actual signed scalars in the raw tape coefficients. A source dependent on fundamental words, including a shared source/contact factor, contributes its true center parity support. A center-dependent path likelihood must also remain a mark (expand it in the finite character basis if necessary); it cannot be placed outside the conditional expectation.

Choose two distinct time vertices \(s,t\) in the ring and condition on the two **actual** signs \(z=(\sigma_s,\sigma_t)\). Write \(A,B\) for the strict interiors of the two arcs. Conditional on \(z\), these two interiors are independent, with no seam approximation. Their respective pair-endpoint matrix products \(M_A,M_B\) give
\[
 p_{ab}=\frac{M_A(a,b)M_B(b,a)}{\operatorname{tr}(M_AM_B)}.
\]
In particular, this is not the product of the two boundary marginals. For each parity word \(j\) write it as \(w_j(z)u_j(\sigma_A)v_j(\sigma_B)\), where each factor is a sign character (empty support gives 1). Let \(F=\sum_j c_j w_j u_j v_j\) be the **complete signed vector tape**, including all temporal clocks, spatial sum, spin and contact terms, and \(D_z=[c_jw_j(z)]_j\). Define \(a_j=\mathbb E_z u_j,\ b_j=\mathbb E_z v_j\) and \(A_{jk}=\operatorname{Cov}_z(u_j,u_k),\ B_{jk}=\operatorname{Cov}_z(v_j,v_k)\). The letter \(A\) or \(B\) for a covariance matrix below is distinguishable from the arc by its indices.

Compute \(a,b\) by parity-inserted interval matrix products with the fixed endpoints, dividing by the unmarked positive matrix entry. A product of two parity words uses symmetric difference of supports on that arc; this handles coinciding sources exactly even across AP times. The conditional mean is \(m_z=D_z(a\odot b)\), and the exact covariance is
\[
 C_z = D_z\left[(bb^{\mathsf T})\odot A
                   +(aa^{\mathsf T})\odot B
                   + A\odot B\right]D_z^{\mathsf T}.
\]
All three terms are PSD. Indeed \(uv-ab=(u-a)b+a(v-b)+(u-a)(v-b)\) wordwise; the three random vectors are pairwise orthogonal in \(L^2\) by independence. Equivalently the interaction term is PSD by the Schur product theorem. For two tapes supported entirely on opposite arcs, allowing boundary signs, only the covariance of the four seam means survives; its centered rank is at most three, and the full fiber covariance is
\[
 C_{\rm fiber}=\sum_z p_z C_z+\sum_z p_z(m_z-\bar m)(m_z-\bar m)^{\mathsf T},\qquad
 \bar m=\sum_z p_z m_z .
\]
For crossing words the \(A\odot B\) term must not be dropped. A deterministic upper bound in any selected direction \(d\) for its omitted variance would be
\[
 \operatorname{Var}_{AB}(d)\ \le\
 \min\{\|A\|_{\rm op},\|B\|_{\rm op}\}\|D_z^{\mathsf T}d\|_2^2.
\]
To see this, \(0\le A\le\|A\|I\) and entrywise multiplication by \(B\) is positive, so \(A\odot B\le\|A\|\operatorname{diag}B\le\|A\|I\), since \(v_j=\pm1\); exchange \(A,B\). Keeping the exact contrast covariance is preferable near tiny Ward signs. A practical implementation aggregates identical supports and uses only exact interval parity reads; duplicate left or right supports need only one corresponding row of the covariance lookup. It can compute a whole rectangular covariance of arbitrary many left-only and right-only outputs through the \(4\)-column seam means rather than cross queries, and reuse each marked Pfaffian cofactor on all labels. These costs do not imply a runtime reduction for every geometry or a variance reduction in the exterior component.

## Exact effect on the original independent-history statistic

Let \(X\) denote one independently sampled, genuinely weighted exterior/raw history with its final original center labels, \(Y=\mathbb E[X\mid\text{exterior, adjoints}]\), and \(\Sigma_0=\operatorname{Cov}(Y)\), \(\Delta=\mathbb E C_{\rm fiber}\). If exterior history weights are fixed in this conditional, their squares multiply the corresponding covariance contributions; this is just the standard conditional covariance identity. If the physical signed expectation is measured on a positive proposal, all original signed weights must be carried in \(X\), without declaring its signed law a probability. Then \(\Sigma_X=\Sigma_0+\Delta\). For any symmetric real \(B_*\) representing the symmetrized native Ward pairing, the unbiased off-diagonal U-statistic from \(n\ge2\) independent histories is
\[
 U=\frac{2}{n(n-1)}\sum_{i<j}X_i^{\mathsf T}B_*X_j.
\]
Write \(\mu=\mathbb E X\). Its exact variance is
\[
 \frac4n\mu^{\mathsf T}B_*\Sigma_X B_*\mu+
 \frac{2}{n(n-1)}\operatorname{tr}(B_*\Sigma_XB_*\Sigma_X).
\]
Indeed the linear and quadratic centered expansions are orthogonal by independence, with only equal unordered pairs surviving in the quadratic variance. Replacing \(X_i\) by \(Y_i\) removes exactly
\[
 \frac4n\mu^{\mathsf T}B_*\Delta B_*\mu+
 \frac{2}{n(n-1)}
 \left[2\operatorname{tr}(B_*\Sigma_0B_*\Delta)
             +\operatorname{tr}(B_*\Delta B_*\Delta)\right]\ge0.
\]
Nonnegativity holds for indefinite \(B_*\) because \(B_*MB_*\) is PSD for PSD \(M\). This is not the covariance of same-history products, which may bias the sign. The two physical histories remain independent; no fake exterior draw, proxy source, renormalized denominator, or score change. An uncertainty certificate on the real Ward sign still needs the actual remaining exterior covariance/mean precision. Independent Gibbs exterior draws are not supplied by the center update, and this variance formula does not apply unchanged to autocorrelated histories.

The companion replay checks the conditional factorization and raw covariance formula against exact enumeration with arbitrary signed/frustrated bonds, seam-crossing words, directed mixed tapes, and an exact independent-history U-statistic replay on a small exterior fixture. No new ambient Ward sign.

The standalone replay passed 5,466 exact checks, including a sharp rank-three cross example.
