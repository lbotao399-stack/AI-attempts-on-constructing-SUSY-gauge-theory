# Literal curved native supercurrent multiplet detects a four-mode resonance

This supplements the chart-independent full-original-Pfaffian scale-integrated criterion. It proves pointwise overlap with actual clover supercurrent components under precise curvature and overlap frame tests, then extracts a fixed component on a quantified fraction of the actual resonance weight. It does not assume a frozen background, nor infer a first-moment sign or vacuum occupancy from an overlap norm.

## Exact Clifford frame of the original local native mark

Use Hermitian Euclidean Wilson \(\gamma_\mu\), \(\gamma_5=\gamma_1\gamma_2\gamma_3\gamma_4\), orientation \(1234\), and the six increasing two-plane labels \(A=(\rho,\sigma)\). Write \(F_A^a(x)\) for the real original adjoint coefficients of the **literal fundamental clover curvature** in an orthonormal color frame at a site \(x\). Work with the native local spinor-vector current, up to its fixed common known coefficient,
\[
 S_\mu(\psi)(x)=\sum_{A,a}F_A^a(x)\,\Gamma_A\gamma_\mu\psi_a(x),\qquad
 \Gamma_{(\rho,\sigma)}=\gamma_\rho\gamma_\sigma .
\]
If the actual convention includes temporal charge-conjugation grading or a fixed unitary spin transformation on one leg, carry it in the source: the complete spin-polarization multiplet and its norm are unchanged. Do not divide by an arbitrary background-dependent amplitude.

View \(F\) as a real \(6\times3\) matrix; set \(G=F^\top F,\ H=F^\top *F,\ F_\pm=(1\pm*)F/2\) using the spacetime two-form Hodge star, not a gauge approximation. The pointwise literal current frame is
\[
 \sum_{\mu=1}^4 S_\mu^\dagger S_\mu
   =4(G\otimes I+H\otimes\gamma_5)
   =8\big[(F_+^\top F_+)\otimes P_++(F_-^\top F_-)\otimes P_-\big],
 \quad P_\pm=(1\pm\gamma_5)/2 .
\]
Indeed \(\Gamma_A^\dagger\Gamma_A=I\). Distinct planes sharing an index give a grade-two Clifford element, killed by \(\sum_\mu\gamma_\mu(\cdot)\gamma_\mu\). Disjoint planes give \(-\varepsilon_{AB}\gamma_5\); conjugation changes its sign under each of the four gamma matrices. This proves every factor and sign at finite lattice spacing with the literal clover coefficients. Gauge changes rotate the two color Grams orthogonally. A full color Gram of \(F\) does **not** suffice if one of its two Hodge projections loses rank; this is the precise curved-source criterion.

## Pointwise four-mode transverse multiplet lower bound

In the exact reality-compatible four-mode skew Schur splitting of the resonance criterion, let \(V_U(s)\) send a retained vector \(z\) to its exact fine source-bearing extension \(V z=(z,-D_{EE}^{-1}D_{ER}z)\) in canonical coordinates. The induced physical mark is the original fine mark composed with \(V\). On a source or sink clock region \(B\), choose the multiplet of actual site-local \(\{S_\mu^\alpha(x):x\in B\}\), including all spin components (and any fixed exact smearing specified in the physical source). Denote its induced matrix by \(U_B\) from retained modes to multiplet labels. First consider the full canonical local dictionary without a projection that can cancel it.

Assume on the regions used that both color Grams are bounded below by \(g_B>0\), and \(\|1_B V z\|\ge v_B\|z\|\). These are gauge-invariant conditions on the actual curved links and true resonance extension, not conditions on a chosen fixed exterior. The pointwise frame inequality gives
\[
 \sigma_{\min}(U_B)\ge b_B:=\sqrt{8g_B}\,v_B.
\]
If the multiplet instead contains prescribed spatial Fourier or other smeared marks, use this conclusion only after proving the corresponding restriction/projection bound on the four-dimensional extension; a single honest local overlap is not the same as a local-to-Fourier inference. One can alternatively use the exact weighted curvature frame evaluated on the actual chiralities rather than requiring both full Gram bounds everywhere. Boundings and masses refer to the same actual normalized source; any chosen physical normalization is built into \(U_B\) and not an event-conditioned amplitude removal.

Take two such regions with fixed separated original clocks, \(B_L,B_R\), and the transverse skew complex structure \(K\) of the exact four-mode avoided crossing. The pointwise raw transverse coefficient matrix, before multiplying by the positive complement Pf and \(\epsilon\), is
\[
 \mathcal T_U=-U_{B_L}K U_{B_R}^{\top}.
\]
A canonical fixed spin conversion on a leg may be composed with this formula, or realify the original complex multiplet. If \(\sigma_{\min}(U_{B_L})\ge b_L\) and \(\sigma_{\min}(U_{B_R})\ge b_R\), then \(\mathcal T_U\) has rank four and all four nonzero singular values at least \(b_L b_R\). Indeed the two maps are injective as maps out of the four-mode space, \(K\) is unitary in that space, and the transpose of the right map is surjective with the same positive singular values; restrict the domain to its exact kernel complement. Consequently
\[
 \|\mathcal T_U\|_F\ge2 b_L b_R,\quad
 \max_{i,j}|(\mathcal T_U)_{ij}|\ge\frac{2b_L b_R}{\sqrt{n_L n_R}},
\]
where \(n_L,n_R\) count the fixed actual native multiplet entries. This is a lower bound on the genuine transverse numerator, not merely on one-leg restrictions; in particular some literal native clover current pair has nonzero residue on each such curved configuration. If the complex representation is used take the larger of the real/imaginary parts (at least \(1/\sqrt2\) of the modulus) and use a fixed factor \(1\) or \(-i\) on the left polarization. No gauge-field-dependent polarization is inserted in the original observable.

## A fixed literal physical pair on a quantifiable true scale-mass subset

Suppose the preceding pointwise tests hold at the genuine crossing centers on a measurable event \(E_0\), with uniform limits \(b_L,b_R\). The positive anchor measure is the true coarea \(B_*(U)d\mathfrak g(U)\) from the exact eliminated Pfaffian and crossing speed. For each \(U\) select its first maximum transverse label and the real/imaginary phase and sign among the **same fixed dictionary**; this partitions the test event, not the observable, into at most \(4n_L n_R\) measurable groups. There is a fixed native current pair, phase and sign with an event \(E_1\subseteq E_0\) of anchor weight at least \(1/(4n_Ln_R)\) of the original event and center transverse coefficient at least
\[
 t_{\rm mid}=\sqrt2\,b_Lb_R/\sqrt{n_Ln_R}.
\]
For real-only frames the stronger \(2n_L n_R\) partition and \(2b_Lb_R/\sqrt{n_Ln_R}\) apply. If the selected actual matrix entries have a uniform Lipschitz bound \(M_*\) in the physical crossed energy \(x\) on their windows and \(M_*d\epsilon\le t_{\rm mid}/2\), the same fixed literal pair has transverse coefficient \(t_*=t_{\rm mid}/2\) throughout every associated window. Using the exact positive vacuum window bounds, the true scale-mixed resonant-vacuum fraction obeys
\[
 \frac{Z_{E_1}}{Z_{E_0}}\ \ge\
 \frac{(1-\eta)^2}{4n_Ln_R\,\kappa^2 H^2}.
\]
This loses no factors from pretending different gauge fields or times share a resonance center. Both marks in the resulting averaged inequality are fixed globally and literal; their event restriction is removed by adding, not ignoring, the signed numerator on its complement. The scalar scale-integrated theorem therefore applies to this pair if that omitted signed numerator is bounded. A large dictionary can make the explicit pigeonhole loss too expensive physically; an independently verified finite smeared dictionary with a retained frame bound would avoid that combinatorial loss.

Rank and pointwise overlap alone do not control this complementary signed expectation: even full-rank transverse matrices can have opposite correlations under distinct true configurations. Summing their norms or choosing gauge-dependent maxima would compute a different observable. This supplement rules out an identically source-invisible resonance under the literal curvature and extension tests, but still requires true annealed resonance occupancy and sign control, not any frozen-family argument.

## Generic nondegeneracy of actual literal curvature for the full law

The pointwise curvature part is nonvacuous on the actual lattice, not only for formal independent two-form entries. At a given site \(x\) (period \(N\ge4\)), set all fundamental links to identity except the three links based at \(x+\hat1\) in directions \(i=2,3,4\). Take these three values to be \(\exp(\theta_i t_{i-1})\) along fixed orthogonal \(su(2)\) generators with small nonzero \(\theta_i\). The private link based at \(x+\hat1\) in direction \(i\) occurs in precisely the unique positive-positive leaf at \(x\) in plane \(1i\); the other three leaves in that plane use distinct based links and other planes do not contain that based link. Thus the literal clover at \(x\) has exactly three nonzero rows: \(F_{12},F_{13},F_{14}\) along the three independent color axes, each with a nonzero actual sine coefficient in the literal antihermitian clover average. The other three rows vanish. Consequently \(F^\top *F=0\) and \(F_\pm^\top F_\pm=\frac12F^\top F>0\) with the actual normalization. This example is used only to prove non-identical vanishing of analytic determinants, not to condition the source lower bound on a frozen enclosure.

For the full finite product of compact fundamental link groups, the determinants of the two literal color Grams are real analytic and non-identically zero by this construction. The product is connected, so each zero set has Haar measure zero. The same holds simultaneously at any finite collection of sites by finite union, and under any full Wilson–Pfaffian measure absolutely continuous with respect to that Haar measure (including the total variation if signed). It need not hold on a special hard constrained fiber supported on a proper lower-dimensional subvariety. In particular on the full law, any positive-Haar resonance event whose four-mode extension restricts injectively at both selected source regions is almost surely not wholly invisible to every literal site-local native current there. This statement does not by itself give a uniform \(\inf_N g_B>0\), the \(N\)-dependent physical comparison, quantitative joint mode support, a fixed averaged sign, or resonance occupancy.

The separate verifier `check_Wilson_literal_curved_supercurrent_resonance_multiplet.mjs` passed 17,841 exact Clifford cross-term, full native frame, physical clover leaf incidence and actual private color Gram assertions.
Independent review confirmed the Clifford chirality and four-mode projection/source normalization, not the sign of the ambient sum.