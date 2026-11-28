# Distinct mathematical review of the actual complete-current normalization

28 November 2026. Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, /root/full_differential_4050. New authors: /root/physical_sign_4050 for the physical anchor, /root/actual_admissibility_4050 for the complete smoothing bound, and /root for the propagation theorem, with their coordinating contributions recorded in their packets. Task cliff40-15, Issue 149.

Exact input commit: a539cdbd386742764ec36ba1e963eb8bededdca7. Complete input tree: b35ef6f10718326a06236506beaf14146032525e.

## Decision and review independence

**Accepted mathematically in the stated original domain and operator scope.** The corrected physical commutator anchor, complete smoothing bound, and outer-density/thermal propagation prove the actual full-current normalization estimate and both normalized moments in the coordinating manuscript. The result is uniform on the complete signed mass cap and holds on the original physical Hilbert space.

The domain is \(3\mid N\), \(N\ge36\), \(t=N/3\), \(\beta\ge4\), and \(|m|\le1/2592\). The limiting family is \(\beta=4\log N/K_0\) for each fixed \(K_0>0\).

This is a distinct internal AI analytic review, not a formal proof-assistant certificate or an external human review. The reviewer did not author these three new manuscripts. The earlier logarithmic volume-cancellation lemma was authored by this reviewer and already received a separate frozen review by /root/actual_admissibility_4050. That prior lemma is imported under its existing distinct review; this report does not claim independent self-review of it. The complete fractional inverse coefficient theorem has its own separate frozen review.

The reviewed, immutable new manuscripts are:

| Manuscript | SHA256 |
| --- | --- |
| Corrected complete_electric_commutator_anchor.md | be3e8cf6eb276bfb83ce9e00784e1b99f8d5030a6ecb610ab84842a36445f1a4 |
| complete_current_smoothing_upper_bounds.md | 5849844826abe50814a943b1603db9078ae5a88cf19fc1e0c36df0aa72b2dc68 |
| actual_current_logarithmic_normalization.md | 1fec807efe643cbd79644f564f2e6354aa1089f536d3b9082c19aa7e597f38cc |

Every original field, representation channel, fermion occupation, source row, spatial site and thermal image remains. This review assesses the mathematics, not a score refinement. Endpoint numerator signs, common-zero exclusion and admissible critical tuning are not consequences asserted by these manuscripts.

## 1. The source-frame correction is necessary and complete

The originally circulated anchor mixed the later off-diagonal temporal Clifford frame with the untransformed coherent embedding from the original transfer construction. The coordinating author identified the inconsistent adjoint sign, and the anchor author and this reviewer traced it to the original source. That draft, SHA256 f5a32e5c389be93e1c5bb371c48a1e42ec81fcc2ea5a121ce899ff267a3f135b, is rejected and preserved with its associated verifier, receipt and source registry. No acceptance or score is attached to it.

The pinned original all_slab_majorana_transfer.md, section 2, fixes

\[
\gamma_0=\begin{pmatrix}I_2&0\\0&-I_2\end{pmatrix},
\quad
\gamma_i=\begin{pmatrix}0&i\sigma_i\\-i\sigma_i&0\end{pmatrix},
\quad
C=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix},
\quad
\lambda=(\epsilon\bar\psi^T,\psi)^T.
\]

Together with the actual source orderings \(cF_m^{\rm can}\) and \(F_m^{\rm can}c^\dagger\), these give the pointwise normalized Majorana adjoint \(-C\gamma_0\). A pointwise electric bivector changes that adjoint to \(+C\gamma_0\). The original Haar derivative is skew adjoint, so its complete electric anticommutator changes the sign back to \(-C\gamma_0\). The complete magnetic mark has that same adjoint. Therefore the original full current satisfies

\[
T_{\chi_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi_b}.
\]

The corrected anchor also supplies and checks the entire constant unitary change to the later Clifford frame. It transforms every source row and the coherent dictionary together and has determinant one. It preserves the canonical action, oriented Berezin normalization and all four-row norms. No physical current phase or definition of \(c_2\) changes.

The reviewer independently checked these signs in the original frame. A preserved negative control verifies that the rejected mixed-frame embedding fails the stated reflection identity. Consequently the physical correlation identification used below does not rest on ignoring the sign discrepancy.

## 2. The lower anchor is on the original physical space

The chosen scalar test \(f=\operatorname{tr}_{\mathbf2}(U_p)/2\) is an original gauge-invariant unit-plaquette function. Its commutator with the complete middle current is

\[
[J_a,f]=\frac2\beta\,vF_m^{\rm can}
\left[\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)\right]_a.
\]

The magnetic term commutes with the scalar test. Every density and source derivative in the full electric bracket participates in the product rule. Their cancellation in this commutator is exact; no term has been removed from \(J_a\).

The normalized source remains a complete linear canonical fermion operator. The full four-row adjoint closure and the canonical anticommutation relations imply that the sum of its four products of the form \(\widehat{\mathcal O}_a^\dagger\widehat{\mathcal O}_a\) is one half the full coefficient-row norm squared times the Fock identity. Before half conjugation, the annihilation coefficient rows have squared norm

\[
2\sum_{x,i,j}|D_i^jf|^2.
\]

The bound on the complete conjugation matrix supplies the factor \(1/[16(m+7)]\). The creation contribution has the same norm. In the correct temporal-diagonal frame the electric bivector swaps the two coherent output blocks; their output rows remain disjoint after their respective full canonical half conjugations. This proves the stated all-occupation operator bound

\[
\sum_a\widehat{\mathcal O}_a^\dagger\widehat{\mathcal O}_a
\ge\frac{\sum_{x,i,j}|D_i^jf|^2}{8(m+7)}I.
\]

The noncommuting density does not invalidate the next step. Using the complete lower bound from anchor equation (12),

\[
\begin{aligned}
\sum_aF_m^{\rm can}[\mathcal O_a]^\dagger
F_m^{\rm can}[\mathcal O_a]
&=(F_m^{\rm can})^{1/2}
 \sum_a\widehat{\mathcal O}_a^\dagger
 F_m^{\rm can}\widehat{\mathcal O}_a
 (F_m^{\rm can})^{1/2}\\
&\ge
e^{-18N^3}(2591/2592)^{6N^3}(F_m^{\rm can})^{1/2}
\sum_a\widehat{\mathcal O}_a^\dagger\widehat{\mathcal O}_a
(F_m^{\rm can})^{1/2}.
\end{aligned}
\]

Applying the same positive lower bound once more gives exactly the square of the density lower factor used in the anchor. No density is commuted through an odd source.

For one unit plaquette, its four distinct links each occur in two original endpoint slots. No slot contains two marked parallel links at the allowed periods. Thus the complete original derivative sum is

\[
\sum_{x,i,j}|D_i^jf|^2=2(1-f^2).
\]

The full conditional gauge law for one of those links has four staples and parameter at most \(12\beta\) under \(v^3\). Its axial second moment is maximal. The exact one-variable integration by parts and Bessel recurrence then give

\[
\int v^3(1-f^2)\,dU
\ge\frac3{4(3\beta+1)}\int v^3\,dU.
\]

No independence of the original links is assumed. The complete spatial partition lower bound follows by bounding its positive integrand on a product of small angular balls. This estimates the unchanged full integral; it does not replace the physical integration domain. Its stated Haar factor, action factor and all powers of \(N^3\) are correct.

The full canonical vacuum is gauge invariant. The adjoint transformation of \(D_i^jf\) matches the color of its original source, so each full \(q_a\) in the anchor is a physical Fock-valued gauge function. The four test families remain physical under multiplication by \(v,f\) and under central powers of \(K\). This is the missing reason the lower estimate applies to the physical restriction, rather than only to a larger kinematic space.

Their complete coefficient budgets are \(1,8,192e^{150N^3},1536e^{150N^3}\), with maximum per-link highest weight26. The full fractional inverse coefficient theorem applies at \(1/4096\); its unnormalized \(\lambda_0\) factor is retained. Cancellation of the closed inverse powers against the positive powers gives the exact full-source pairing

\[
\frac2\beta\int v^3\sum_a\|q_a\|^2\,dU.
\]

The two paired coefficient products cost \(3072e^{150N^3}\). The explicit lower bound in anchor equation (26), its Bessel factor, and the reduction \(372+44\log(1+\beta)\le512[1+\log(1+\beta)]\) all check. The resulting physical anchor is

\[
\left(\sum_a\|K^{1/4096}J_aK^{1/4096}\|_2^2\right)^{1/2}
\ge e^{-512N^3[1+\log(1+\beta)]}.
\]

## 3. The upper bound includes the whole differential current

The full canonical coefficient theorem gives degree24 per link. Each original generator costs at most12 and the two endpoint derivatives at most24. Including the complete four-row column gives the derivative bound \(48e^{150N^3}\). The four incident plaquettes at each link give \(|D_i^jv|\le4\beta v\). Therefore the complete differentiated column costs \((8\beta+48)e^{150N^3}\).

The exact anticommutator is the differentiated coefficient plus twice the original coefficient followed by the original derivative. The magnetic clover has all four leaves; its norm is at most one and each color coefficient at most two. Keeping every site, plane, direction, color and output gives

\[
108+\frac{432+36}{\beta}\le225
\qquad(\beta\ge4).
\]

For every real \(s>0\), the full Wilson tail proves

\[
\sum_{n=0}^{\infty}(n+1)^4\lambda_n^{2s}
\le(1+\beta)^5+24(1+2/s)^5.
\]

The corresponding second-power sum obeys the same bound. The exact representation multiplicity is \((n+1)^2\); a generator contributes at most \(n/2\). Their combination accounts for every derivative mode in the fourth-power sum. Both original endpoints are kept. All \(3N^3\) link factors and the full Fock Hilbert–Schmidt factor \(2^{3N^3}\) remain.

These bounds prove the Hilbert–Schmidt extension of the differential compositions on the original domain. They also prove the complete norm estimate, for every real \(s\ge1/8192\),

\[
\left(\sum_a\|K^sJ_aK^s\|_2^2\right)^{1/2}
\le
e^{N^3[282+(15/2)\log(1+\beta)]}
\le e^{512N^3[1+\log(1+\beta)]}.
\]

The physical upper bound is safely obtained by restriction from the full kinematic space. No lower estimate is inferred from that restriction. The factor 225, the entire geometric tail, and the constants 282 and 318 are correct.

## 4. The two outer canonical densities are recovered quantitatively

The plaquette product telescoping calculation gives coefficient8 per plaquette-edge distance. Complete four-incidence summation yields coefficient32 in the spatial/time action comparison. The proposed negative outer weights consequently satisfy the exact positive kernel bound with parameters

\[
\frac{3\beta}{4},
\qquad v^{31/32},
\qquad v(U)^{-1/128},\,v(V)^{-1/128}.
\]

For the electric anticommutator, complete Haar integration by parts places one derivative on either original Wilson kernel. Each normalized single-link derivative is bounded by \((\beta/2)K\), and each full endpoint derivative by \(\beta K\). The original \(1/\beta\) cancels the resulting factor. The two full current parts each cost \(36N^3e^{150N^3}\), for a total of \(72N^3e^{150N^3}\).

The canonical inverse-density factors, the full Fock dimension and both original external Haar integrals give the upper norm \(e^{160N^3}\). Every negative multiplication power is bounded at fixed allowed parameters; the action inequality removes the adverse \(\beta N^3\) dependence from its quantitative estimate.

The full current's spectral norm is logarithmically convex in its kinetic exponent. Interpolation at \(1/8192,1/4096,1\) gives the exact coefficients 8191 and 8190. Convexity in the two outer powers of the same positive \(M=(vF_m^{\rm can})^{1/2}\), at \(-1/64,0,1\), then gives 65 and 64. It requires no commutation between \(M\) and the current. The constants are

\[
(8191+8190)512=8387072,
\]
\[
65\cdot8387072+64\cdot160=545169920<2^{30}.
\]

This proves the claimed lower norm for the original full marked current, with its actual outer densities and canonical normalization.

## 5. Inverse transfer domains and the two-sided thermal moment

For \(0<\epsilon<1\), the complete resolvent argument proves

\[
M K^\epsilon M\le\|M\|^{2-2\epsilon}T^\epsilon,
\qquad
\|T^{-\epsilon/2}M K^{\epsilon/2}\|
\le\|M\|^{1-\epsilon}.
\]

The second statement is a bounded extension with the required range inclusion. The inverse transfer power alone is not asserted bounded. The resolvent proof is valid on the original physical space because all factors preserve it. The endpoint at one is the exact polar isometry.

The two-sided full-current factorization leaves \(K^{1-\epsilon/2}J_aK^{1-\epsilon/2}\) between those bounded factors. No positive pointwise kernel is assumed for a fractional power of the Wilson convolution. At \(\epsilon=1/4096\), the already proved complete smoothing estimate applies. Combining it with the actual lower norm gives the normalized negative-moment bound \(2^{32}N^3[1+\log(1+\beta)]\).

The upper transfer scale in this normalization includes exactly

\[
\lambda_0(\beta)^{3N^3}e^{18N^3}(m+7)^{6N^3}.
\]

Its complete factor combines with the two outer interpolation bounds at cost at most \(e^{36N^3}\). The ratio is at least one by the complete transfer eigenvalue bound; its logarithm is finite and nonnegative.

## 6. Exact physical propagation and local consequences

The corrected and original source adjoint make the complete four-row squared transition weights symmetric in their two transfer indices. The unpadded two-step source has total propagation exponent \(N-4\):

\[
N^3Z_Nc_2(t)
=\sum_a\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\|_2^2.
\]

The two nonnegative endpoint logarithms therefore have equal means. The two-sided negative moment bounds each mean with coefficient \(1/(2\epsilon)=2048\). A second scalar Jensen inequality gives the full long-source lower comparison with exponent \(2048(N-4)\), exactly as written. All degeneracies, equal eigenvalues and both thermal images remain.

The shortened norm has upper scale exponent \(N-t\). Its ratio to the long-source comparison therefore carries scale exponent \(4-t\), which cancels the leading transfer-scale logarithm exactly. Since

\[
\frac{N-4}{N/3-4}\le4
\qquad(N\ge36),
\]

the final coefficient is

\[
2048\cdot4\cdot2^{32}=2^{45}.
\]

The whole expression is nonnegative by the original upper bound on the removed left transfer factor. The finite norm and inverse-moment bounds justify the logarithmic form domains and both Jensen applications.

The earlier independently reviewed volume-cancellation lemma now has an actual unconditional logarithmic source input. After conjugating the transfer and the entire current by the same original polar unitary, its bare kinetic multiplier estimate is therefore

\[
\frac4{\beta^2}
+\frac{3\cdot2^{45}}{\beta}[1+\log(1+\beta)].
\]

Its stated scope is correct: the bare multiplier in that presentation is not silently identified with the polar transform of another physical composite.

The potential-centered spatial statement is also valid. The actual same-space order

\[
T\le
\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}vI
\]

implies the required negative-logarithm form order by operator monotonicity and positive regularization. Complete spatial translation and cubic symmetry of the spatially summed four-row current make the \(3N^3\) plaquette expectations equal. The resulting positive local multiplication at the stated cut of the original full-current column is bounded by

\[
\frac{2^{45}}{3\beta}[1+\log(1+\beta)].
\]

This applies to the actual physical column; it uses no assumed sign of a many-time Majorana Pfaffian. It is not an estimate for every differently ordered mixed Ward insertion.

Both displayed moments tend to zero on \(\beta=4\log N/K_0\) for every fixed \(K_0>0\), uniformly throughout the original signed mass cap. The explicit bounds are retained, including their large constants and the eventual requirement \(\beta\ge4\). They do not supply the complete differential/fermion-connection Ward estimate, numerator signs, admissible tuned masses or the final critical limit.

## 7. Replays, provenance and preserved failures

The reviewer replayed the three corrected anchor groups, four smoothing groups and three propagation groups once each. Each replay equals the corresponding final author JSON exactly. These remain ten primary author groups; no replay is counted again. Three additional finite reviewer groups check the original coherent frame, the exact combined constants and two-sided normalization covariance. They are review work, not additional primary groups.

All pinned source byte hashes and Git blobs match the complete input tree. The three new source registries contain eighteen references to ten distinct pinned source paths, including two copies of the same original all-slab frame. Their concurrent dependencies match their frozen bytes. The final author receipts also match. These are provenance checks, not scientific group counts.

The root verifier executes 512 SU(2) pair evaluations generated by a 32-element input cycle. There are 32 distinct plaquette pairs, not 512 distinct pairs. This does not affect the analytic arbitrary-group proof or its primary group count, and the review does not claim otherwise. Its full spatial incidence check includes 139968 links, 139968 plaquettes and 559872 incidences at \(N=36\).

The rejected mixed-frame draft and its associated original files are preserved and hash checked. The smoothing author's earlier failed structural SymPy comparison is also preserved; the corrected check tests its exactly zero difference and changes no theorem or constant. The frozen reviewed replays and the independent reviewer checks pass.

The full interacting \(N=36\) physical integral has not been executed. No author source, canonical criterion, prior score, assessment or external record was changed by this reviewer. The accompanying receipt binds the final three manuscripts, their supporting records and the review fixtures. Credit assessment remains a separate scope and preservation audit.
