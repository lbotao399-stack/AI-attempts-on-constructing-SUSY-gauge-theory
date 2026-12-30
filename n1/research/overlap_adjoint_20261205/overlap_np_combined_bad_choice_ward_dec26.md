# Exact combined bad-choice Ward cancellation versus Graph(4) contact

Inputs: merged #954 at 3cd1e70857059c08f0d5b1acd38c6cfa0446986a; Graph blob 634e9b24acb79b9589793c1cc9b97306c9a27d8e §4 (4); Exchange 99fcd470bc5b7c7757f1745d07e88af527def71b §5 (7)–(8); Auxiliary b2eb6e8d4745de6cc28f2c7686f3659e166df2ad §§1,5; scope 3744c59796ec0810b0eb1500f4923fc7ee8cab75 §§3–5; Ward20 b329e53892664337843c780a5750c964309e57af (13); prior notes pr954-smeared-bad-choice-energy-dec27.md and pr954-double-ward-centered-operator-dec27.md. No new grade or repository writes.

## 1. Exact relative weighted Ward identity

Let U,λ be original microscopic variables with original smoothly supported weight W; let A be all later draws and tags and K(U,dA) the actual normalized conditional kernel (including actual first predictor switches). The fine gauge part Q_e=∑_a v_{e,a}X_{e,a} is divergenceless by Ward20(13), as is Q_F. Write J_i=Q_i S, S=−log W on positive weight, and L_i=Q_i−J_i·. Products WJ_i always mean −Q_iW rather than logarithmic derivative outside the collar. Use left odd derivations with all field order signs.

For even T=c_e K where c_e=1−χ_e is the actual rare cutoff, and smooth original-link test O(U,λ,A), the combined insertion is exactly
   Z⁻¹∫ W [ (Q_e T) O + T L_e O ] = 0.                     (1)
Proof: W times the bracket is Q_e(W T O), interpreted as distribution in original links after disintegrating A. Pairing with smooth test and integration is original Haar/Berezin divergence. No derivative of arbitrary Borel original-link test is used. Measures in A can be tested by bounded functions independent of U while doing weak original derivative; include measured W(U) in the smooth original coefficient. Later kernel variables are held fixed, not replaced by independently unconditioned draws. T may have predictor discontinuities.

The equivalent EOM contact for a coefficient multiplying Q_eK is
   ∫ W O c_e Q_eK = ∫ W K [(c_e J_e−Q_e c_e) O−c_e Q_eO].
Use fixed field order for odd O (the formulas in (1) put the odd derivative insertion to the left). This preserves the derivative on the selector and all incident physical sources. A split in which only c_e J_e is kept loses the Q_e c_e contact. On the joint A law there is no cancellation of these terms separately.

For two full odd Ward directions Q_1,Q_2, one has
   Z⁻¹∫ W [
     (Q_1Q_2 T)O − (Q_2 T)L_1O + (Q_1 T)L_2O
                  + T L_1L_2 O ] = 0,                    (2)
where L_1L_2 O=Q_1Q_2O−J_1Q_2O+J_2Q_1O+(J_1J_2−Q_1J_2)O.
The signs follow by treating T even: Q_2T is odd, so L_1((Q_2T)O)=(Q_1Q_2T)O−(Q_2T)L_1 O. Weighting the full expression by W gives Q_1Q_2(W T O) exactly. This works with one rare cutoff T=c_e K, with e summed after insertion, without a need to match distinct cutoff choices on the two Ward directions. If two selectors are used, T=c_e c_f K, every cross derivative remains in (2). No all-dimensional differentiability of K is assumed.

The actual normalized centered source algebra is equivalent to (1)–(2) by conjugation c=exp(−½ C⁻¹_ij∂ᵢ∂ⱼ), with Q̃_i=Q_i+R_i and centered products ⋆. Consequently all mixed centered derivative contacts are present, not replaced by raw multiplication. Apply to complete actual source coefficient including incident subtractions, and only then grade/project. Arbitrary scalar subtraction constants are Q-independent; actual field-valued counterterms are differentiated.

**What this kills:** the projection of the complete (1) or (2) onto any retained test is the zero distribution at every finite cutoff. Thus any consistent linear critical-mode reading of the *same combination* is zero, including possible propagated principal mode from the rare bad marker. It eliminates the need for δ_N κ_N→0 for that **complete weighted divergence residual**. This is not a weighted estimate obtained from rare event bounds. It is exact original measure congruence. In particular the identity also holds separately for the smooth sector T=χ_e K, with the derivative of χ_e retained and canceling on addition.

## 2. What no-A exact nullity actually gives

If O is purely physical and contains no A-dependent coefficient or output contraction, ∫_A K=1 at fixed U; ∫_A Q_iK=0 distributionally, so ∫ W (Q_i K)O=0. For bad split Q_i(c_e K), the marginal is Q_i c_e, **not zero**. For the actual bad score c_e Q_iK, or the corrected divergence Q_i(c_e K)−(Q_i c_e)K, it is zero. This caveat corrects any suggestion that ∫_A Q_i(c_e K)=0. The earlier no-A statement for the whole bad score should use c_e Q_iK. It does not affect rarity or the modified EOM identity.

This marginal fact includes physical measured graph functions independent of A and bare physical marks whose bra is unchanged on integrating A. It applies before centering if the bra truly does not depend on A; the centered statement follows after exact relative conjugation, not by freezing output columns. It does not say the joint distribution vanishes. Example two tags A=± with K_±(U)=(1±f(U))/2 and smooth bounded f. A-dependent test A has ∑_A A⋅QK_A=Qf while ∑_A QK_A=0. The actual normalized predictor can have a discontinuity of this kind (first minimizing bond vs fallback conditional mixture proved in earlier note). The principal transport cannot be removed based only on marginal zero.

## 3. Comparison with already proved combined normalized contact

Graph(4) specifically proves convergence of
   T_N(12) = O₁O₂ + ∑_x u₁(x)^T C⁻¹ u₂(x) − O₁₂ + w₁₂,
for two physically normalized current marks O_i linear in original λ, their actual centered pairing, original two-label field subtraction and scalar correction, with low-field change included. Gauge responses mean derivatives of a real bounded source tilt h_i(W_0,A) at **zero block field**; these multiply measure by bounded factors and do not differentiate original U. Exchange(8) at zero classical field gives −〈T_N(12)〉+O(a^{3−ε}), with exchange exactly zero for invariant tests. Block combined equation subtraction has separated current hypotheses and does not prove general Ward variations. Auxiliary only establishes raw versus centered auxiliary contacts for prescribed ordinary 30 fields/current products, not measured equation derivatives. Scope §5 explicitly leaves +4 term, fermionic variation and regulator defect.

None of these proved combinations is (1) or (2), or its bad-weighted L_eO component. In particular J_i=(D_i+B_i)/g contains the original regulator defect B_i; L₁L₂ includes Q₁B₂, defect products and Q₁O₂, beyond the Graph pair. The graph field subtraction O₁₂ is not an arbitrary action-EOM subtraction, and its c_e-weighted derivative would be a different marked row. Convergence of the pair T_N(12) does not imply convergence of any of its components, much less the weighted derivative combination with all incident coefficients. Scalar contractions or contact derivatives cannot be removed simply because their net residual with other divergent quantities is zero.

Mathematically there is an exact quotient of the finite test dual by the full weighted divergence distributions (which are zero under paired smooth tests). In that quotient the complete bad-sector relative Ward residual is zero, but retaining only the physical divergence/current-product part is not a quotient map unless the other components of the actual relation are in the kernel. Existing Graph(4) establishes one different combined pair limit. The required missing supplier is a matching of the actual L_i physical divergence/defect/contact decomposition in this quotient, with estimates on the image of each nonzero component or a separately justified equality to the prescribed physical contacts. In particular if a charge− weight9/2 principal vector lies in a physical EOM null span, (1) identifies its exact measured/auxiliary contacts but does not show these contact coefficients equal the retained scheme of #951/#954.

## 4. Gate conclusion

One can legitimately state a fully normalized finite combined Ward identity on the actual original measure, including dependent auxiliary kernel, bad cutoff, all raw/centered source terms, every fixed smooth test, and a zero distribution for this combined quantity at any rescaling. This does not impose δ_N κ_N→0 for the exact weighted divergence. It cannot be used to delete a score contribution from the proof of a physical Ward identity or to identify Q₁ supercurrent contact at nonzero classical field. Merging Graph(4)/Exchange(8) with (1)–(2) yields no distinct new E13.2 convergence statement without the matching above; original criterion remains open. Internal same-family reasoning only.