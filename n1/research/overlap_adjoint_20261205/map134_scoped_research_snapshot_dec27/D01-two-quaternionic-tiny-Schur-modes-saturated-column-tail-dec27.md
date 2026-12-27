# Actual original local-column tiny-gap tail when at least two quaternionic rare Schur directions are tiny

Signed 947_breaking_scope, Dec27. New unconditional subcase of remaining (B') in rare Schur cluster reduction. Uses original p0 paired source coefficients with fixed four labels (no high inverse moment, no rank2 local coarea, no opposite-partner localization). Polynomial volume loss is legitimate at super-a threshold only. Remaining isolated single quaternionic tiny mode and moderate fractional tail (A) unresolved.

## 1. Positive Moore Gram coefficient for two distinct quaternionic input lines

Use original centered K=D^-1−I on positive p0 stratum. Normal overlap and GW chirality give K anti-Hermitian, opposite-Weyl blocks, original spin J antiunitary with J²=−I. In the paired spin/color frame, the map from one chirality to opposite intertwines the quaternionic structures up to the fixed harmless chiral sign (remove by fixed phase if convention demands). Its input Gram K†K is quaternionic Hermitian. Let I be any deterministic finite collection of complete input quaternionic coordinate lines, define A_I=P_I K†K P_I on that space, eigenvalues counted IN QUATERNIONIC multiplicity (each complex twice). Let e2(A_I)=Σα<β λα λβ.

Exact original source algebra: Square d9abbdc1ba3f43b8fa719d4d302433128f12b480 §2 and occupation law dee919763e5ed617ab148b797c2ae71b0ec7711c give that with two complete input lines i,j and two opposite output lines k,l, the positive original undivided paired coefficient P(i,j;k,l), divided by p0 on p0>0, equals the complex determinant of the corresponding square quaternionic centered graph minor (nonnegative), equivalently Moore determinant of its quaternionic Gram. This is the occupied big cell formula: reference vacuum p0 minor multiplied by determinant of replaced paired rows, actual centered K, fixed source-order signs; no repeated input or output lines. Rank-deficient stratum handled by original undivided coefficient, always nonnegative. 

For two input lines (columns) α,β, write K rows as quaternion pairs (u_k,v_k). The Moore determinant of the 2×2 Gram is
 (Σ|u_k|²)(Σ|v_k|²)−|Σ bar(u_k)v_k|².
Terms with equal k cancel. Expansion over k<l gives
 |u_k|²|v_l|²+|u_l|²|v_k|²−2Re(bar(u_k)v_k bar(v_l)u_l),
exact Moore determinant of the Gram from those two rows. This identity is nonnegative termwise and equals the required complex minor determinant. Summing over unordered input pairs (Moore principal minors sum e2) yields
 p0 e2(A_I)=Σ_{i<j in I; k<l in ALL opposite coordinates} P(i,j;k,l) on p0>0.       (1)
This is a true quaternionic paired Cauchy-Binet at degree2, not arbitrary complex exterior norm that could repeat one quaternionic low eigenpair. It does not require any localization of opposite output.

## 2. Actual normalized integrated bound at fixed local input support

Original Sites7f037e7b (1)–(3), choose all l=0 and fixed weights 4^-13/50, gives for each four-pair source coefficient in (1)
 Z0^-1 ∫ P(i,j;k,l) dμ ≤C_d (Cx^ε)^4.
If source includes bounded local rare indicator from actual compound event, its original marked price multiplies the bound where available; not needed for the following tiny threshold. Since P≥0 at all ranks, integrating only original p0>0 in (1) can only decrease the whole original positive coefficient. Hence
 E0 e2(A_I)≤P(x)|I|² V²,                                           (2)
where V=O(a^-4) and |I| number quaternionic lines, spin-color fixed. This is deliberately crude; no claimed physical-scale summability of all opposite outputs. At threshold e^{-poly(x)} with exponent≫x it is sufficient. For adaptive rare cluster C anchored i of polynomial cardinality and diameter (accepted large-flag cluster exclusion), choose deterministic radius-poly(x) ball I_i containing that cluster; both chiral coordinate pairs included in each site, no adaptive source needed. |I_i|≤poly x, (2) uniform in anchor. Original normalization exactly p0, no source-tilted probability.

## 3. Saturated column bound from two small independent rare Schur directions

Let A_C actual principal rare Schur block on one chirality. It is quaternionic by exact covariance of original D†D, spin-blind observations and coordinate restrictions; original lifts preserve J. On p0-positive stratum we already proved
 A_C^-1≤C_full|_C, C_full=(D†D)^-1=I+K†K.
If second-smallest *quaternionic eigenvalue* of A_C is ≤u≤1/2 (so at least two distinct quaternionic directions), minmax gives second-largest quaternionic eigenvalue of C_full restricted to deterministic I_i ≥u^-1. Thus λ2(A_{I_i})≥u^-1−1≥(2u)^-1. For any PSD quaternionic Gram with eigenvalues λ1≥λ2≥...≥0,
 e2≥λ2(Σλ−λ2)≥(λ2/2) tr_M A.
Therefore on this event tr_M A_{I_i}≤4u e2(A_{I_i}). Local C_full,ii ≤1+2tr_M A_{I_i}; identity 1 also ≤4u e2 when u≤1/2 since e2≥λ2². Hence exact
 E0[1_{i belongs to such cluster} C_full,ii] ≤C u E0 e2(A_{I_i}) ≤u P(x) V².          (3)
No multiplication of independent probability/trace factors. This proves the actual local-column (B') for multi-small clusters with u=m_*^α for any fixed α>0, where m_*=exp(−D/(4ℓ)), D/ℓ≫x². After original bad lift bound a⁴ poly x VΣ_i E0 C_ii 1_bad, extra V² in (3) still paid by super-a u. Thus all tiny-gap clusters with *two* small quaternionic directions at even a weaker super-a threshold are genuinely negligible in the original complete physical source form (fixed δ continuum order). Opposite partner may be arbitrarily broad; no coarea needed for this branch.

This also clarifies the exact remaining tiny-gap case: one quaternionic eigenvalue below m_*, but the second ≥m_*^α (choose α fixed small e.g.1/10). That is a genuine isolated minimal pair in principal Schur, with high local inverse norm ≤m_*^-α (not polynomial x). A local angle/coarea approach must track this high norm, or split thresholds and group resonant defects. One cannot use the two-pair bound on a single Kramers doublet; same quaternionic line repeated would vanish by Grassmann antisymmetry. The moderate first-inverse fractional (A) still needs actual local weighted sublevel (or finer source decay) because crude V² is not acceptable for u not super-a. The broad protected physical topology example has at least two approximate quaternionic directions but only polynomial a scale and does not show principal A_C small. This theorem is independent of that example; it handles actual principal Schur **whenever** multi-small event occurs. No full D01 closure or score.

