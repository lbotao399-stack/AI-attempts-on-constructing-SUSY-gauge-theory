# Exact native SU(2) radial Haar matching without a spherical measure construction

Scope: actual normalized auxiliary bond law of November §7.1 and native OriginalNativeComplexRosterAbs944. The two explicit hRadC,hRadR premises are mathematically supplied by Haar moment recursion below, using the literal native SU2 matrix group and normalized gaugeHaar. This is not the interacting measure, and no native replay of these new identities is claimed.

## 1. Native group trace coordinates

ActualSU2HaarU01 in mass_gap_u01_finite_input_20261228 defines SU2 as determinant-one subgroup of actual complex 2×2 unitary matrices, mat injective/surjective onto the special unitary group; haar normalized on whole compact group and left invariant. Its actual gaugeHaar alias is the same Haar probability. OriginalNativeBondNoise944 defines price(u)=1−traceReal(fundamental u)/2, originalCompactNoisePrice944(θ)=1−cos θ.

Use actual quaternion coordinates on u: fundamental u=x0 I+Σ_{b=1}³ x_b iσ_b, all real, with x0²+Σ x_b²=1 and traceReal(u)/2=x0. This is the ordinary determinant-one unitary matrix identity: an SU2 matrix [[α,β],[-barβ,barα]], |α|²+|β|²=1; its diagonal real part is x0, remaining real coordinates are the independent imaginary diagonal and offdiag components, equivalently the Pauli basis. No physical generator normalization is changed: the present rotor e^{t iσ_b} is exactly the native color rotor, not the physical T_b=−iσ_b/2. Its left multiplication transforms x0 into x0 cos t−x_b sin t, since (iσ_b)(iσ_c) has scalar part −δ_bc. Haar left invariance gives, for integer k≥0 and all real t,

  E_Haar[(x0 cos t−x_b sin t)^k] = E_Haar[x0^k].

## 2. All moments by a finite algebraic argument

Let M_k=E x0^k. Expand the left side by the finite binomial theorem and differentiate the finite sum twice at t=0 (no derivative/integral interchange needed). For k≥2 this gives
  k(k−1) E[x0^{k−2} x_b²] − k M_k=0.
Sum over b and use Σ x_b²=1−x0²:
  (k+2) M_k = (k−1) M_{k−2}.
M_0=1, M_1=0 by Haar invariance under central −I (all coordinates negate). This identifies every integer moment without assuming any radial density, Haar smooth coordinate measure or S³ surface integral.

Set N_k=(2/π)∫_0^π cos^kθ sin²θ dθ under the literal real interval integrals used by the native compact-noise files. Then N_0=1, N_1=0 (reflection θ↔π−θ). For k≥2 integrate derivative of cos^{k−1}θ sin³θ, whose endpoints vanish. Its derivative is −(k−1)cos^{k−2}θ sin⁴θ+3 cos^kθ sin²θ. Using sin²=1−cos² gives exactly (k+2)N_k=(k−1)N_{k−2}. Therefore M_k=N_k for all k.

For any complex s the exp(s x0) Taylor series converges absolutely and uniformly since |x0|≤1; the k-term sup ≤|s|^k/k!, summable. The same holds on θ interval, and both normalized measures have mass one. Thus integrate the same actual Taylor series, using exact moment equality, to obtain

  ∫_{SU2} exp(s traceReal(u)/2) d gaugeHaar(u)
    = (2/π) ∫_0^π exp(s cosθ) sin²θ dθ.

This is enough for the actual normalized bond partition; no more general pushforward theorem is needed.

## 3. Exact missing hRad premises and complete roster price

Native OriginalNativeComplexBond944 defines raw=exp(−(κ:ℂ)β·price(u)); its partition originalNativeComplexZ944 is integral against the actual gaugeHaar. Apply the last identity with s=κβ and multiply both sides by exp(−κβ). The result is exactly

  originalNativeComplexZ944 β κ = (2/π:ℝ) • originalNoiseBetaPartition944 β κ.

For the real native raw exp(−y·price(u)) apply the same real exponential identity (or real part at s=y), yielding

  originalNativeBondZ944 y = (2/π) originalCompactNoiseZ944 y.

These are precisely hRadC and hRadR of OriginalNativeComplexRosterAbs944.originalComplexRosterStrip944, not a change of actual Haar measure or a new auxiliary normalization. Under the other literal hκ,hY,hsmall hypotheses, native theorem gives absolute density integrated over any finite actual independent raw bond roster K ≤exp(|K| C_noise (Im β/Re β)^2). The true predictor Q is held and Haar right invariance in that exact donor accounts for shifts. With original Components §2 strip and a complete connected read support of m balls having ≤C_L(1+b)^4 m such bond reads, the price is exp(o(1)m), paid by the original spare cover rate. It is the absolute mass OF EXTRACTED NORMALIZED RAW BOND factors; cannot replace the full signed interacting gauge density or all flags. The exact complete observation still needs every joint actual read and original connected integration.

Native implementation route: avoid constructing S³ surface Haar. Prove quaternion coordinates directly from actual U2 determinant-one matrix identity and finite Pauli multiplication; use actual normalized Haar left invariance for each fixed rotor and real polynomial. Expand finite binomial powers and take derivative at 0 of the resulting finite scalar expression, or compare its t² Taylor coefficient. Real interval integration by parts establishes identical moment recursion, then apply summable uniform exponential series under both finite measures. This directly pays the two explicit hRad hypotheses, but none of this new native derivation has been replayed.

B7 FINAL NARROW ACCEPT independent mathematical §§1–3: exact normalized native Haar and rotor finite binomial t² identity, base moments, normalized radial IBP, uniform complex exponential and same price shift exp(−κβ); exact donor of both actual radial partition hypotheses. Extracted raw bond law only, not interacting histories or native replay.
