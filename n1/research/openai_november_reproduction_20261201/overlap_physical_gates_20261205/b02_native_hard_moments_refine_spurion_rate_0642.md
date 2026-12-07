# B02/X3: the actual hard local moments lower the required spurion rate

This improves the sufficient rate in the [fixed-rank](b02_fixed_rank_positive_local_mass_0542.md) and [mixed singular wedge](b02_mixed_singular_zero_mode_wedge_0641.md) packets. It uses native hard-band estimates but does not prove that the insertion excess ρ actually vanishes. All comparisons keep the physical AP massless sea at β=4 log N.

Use s for the rational low window, F_s(u)=s²(1−u)/(u+s²(1−u)), B=D⁻¹−I on the original regular sea, and fixed rank spin/color site support P. Set H_s=P(1−F_s²) B P for the hard centered contraction; bounded spin factors and actual contact terms only change constants below. Let η=β⁻¹+N⁻⁴. The genuine expected local counting trace is ≤C_P(t⁴+η). The scalar hard spectral function is bounded by C min(σ/s²,1/σ) for 0<σ≤1, and has continuous value zero at exact zero. Compression via normality and trace Jensen gives
  E₀||H_s||^p ≤ C_{P,p} [L_p(s)+η s^(−p)] ,    p≥1,
where L_p(s)=1 for p<4, 1+log(1/s) for p=4, and s^(4−p) for p>4. Proof: the σ≤s part costs s^-p times its spectral mass. A dyadic annulus [t,2t] above s costs ≤C t^-p(t⁴+η). Sum the annuli to 1; the p=4 logarithm is essential for this counting argument. Gauge-dressed rows within P satisfy the same estimates when their coefficients are uniformly bounded.

## Improved sufficient rates for original raw words

For a regular term with exactly one rounded-soft contraction K=P F_s B F_s P and at most d−1 hard contractions, apply Cauchy–Schwarz to the same original configuration (no factorization of histories). The positive local insertion gives E₀||K||²≤m^-2ρ. Thus for d≥2,
  E₀ |one-soft contribution|
  ≤ C_{P,d,m} √ρ · [L_(2d−2)(s)+η s^(−(2d−2))]^(1/2).
For d=1 the bound is C√ρ directly. Unlike the cutoff operator-norm bound, this allows all the hard insertions in the actual massless thermal background to fluctuate. Take s=β^-b with 0<b<1/4, so η=O(s⁴). The one-soft requirement is then ρ→0 for d=1,2; ρ log(1/s)→0 for d=3; and ρ=o(s^(2d−6)) for d≥4.

Terms with h≥2 soft pairs still cost O(ρ s^(-(d−h))) in the regular sea by the positive Pf polynomial, and truly singular terms cost O(ρ s^-k) with k≤d−2 by the saturated wedge. Combining, a sufficient rate for the **complete fixed support omitted term**, at fixed insertion mass, is:
- two or four rows: ρ→0;
- six rows: ρ=o(s);
- 2d rows, d≥4: ρ=o(s^(max(d−2,2d−6))).
In particular the six-row target drops from o(s⁴) to o(s). The remaining six-row severity arises from two regular soft pairs plus one hard contraction, or four exact zero modes plus one hard contraction, not from the regular one-soft term. The hard-only valence comparison on appropriate fixed supports is separate. These are sufficient conditions, not estimates of ρ.

## A conditional route to removing the residual hard power

The inserted Pfaffian weight p_{m,T} is everywhere at least p₀, and its excess normalized by Z₀ is a positive measure of mass ρ (including all singular sectors), dominated by (1+ρ) times the normalized inserted law. Let one need k hard contractions after the purely soft coefficient has been dominated by that excess. If the genuinely inserted law has a uniform hard moment E_ins||H_s||^p for one p>k, then Hölder bounds this remainder by
  C (1+ρ)^(k/p) ρ^(1−k/p) (E_ins||H_s||^p)^(k/p)
and there is no explicit s^-k loss. This suffices in degree six with ρ→0 plus a sufficiently fast decay for the one-soft log term, or a sharper one-soft hard moment.

The inserted weight has a useful honest fieldwise bound: D_{m,T}−D=SDS−D+mT has rank at most 2 rank P (write (S−I)DS+D(S−I)+mT and note the first and third share their range). Since D is a contraction, all but at most 2 rank P singular values of D_{m,T} are at most one and the remaining ones are at most 1+m. Thus p_{m,T}≤(1+m)^(rank P), with no volume dependence. Together with Z_{m,T}≥Z_0, the original gauge-action tail argument therefore supplies the same volume-average curvature estimate in the inserted law. It does **not** imply a local count at the marked insertion site: the insertion explicitly breaks translation symmetry and may correlate with that site's soft projection. A true marked-law local moment is still needed to use the conditional improvement.
