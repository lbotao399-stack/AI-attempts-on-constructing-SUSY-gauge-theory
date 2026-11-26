# Two original projections determine a one-bond coarse noise multiplier

**Source update:** the historical predictor implementation was subsequently authenticated; see [the endpoint-patch-window readback](hit_prediction_historical_readback.md). The projection algebra below is unchanged. The actual minimal source-specific reads and original W5 prices remain open.

This is an exact reduction of the original score formula, not a newly constructed W5 chart. Cloud-local source inventory found pinned analytical readbacks but no program implementation for the tagged \(S.\mathrm{prediction}(U,t)_b\) read set (nor a generated dependency manifest). The pin references `YM/RG/Patch.lean` for the kernel penalty hypothesis, but that file and transitive tag/prediction modules are not present in the available bundles. Read-only public fetch of the pinned pages did not supply them. As a result no individual fine-link footprint or original activity price is computed here.

## Exact incidence and two real projections

Use [#156 §5 Eqs. (22)–(24), lines 415–459](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L415-L459), [the original tagged likelihood and prediction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L45-L85), and [the fixed-flag audit](hit_fixed_coarse_score.md). For one mark at coarse bond \(b\), let \(A=\mathrm{colorMat}(A_b)\in\mathfrak{su}(2)\), \(\omega=\|A\|_{\mathrm{op}}\), \(H(U,t)=V_bQ_b(U,t)^{-1}\). Since a traceless anti-Hermitian \(2\times2\) matrix satisfies \(A^2=-\omega^2 I\), its exponential is \(\cos(\omega z)I+\frac{\sin(\omega z)}{\omega}A\). Define
\[
 P_0(U,t)=\tfrac12\operatorname{tr}H(U,t),\qquad
 P_1(U,t)=\tfrac12\operatorname{tr}(A H(U,t)).
\]
Both are real at the compact real base. The holomorphic log noise ratio is exactly
\[
 \log R_b(z;U,t)
 =\beta\,\mathrm{penalty}\left[(\cos(\omega z)-1)P_0(U,t)
                      +\frac{\sin(\omega z)}{\omega}P_1(U,t)\right].
\]
If \(A=0\) (or \(\beta\,\mathrm{penalty}=0\)), the multiplier is constant 1. Otherwise all odd nonzero log jets depend only on \(P_1\), all even nonzero log jets only on \(P_0\); the first and second logarithmic derivatives recover \(P_1\) and \(-\omega^2 P_0\) respectively, after dividing by \(\beta\,\mathrm{penalty}\). The logarithm here is the explicit origin-zero log ratio; no branch selection is needed. Hence two inputs with fixed \((b,V_b,A)\) have identical one-mark multipliers on a neighborhood **iff** both projections agree. For the one-score multiplier alone only \(P_1\) must agree. This criterion uses the original formula, not a synthetic gauge estimator.

If projection enclosures are known, for instance the two projected values vary by at most \(\epsilon_0,\epsilon_1\) between two certified inputs, the exact log-multiplier difference is bounded by
\[
 \beta\,\mathrm{penalty}\big(|\cos(\omega z)-1|\epsilon_0+
                              |\sin(\omega z)/\omega|\epsilon_1\big).
\]
This is a pointwise bound for the one multiplier, not for any normalized label or integrated coefficient. Different bonds are absent from this multiplier, but not necessarily from the base likelihood normalization. Directions with several ordered noncommuting marks need the corresponding ordered projection family, not this one-parameter formula with a supposedly shared generator.

## Source-read decision at the first physical row

For one actual bond \(b\) and original coarse direction \(A\), require the pinned implementation or a provenance-verified whole-domain dependency map for its per-tag prediction and choice eligibility. The score's projected read set can be proved by a factorization of \(P_1\) through a candidate fine-link set at fixed tag \(t\) on every admitted input; for the full one-parameter multiplier verify both projections. A single certified pair of fields with identical retained reads and differing required projection falsifies the candidate set. Varying one link only is a useful probe on the full product, not a proof on disconnected constrained fibers. Keep tag creation/eligibility, original base weights, Schur inverse/transports/contact reads, all restore flags/copies and support conflicts when moving from the elementary multiplier to original label prices. The reduction offers a narrower exact request to the provider, not an assumption that these read sets are small or disjoint. No ordinary finite sample can prove the required factorization over Healthy without accompanying proof or verified code dependency.
