# Same-law signed marked-matrix sensitivity, beta=8, finite nodes only

Inputs: #160 84c45a38 local pinned receipt in /tmp/ward-pair-cancellation.qOgNrh, same 16 disjoint signed hot/cold lane pairs, both ordered terms, seven late checkpoints per lane and original three masses. The independent archive means (same cadence) and directed seed700050 whole-interval mark intervals are separate inputs, not competing estimators. Do not cross beta for the seed (its beta is 8).

Let a,b be original signed, normalized χ and T first moments, with raw ratio weight Z>0 only as observed at a target node. Let c,t be seed700050 marks (directed interval). At each node consider replacing each lane's field proposal by (1−ε) old + ε seed before multiplying by the original same raw importance weight w=Pf_m/|Pf_center|. Seed's positive w_m is a diagnostic calculation from recorded log-Pf. The signed first moments then have equivalent mixing weight p=ε w_m/[(1−ε)Z+ε w_m] after dividing by the new common positive observed Z. Rotate neither probe nor sign.

For independently drawn fields from the pooled law, determinant is
 D(p)=(1−p)^2(a∧b)+p(1−p)(c∧b+a∧t)+p²(c∧t).
For the fixed archived disjoint pair design, expanding each ordered wedge after replacing both lane means gives the same formula with first coefficient D_fix, the original receipt's degree-two paired sum divided by Z²; each lane appears once in each slot across both orders, so the mixed coefficient still equals c∧b+a∧t. These are not arithmetically the same finite estimand. No mixing of old and new pair means was used. B expansion uses T,S similarly. For D0<0<D_seed, write r=p/(1−p); the positive root of D_seed*r²+L*r+D0=0 is unique; use directed seed box corners for L range and D_seed interval separately. The Decimal replay is conditional on rounded archived first moments, not a whole-law proof.

Numerical nodes (left/center/right), signed mass p threshold intervals:
- Fixed pair design: [0.155649,0.155986], [0.155469,0.155807], [0.155290,0.155627]. Shared safe descriptive margin p<0.1552 at all three tested nodes.
- Pooled raw first product: [0.208711,0.209018], [0.208614,0.208921], [0.208517,0.208824].
- Mixed D coefficient strictly negative across all three, roughly −9.08e−6 to −8.78e−6, even though the new seed's own determinant is positive. Wrong linear pair-determinant substitution would indicate ~2.75% for the fixed pair case.
- Mixed B coefficient also strictly negative, roughly −4.3851e−4 to −4.3807e−4; all B coefficients negative at all three nodes, so this finite replacement cannot make an endpoint B bracket even past the D flip threshold. Because w_m nearly equals observed Z, ε thresholds here are numerically close to p; no estimate of actual law's atom weight or neighborhood mass follows.

For arbitrary normalized signed law drift, a sufficient conditional criterion is |ΔD|≤||a|| ||Δb||+||b|| ||Δa||+||Δa|| ||Δb||; each Δ mark can be bounded by signed TV-norm times uniform mark bound under one identical fixed-weight convention. Without certified support/tails, near-zero uniform lower, same-law drift or an interval coupling, neither this generic criterion nor the archive's atomic threshold implies physical interval negativity. In continuous Wilson Haar law, the literal point has measure zero; p is a hypothetical coverage or shift, not measured physical support. No new solver or sampling.


Portable no-mutation replay (stdlib only), from package directory:

  python -W error -B mix.py --paired fixtures/paired.json --marks fixtures/marks.json --directed fixtures/directed.json --seed fixtures/seed.json

All four fixture bytes are SHA-pinned before parsing; stdout only. #160 original split.py SHA 1fba4587100adc790211944928101d1a714763475d92d54673cfffce27baff13, paired fixture SHA 6f34b6f3dcb2aaf93716ae437cb7246afbdd1a0ac2c4e95fa0065452be83dea5. The same-cadence first-moment replay used ordinary binary64, unlike #160 Decimal reweighting; their observed Z agree within 1e−12, and neither receives a physical law coverage guarantee. Emitted crossing intervals are numerical inputs conditional on rounded archival baseline—not a directed statement about true mixing thresholds in the ensemble.
