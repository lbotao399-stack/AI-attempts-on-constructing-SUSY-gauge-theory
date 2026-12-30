# Joint-transport replica campaign, three masses and an independent third geometry
Finite all-axis AP 4^4 adjoint overlap, beta6, periodic gauge fields, unchanged convolution collar. Same exact-real gauge-only reversible proposal plus dense determinant MH and exact permutation exchange. All arithmetic floating and not interval-certified. No stationary, continuum, normalized κ or score claim.
Start tags0/1 from ladder_36102 last and joint_toron_812946 last. Tag2 freshly constructed in a fixed common color frame with full commuting toron holonomy angles [.90,1.10,1.30,1.20] radians, tiny independent link noise .00017 then independent site gauge scrambling. Auxiliaries V=I initially, support checked. Tag2 deliberately probes a distinct spectral/holonomy neighborhood, not a stationary sample. One fixed run seed944827; 3 epochs, each 8 adjacent random-scan exchanges, 6-permutation heatbath, and 1200-step determinant-corrected joint U,V block per mass; finally 8 exchange trials. Fixed toron proposal .025 probability and signed full angle .25. 2 BLAS workers per dense spectrum. Archive contains unique accepted configurations, and exact event_config_ids mapping every repeated or swapped state to its arrays; repeats are retained as events, not silently omitted. Final sparse bare massless K–S reader per mass only when nonsingular, no kernel regularization.
  python -B joint_replica_long.py --passes 3 --steps 1200 --swaps 8 >joint_replica_944827.jsonl

## Optional exact Rao-Blackwell replica estimator
At stationary triple product target, condition on the unordered configuration multiset x=(x1,x2,x3), including auxiliaries. Let p(π|x)∝exp[Σ_i ℓ_i(x_{π(i)})], ℓ_i=log Pf_i, finite 6 permutations. For any scalar or source-ordered polynomial numerator N_h at target mass0,
    D_a(x)=Σ_π p(π|x) Pf_0(x_π(a))/Pf_a(x_π(a)),
    M_a(x)=Σ_π p(π|x) N_h(x_π(a))/Pf_a(x_π(a)).
These are exact conditional expectations of rung-a single sample denominator/numerator. Hence E[D_a]=Z0/Za, E[M_a]=I0(h)/Za, and ratio of expectations is massless expectation (finite-sample ratio generally biased). Conditional permutation averaging needs no unknown partition ratios, is variance-reducing in the ordinary one-sample L² sense when finite, and exploits all replica configurations. Time-correlated Markov chain asymptotic variance is a separate question: no general reduction from conditioning alone without further dynamics argument. Singular Pf0=0 configurations require the full centered exterior polynomial N_h, not multiplying Pf0 by an inverse. Current numerical reader used only on nonsingular states. This construction cannot validate equilibrium or physical Ward-normalized operator κ.

## Completed actual results
45 trajectory events (including repeated states); 12 unique accepted configurations. 9/9 full determinant blocks accepted, 10800 gauge-only trials, 148/258 provisional collective accepts. 19/32 exchange accepts (.2↔.4 5/15, .4↔.8 14/17); tag0 one full .2→.8→.2 label roundtrip, others zero. New overdispersed state made lower-rung exchange harder. All local index0, smallest observed A eigenvalue .04981707, H gap1.0030046. Trajectory took 311.68s before final bare readers. Independent replay checker audit_joint_replica.py PASS: all event IDs and repeats, ZIP CRC, numeric non-pickle arrays, actual U,V support, logged logPf matrices recomputed from eigenspectra, adjoint holonomies, exact conditional permutation probabilities and local/exchange acceptance arithmetic. This does not recertify spectral floating error or give a confidence interval.

Within-tag adjoint holonomy spans (not slot/label jumps):
| tag | μ1 | μ2 | μ3 | μ4 |
|---|---:|---:|---:|---:|
|0|.26210|.05307|.08178|.02794|
|1|.35096|.21035|.04159|.00526|
|2|.58084|.24650|.09302|.34805|

First direction trajectories on distinct accepted configurations:
- tag0 .946535→.684436→.925252→.749649;
- tag1 .840334→.489375→.830091→.622491;
- tag2 .181862→.300179→.551488→−.029350.
Thus first-coordinate excursions and returns occur on actual changing gauge states. Other coordinates remain less mobile, no equilibrium inference or independent sample claim.

The 12 spectral configurations give exact formula (evaluated floating) conditional Gaussian variance ranges:
- .2→0: .01361–.16691;
- .4→0: .21658–1.50858;
- .4→.2: .11411–.47979;
- .8→.4: 2.29396–4.21655.
These are only conditional estimator variances, neither gauge variance nor ESS. The new lower-spectrum region demonstrates prior narrower variance bound was not uniform. Actual deterministic spectral reweighting has no conditional Gaussian noise but still depends on full gauge mixing.

Counterfactual exact scalar acceptance evaluation on same 15 attempted .2/.4 ordered pairs gives mean/min .55771/.30238 for actual mass pair; same states assigned .2/.3 yield .72839/.51346 and .3/.4 .74832/.58890. This motivates testing an extra .3 replica (not an estimate of actual .2/.3 or .3/.4 equilibrium acceptance). Conditional permutation RB check on initial trio: slot .2 state probabilities [.59909,.26652,.13439], weights Pf0/Pf.2 [.0336037,.0239743,.0139855], conditional denominator .028400723, assignment variance4.9366e−5; independent marginal and full six-term computation agree to3.47e−18.

Early bare massless K–S reader checks on accepted configurations IDs3 (tag2 sampled .2) and4 (tag0 sampled .4) are archived: CG info0, D residuals8.73e−15,2.17e−14; reader vector norms4.275e−8,4.845e−7; massless log weights −3.97515,−13.31138. New geometry is almost flat initially, thus bare source amplitudes differ. Gauge-rotate actual 4^4 old archive independently: sparse K–S covariance discrepancy5.08e−20 absolute,1.72e−13 relative; solver residuals2.66e−14 each. No physical matching inference.

Final three readers completed at total wall343.24s; slot .2 ID11/tag1, .4 ID9/tag0, .8 ID10/tag2. All CG info0; D residuals2.066e−14,1.614e−14,5.815e−15; bare vector norms1.629e−7,7.635e−7,8.803e−8; log massless weights −3.82722,−13.30437,−52.13990. Final triple exact conditional-assignment probabilities and denominator/ratio norms:
| rung | probabilities over final ordered states | conditional denominator | norm of single-triple conditional bare numerator/denominator |
|--|--|--|--|
|.2|.24843,.61886,.13271|.02761785|5.69829e−7|
|.4|.38813,.25333,.35854|7.01697e−7|4.63412e−7|
|.8|.36344,.12781,.50875|9.41178e−23|4.40854e−7|
These are different conditional state-set statistics, not three massless expectation estimates or controlled evidence of equality/difference. No reported ESS, stationary standard errors, or κ.

Additional optional centered V transport V'=P'^(1/2) P^(-1/2) V preserves W=P^(-1/2)V exactly, with same Haar and gauge covariance proof. 2×64 fresh fixed-state paired probe at angle .5 (seed812947) gave 22/64 and19/64 identical accept decisions for existing midpoint vs centered variant, density-log difference within [−.00475,.00913] and W-preservation defect≤1.0e−15. No immediate advantage of changing kernel.
