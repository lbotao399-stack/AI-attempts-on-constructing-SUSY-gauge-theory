# Four-rung joint toron replica exchange
Finite 4^4 adjoint overlap, same beta6 augmented collar, all-axis AP fermions, periodic gauge. Uses exact-real reversible joint U,V toron update previously proved, outer dense spectral determinant MH, no stochastic determinant approximation. Floats not interval-certified, no physical κ, stationarity, continuum or score claim.

Four masses .2,.3,.4,.8, inserted .3 motivated by prior actual .2↔.4 lower exchange bottleneck. Starts retain final configurations from previous campaign IDs11 (tag1 at .2),9 (tag0 at .4),10 (tag2 at .8). Independent tag3 at .3 is new flat common-axis holonomy full angles [1.50,.50,.90,.30] radians plus independent link perturbations amplitude .00017 and independent site gauge scrambling. Initial V=I, strict support checked. New tag3 actual adjoint vector [-.326666,.693544,.181884,.883555], A_min=.2088849, H gap1.0452061, index0. Start geometries are not stationary.

    python -B joint_replica_four.py --passes 2 --steps 1000 --swaps 15 >joint_four_944831.jsonl

Independent seed944831, 2 epochs with 15 symmetric random-scan adjacent exchanges, exact 24-permutation conditional Gibbs heatbath, one 1000-step full determinant block per rung, then final 15 exchanges. Fixed pre-run collective toron probability .025 and full angle range .25. Two BLAS threads per dense spectrum. Record all acceptance decisions and repeat states with unique configuration ID origin; no lossy compression. Archive arrays numeric and allow_pickle=False. All 4 masses appear in same product target. Exact determinant swap acceptance and conditional heatbath generalize from 3 to 4 labels unchanged. Independent initial 24-assignment finite transition matrix check detailed-balance defect3.47e−18, stationarity1.39e−17; assignment masses range .01142–.09341. This verifies scalar transition arithmetic, not physical equilibration.

## Completed actual run
236.44s before optional readers. 56 exact trajectory events, 12 unique accepted configurations. 8/8 whole determinant blocks accepted, 8000 gauge-only moves, 97/192 provisional collective accepts. 38/45 swaps accepted. Actual adjacent pairs:
| pair | accept/trials | arithmetic mean of min(1,exp(logratio)) | min |
|---|---:|---:|---:|
|.2↔.3|18/20|.90284|.73686|
|.3↔.4|10/11|.90182|.67588|
|.4↔.8|10/14|.79141|.47040|

Combined lower 28/31 actual accepts (90.3%) vs preceding 3-replica unsplit .2↔.4 5/15 (33.3%). Different nonstationary start configurations and random paths mean this is suggestive not controlled equilibrium performance comparison. One complete mass-slot roundtrip tag1; other tags zero. Actual within-tag holonomy ranges:
| tag | μ1 | μ2 | μ3 | μ4 |
|---|---:|---:|---:|---:|
|0|.11599|.01067|.07587|.04281|
|1|.06723|.28829|.12550|.01731|
|2|.43885|.17355|.06963|.17942|
|3|.00556|.14162|.32232|.13176|

Tag0 genuine first-direction path .749649→.861496→.745503; tag1 second .303130→.591423→.381964; tag2 first −.029350→.409496→.209014; new tag3 third .181884→.166029→.488350. These are actual accepted gauge states per tag independently of swapping. Still no genuine multi-coordinate equilibrated chain or stationary precision. Final slot tags [3,0,2,1], config IDs [10,9,11,8]. All local index0, H gap≥1.00536; smallest eigenvalue A over all archived current/start states .04981707.

Independent audit_joint_four.py PASS 56 events, 12 unique configs: all numeric members CRC/no pickle, actual gauge support, repeated event IDs mapping, tags, adjoint holonomies, spectral log Pf matrices, exact 24-permutation probabilities, swap decisions, accepted local ratios. Not spectral recertification.

Spectral conditional Gaussian variance formula across 12 states (not observed stochastic gauge variance):
| target / bridge | relative variance range |
|---|---|
|0/.2|.01392–.16691|
|.2/.3|.02044–.10941|
|.3/.4|.03716–.11322|
|.2/.4 (unsplit)|.11628–.47979|
|.4/.8|2.32760–4.21655|

Analytic schedule insight: derivative of log Pf at mass m is (m/2) Σ(1−λ)/(m²+(1−m²)λ) for squared singular values λ. Swap log ratio equals integrated derivative difference between two configurations. Observed initial and early-four spectra cross-config derivative span ~7.05 at .2,6.07 at .3,4.50 at .4,1.72 at .6,0.126 at .8. Thus nonuniform mass spacing toward low masses is natural. This observation does not replace stationary thermodynamic-length calibration. No ESS inference.

Early actual accepted .2/.3 bare massless K–S readers IDs4 and5: CG converged (info0), D residual1.5971e−15 and2.2738e−14, norms1.8488e−8 and6.0293e−7, log massless ratio−3.62209 and−7.57617. Distinct gauge configurations, no physical coefficient conclusion.

Final four accepted-state readers:
| cid / mass | CG info | D residual | bare vector norm | log Pf0/Pfm |
|---|---:|---:|---:|---:|
|10/.2|0|5.691e−15|4.937e−8|−3.54694|
|9/.3|0|2.502e−14|8.643e−7|−7.59281|
|11/.4|0|2.389e−14|1.387e−7|−15.04787|
|8/.8|0|1.362e−14|1.685e−7|−50.66781|

Actual final unordered four-state set, exact 24-assignment Rao–Blackwell numerator/denominator arithmetic:
| mass | conditional denominator | norm of conditional bare numerator/denominator |
|---|---:|---:|
|.2|.0276559062|3.78749e−7|
|.3|.0003400964|3.52866e−7|
|.4|8.69157e−7|3.35701e−7|
|.8|1.34611e−22|3.18940e−7|
These are one-set conditional statistics and not stationary expectation estimates, despite closer values after conditional averaging. No physical Ward coefficient compared.
