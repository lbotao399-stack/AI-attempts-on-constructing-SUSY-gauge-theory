# Independent enlarged holdout m=.25 seed944868
Finite 4³×6 adjoint overlap, beta6, all-axis AP, periodic gauge, same exact joint U,V toron proposal and spectral determinant MH. Independent exact flat commuting holonomy [1.2,.2,.6,1.4] plus random site gauge scrambling. Analytic initial spectrum as prior verified charge-shifted AP formula. Fixed .2 full angle, p=.03, 1000 gauge steps, one outer determinant block. No stationary or physical κ claim.

    python -B larger_bridge.py --seed 944868 --mass .25 --holonomy 1.2,.2,.6,1.4 --steps 1000 --angle .20 --toron-prob .03 >larger_944868.jsonl

Actual accepted result: 24/31 provisional collective accepts (24/24 distributed aligned); outer spectral MH accepted logratio+.0570166196 vs logu−.41340630. True adjoint holonomy [-.158262,.947374,.574905,-.294815]→[-.085237,.986231,.539843,.058729], μ4 displacement .353544. Initial squared singular min .1899727→.2172080, Hgap1.0433945,index0, max plaquette chord.00230873. Gauge/dense spectral block124.27s, literal bare JΛ/derivative/oldKS readers completed132.85s. Actual independent gauge-scrambled configuration contains interacting gauge fluctuations; no equilibration, started exactly flat.

Archive CRC/no pickle/support, exact proposed accepted U,V,A and actual determinant arithmetic independently audited. Reader relative D residual3.439e−16, center same-chirality defect1.554e−15; 10 separated pairs concatenated JΛ norm7.75689e−8 (individual4.972e−9–4.765e−8), derivative .02910659045 (individual1.686e−5–.02049337), oldKS5.04540e−8. Raw complex scalar train y0 residual.994395, heldout y1 .910615, best all .871384; no physical matching inferred.

Immutable accepted state snapshot larger_charge_neutral_input_944868.npz for genuine charge/neutral paired source computation (same profiles/field order and full/conditional connected/local disconnected decomposition as LARGER_CHARGE_NEUTRAL.md). Running:
    python -B charge_neutral_readers.py --archive larger_charge_neutral_input_944868.npz --ids 1 >larger_charge_neutral_944868.jsonl

## Finite flat-toron source baseline
Analytic AP charged-shifted centered propagator with color projectors (1,±i,0)/sqrt2 and neutral third. Independent prior exact comparison to literal dense flat 2^4 P all site blocks passed8.88e−16. At continuum free common-color convention, ||neutral fixed cross matrix||_F/|B21|=2: symbolic t(z)t(z)†=|z|²I and Wick signs from prior check. At finite AP 4³×6 commuting toron geometry, analytic concatenated same profiles:
| mathematically flat start | charged B21 norm | neutral full norm | neutral/charged |
|--|--:|--:|--:|
|tag1 h=[1.5,.5,.9,.3]|.00369484910|.00722896197|1.9564972|
|tag2 h=[.4,1,.5,.8]|.00355921055|.00707714698|1.9884036|
|new h=[1.2,.2,.6,1.4]|.00364418105|.00719996442|1.9757428|
Flat local disconnected exactly zero by charge/momentum symmetry (numeric ~1e−32). Actual gauge-sampled raw profile norm ratio may deviate from 2 already due finite geometry and holonomy, so percent deviations cannot be called nonperturbative corrections. No comparison at fixed physical h/volume in continuum. Store full complex free finite profiles.
    python -B flat_charge_neutral_baseline.py >flat_charge_neutral_baseline.jsonl

## Completed independent accepted neutral source reader
Actual accepted config1 of seed944868 was read independently with dense literal centered overlap on same ten separated profiles as the on-the-fly reader. Runtime150.53s; rel D solve residual4.019e−16, same-chiral defect1.776e−15, selected block skew defect1.221e−15. Raw concatenated norms B21 .003578631240, B12 .003578612337, B11 1.821e−31, B22 1.928e−34. Neutral full .007009830330, fixed gauge cross .007009830330, local disconnected norm2.5363e−12, local onepoint norms2.8468e−6/2.8145e−6. JΛ7.75689e−8, oldKS5.04540e−8. Comparison with independently earlier larger-bridge reader on same U: all complex JΛ, oldKS and B21 profile entries identical (max discrepancy0). Raw neutral full/cross/disconnected algebra checked separately profile-by-profile. Actual raw neutral/charged Frobenius norm ratio1.9588021 versus initial analytic flat same geometry1.9757428; accepted holonomy also moves, so this is not an isolated interaction or NP correction. Actual configuration sampled at only one whole accepted block, no gauge ensemble or stationary precision claim.

    python -B charge_neutral_readers.py --archive larger_charge_neutral_input_944868.npz --ids 1 >larger_charge_neutral_944868.jsonl
Input immutable and exact original proposal/accepted arrays in main archive. No source normalization, physical κ or score inference.
