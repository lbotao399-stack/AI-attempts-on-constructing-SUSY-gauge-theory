# Reversible toron proposals on the actual positive-mass overlap bridge

26 December 2026 UTC. Li Botao, operator. Research-only extension of `overlap_np_sparse_positive_bridge_dec26.md`. Same actual all-axis AP literal overlap and periodic gauge links, augmented convolution collar, positive m=.8 bridge, beta=6, finite-polynomial pseudofermion model. No score claim, no massless expectation or MCMC uncertainty inference. Main problem from the previous 4^4 pilot: overdispersed toron starts remained practically fixed despite whole-block determinant correction acceptance. This note supplies exact gauge-only proposal kernels, actual finite executions and limitations.

## 1. Three symmetric, reversible collective gauge moves

Write U for gauge links and V_p for auxiliary convolution variables. The exact gauge law G(U,V)=product e^(β Tr P/2) f(V_p) f(P^-1 V_p) is the same as previously pinned. No change of the gauge or fermion measure, and V is left unchanged during every toron move. Compute the entire changed plaquette product; accept min(1,G'/G), rejecting zeros of f. Positive matter action is **not** ignored: following the fixed-length random-scan gauge-only block, apply the previous outer pseudofermion MH correction exp(−Δφ†P(A_m)φ). Since the single gauge-only kernel is a mixture of individually reversible random-scan moves, its fixed power is reversible. That fact justifies the outer correction. Proposal axes below never use any link that they subsequently modify (except the first fixed-axis construction, which uses no link data).

**A. Direct coherent noncovariant move.** Pick direction μ uniformly, and R=exp(i θ n·σ/L_μ), where θ has a distribution symmetric under sign, n fixed σ3 with probability .8 or isotropic with probability .2, independent of U. Right multiply every μ-directed link by the same R. Conditional on μ,R, this is a product Haar-preserving bijection on all modified links, inverse R^-1 has the same law. Thus the gauge proposal is symmetric wrt Haar, although not gauge-covariant. It can efficiently move a commuting toron near the chosen fixed frame, but isotropic moves that tilt an initially small toron into an unrelated color axis can subsequently suppress coherent motion of other directions; arbitrary random local gauge frames may also impair acceptance. This does not invalidate detailed balance.

**B. Gauge-equivariant seam move.** Modify only μ-wrapping links from x to y=(x+μ) mod L. Let T_y denote a deterministic root-to-y path along nonwrapping positive-coordinate edges, unchanged during a seam update; use multiplier U'_xμ=U_xμ T_y† R T_y. Choose a common root frame axis from the unmodified transverse Polyakov loops: for ν≠μ compute H_ν at root, vector part a_ν^j=Tr(σ_j H_ν)/(2i) real (take real part numerically); choose largest invariant vector norm with deterministic tie-break. If noncentral (norm>1e-8), use a_ν/||a_ν|| with probability .8; otherwise or in remaining .2, isotropic fallback. θ is symmetric, R=exp(i θ n·σ) (full angle on the seam). Under independent site gauge transformations g_x, T_y→g_0 T_y g_y† and each root holonomy→g_0 H g_0†; its axis covariantly conjugates, isotropic fallback distribution invariant. Hence this map is gauge-equivariant. Its inverse uses same T and axis, both entirely from unmodified links; condition on the unchanged links and V, then right multiplication of modified seam link variables preserves product Haar and inverse R^-1 has the same conditional distribution. There is no proposal Jacobian hidden by a gauge-fixing guess. It leaves exact flat commuting plaquettes unchanged when R lies along their common color axis. On nearly flat fields the path curvature and seam-localized change can increase rejection.

**C. Gauge-equivariant distributed move.** For direction μ, each transverse layer t=x_μ has a root r_t (other coordinates zero). Compute transverse Polyakov loops H_{ν,t} for all ν≠μ at these roots using only non-μ links. Select one common transverse direction ν maximizing min_t ||a_{ν,t}||, where a denotes its invariantly normalized vector part (with deterministic tie-break). If all are noncentral, define n_t=a_{ν,t}/||a_{ν,t}||; they are separate local-frame axes. For destination y of each μ link, let T_y be a deterministic root r_{yμ}→y path within its **transverse layer**, thus entirely on unchanged non-μ links. Put R_t=exp(i θ n_t·σ/L_μ), U'_xμ=U_xμ T_y† R_{yμ} T_y for every μ link. θ symmetric. The branch/axis/transport information depends exclusively on unchanged transverse links, so inverse uses precisely the same choices with −θ. Conditional product Haar is preserved by these right multiplications and the sign-symmetric proposal is reversible, even if the axis selection is discontinuous across ties (selection unchanged by the move). Entire construction is gauge-equivariant because root loops select the same ν by invariant norms and T transports their covariant axes. In a flat commuting orbit, all layer axes align after parallel transport and the change spreads evenly along the cycle, preserving plaquettes exactly. In implementation this is the .8 branch when axes noncentral, otherwise adaptive seam fallback as B. The .2 branch uses isotropic seam. Fallback also depends only on unchanged data in reverse. This is not a state-dependent angle step or an uncorrected projection to a commuting orbit. Numerical group renormalization only prevents float drift; exact proof is for genuine SU2 variables.

The gauge-only probability mixture includes one of the collective moves with fixed probability .005, local link and V moves otherwise (except tiny global Haar proposal). The direction, signed θ, mode probabilities and axis rules are fixed before each update. Reversibility does NOT imply useful mixing; torons, action fluctuations, topology, auxiliary field relaxation, and determinant correction must each be monitored. In particular an adaptive axis determined by a modified link would require a different proposal-density calculation and is not used.

## 2. Numerical inverse/covariance audits

`audit_overlap_toron_seam_reversibility.py`: 96 checks on actual 4^4 near-flat link configurations and random independent local gauge frames. Coherent inverse3.38e−16, seam inverse3.14e−16, unchanged tree and axis exactly zero, transformed axis1.15e−16, transformed seam map4.74e−16, augmented log density ratio covariance1.37e−12, exact flat plaquette motion preserved to5.2e−16.

`audit_overlap_toron_distributed_reversibility.py`: 72 checks on similar actual 4^4 fixtures. Distributed inverse3.51e−16; axes and transverse links exactly unchanged; gauge covariance4.97e−16; weighted density ratio covariance1.37e−12; flat plaquette defect6.67e−16. These floating audits are separate from the mathematical Haar and conditional-inverse proofs, and no rounding bound on MH probabilities is certified.

## 3. Actual overdispersed positive-mass 4^4 diagnostic comparison

All runs: same m=.8 finite-polynomial target, n=3072, β=6, sign degree400, positive binomial degree31, exact-real stationary-model TV envelope4.28612e−11 from earlier memo (not certified floating or applied to current transient chains). Two seeds361 and913, 8 blocks×1500 local gauge-only trials per chain. Every block uses the actual outer pseudofermion correction; no uncorrected gauge-only result reported. Initial flat commuting toron angle0 or .37 by seed, tiny independent perturbations. Direct coherent uses the common chosen gauge frame; seam and distributed runs use independent random local gauge scrambling, with same physical overdispersed holonomies at start. Proposal |θ|≤.5. Gauge support exact, max observed chord<1/120. Archives preserve per-block U,V,φ arrays (no pickle), keys, shape, mass, beta and seeds. All runs only short transient diagnostics.

Commands (paths can be relative to the code in distribution):

    python3 -I -B -W error pilot_overlap_sparse_positive_bridge_toron.py --shape 4,4,4,4 --mass .8 --steps 1500 --blocks 8 --overdisperse .37 --toron-prob .005 --toron-step .5 --archive-prefix pilot_bridge_4444_toron_m08_seed
    python3 -I -B -W error pilot_overlap_sparse_positive_bridge_seam.py --shape 4,4,4,4 --mass .8 --steps 1500 --blocks 8 --overdisperse .37 --toron-prob .005 --toron-step .5 --gauge-scramble --archive-prefix pilot_bridge_4444_seam_m08_seed
    python3 -I -B -W error pilot_overlap_sparse_positive_bridge_distributed.py --shape 4,4,4,4 --mass .8 --steps 1500 --blocks 8 --overdisperse .37 --toron-prob .005 --toron-step .5 --gauge-scramble --toron-mode distributed --archive-prefix pilot_bridge_4444_distributed_m08_seed

| Move | Seed | toron accept/trials (gauge-only stage) | outer block accept | φ accept |
|---|---:|---:|---:|---:|
|Coherent|361|13/54 (fixed9/45, isotropic4/9)|8/8|5/8|
|Coherent|913|44/74 (fixed44/54, isotropic0/20)|8/8|7/8|
|Seam|361|12/51 (adaptive11/39, isotropic1/12)|8/8|8/8|
|Seam|913|11/62 (adaptive11/47, isotropic0/15)|7/8|6/8|
|Distributed|361|18/51 (aligned18/39, isotropic seam0/12)|8/8|8/8|
|Distributed|913|19/62 (aligned19/47, isotropic seam0/15)|6/8|6/8|

For clarity, gauge-only-stage toron accepts count provisional transitions, not necessarily retained after entire block rejection. The recorded holonomy traces below always use actual **outer-accepted** state (repeat old configuration on rejection).

The spatial/temporal fundamental traced Polyakov-loop average across base points is a gauge-invariant observable, but sign changes alone might be irrelevant to adjoint matter. Therefore compute direction-wise averages of the actual adjoint normalized trace, (4(tr_F/2)^2−1)/3 **per loop**, not square of the mean. Range across eight recorded outer states:

| Move | Seed | adjoint holonomy spans μ=1,2,3,4 |
|---|---:|---|
| No toron (previous pilot) |361|[4.30e−6,3.90e−6,4.94e−6,4.29e−6]|
| No toron |913|[1.58e−4,2.92e−4,1.40e−4,2.63e−5]|
|Coherent|361|[4.22e−6,4.66e−6,3.38e−6,.550]|
|Coherent|913|[.679,.413,.915,.419]|
|Seam|361|[.0437,.00581,.0125,.00290]|
|Seam|913|[.172,.137,.0927,.0108]|
|Distributed|361|[.154,.0900,.0371,.0499]|
|Distributed|913|[.127,.354,.253,.0464]|

This demonstrates genuine changes in adjoint holonomies, not mere fundamental-center flips. The simple direct move gives the largest excursion in aligned frame seed913, but seed361 gets substantially locked into the color axis produced by early isotropic acceptance, leaving three directions stationary. The gauge-equivariant seam increases mobility in arbitrary local gauge frames, with modest acceptance and small excursion. The distributed variant gives sizeable movements in every direction of the previously frozen first scrambled chain, and improves the seam on three out of four axes in the second. It is more robust as a gauge-covariant proposal, not uniformly better by all measures: the largest coherent aligned excursions are larger and distributed outer correction accepted 14/16 vs seam15/16. Fundamental final traces for distributed seed361≈[.9642,.99988,.9686,.9878] vs all≈1 start; seed913≈[.9265,.7904,.1715,.1211] vs [.9323,.7385,.4447,.09066] start. The chains still occupy different holonomy regions, and plaquette observables continue to drift. No inference about stationary expectations, autocorrelation times, statistical significance or physical κ. At most, this is a demonstrably working proposal move that changes a previously inaccessible slow coordinate. Mixing across moduli and topology, volume scaling and massless reweight remain unresolved.

## 4. Next step for genuinely useful gauge averages

Use the proven reversible distributed branch together with independent seam and local/gauge-only updates, and evaluate longer runs with fixed proposal schedule at each mass rung. Increase collective-move frequency or signed-angle range **only in pre-run tuning** with separate production settings; adapt within production only with a justified diminishing-adaptation theorem or additional target variables. Choose visits to different adjoint holonomy neighborhoods by geometry and compare independent overdispersed chain means and histories. Improve update of non-toron fluctuations (gauge-only HMC or multiscale blocks), quantify bridge overlap, include exact-exterior low blocks and positive high-subspace mass ratios from the earlier 2³×6 toron benchmark. A rigorous statistical guarantee still needs validated sampling or quantitative mixing/independent error envelopes, and a physical coefficient requires the common Ward normalization and defects. The proposal is a useful transport mechanism, not a substitute for proving or measuring those.

## 5. Exact artifact SHA256 receipts

Direct coherent:
- `pilot_overlap_sparse_positive_bridge_toron.py` `d5c4232174a020ed160eee62b7a549a26e39fe0d51595dba3ea3530a59eceb81`
- `pilot_overlap_sparse_positive_bridge_toron_4444_m08.jsonl` `df58b8453c4cf461b5ad377d1c03375400d0b7dae1e110c8a3242eeebdddc823`
- `pilot_bridge_4444_toron_m08_seed361.npz` `4cc1537ac4ffc62e6e189514295b415fe2be8bd092d81ee58ed527f63ce72d4d`
- `pilot_bridge_4444_toron_m08_seed913.npz` `dee1a9d793076fe4adaed6637a74097b9f6c49721db2702ce3c0d4a98aef5845`

Seam:
- `pilot_overlap_sparse_positive_bridge_seam.py` `6cf66ea09a244af51a4db4d9e3a088bc827168083a8fc8c3c34c81b91ab7cd76`
- `pilot_overlap_sparse_positive_bridge_seam_4444_m08.jsonl` `cb39f01f078f9854281133d65fa8d79c96d310f8ef50ce5c1a2ac7a2ed2e0eb9`
- `pilot_bridge_4444_seam_m08_seed361.npz` `0ec08e195ff76fab4fc3cede225c07c024033e1f54333dd54d3f8f7e67a7a9a1`
- `pilot_bridge_4444_seam_m08_seed913.npz` `20d2a519bbc5c3143a726af389193a87acacfd38024881baea83e9a7cb8a04f8`
- `audit_overlap_toron_seam_reversibility.py` `5b6c3702500eda830d9cbb6c371b387aebb3226cb1032e9f679b1708f5888556`

Distributed:
- `pilot_overlap_sparse_positive_bridge_distributed.py` `2c250e0add9bf499097a334b235bb62b8df5f952b9f6c0e05ec77835cc9028fe`
- `pilot_overlap_sparse_positive_bridge_distributed_4444_m08.jsonl` `0518a53938413ed064338a49db4b385de8da54fafad62c41fda822d59413850f`
- `pilot_bridge_4444_distributed_m08_seed361.npz` `a3c2053ae4d22cd7ec1ddc08c2c458eac505082de18203b6c643823bab8704e7`
- `pilot_bridge_4444_distributed_m08_seed913.npz` `bae8b62627368d5a40775860b934dd461b4d70b0f2fa293cf5a9d69a4a6a0b94`
- `audit_overlap_toron_distributed_reversibility.py` `393668ec03d1c3c06147dda15dd4cb429aafadf31b34cc0d2c246a897920f8a2`
