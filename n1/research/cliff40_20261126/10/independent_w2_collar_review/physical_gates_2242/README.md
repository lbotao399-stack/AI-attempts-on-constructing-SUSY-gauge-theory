# Physical probe compression, source preservation and exact local operations

Independent scope only. No new sample draws, physical RG closure or scoring promotion.

- [B08 48→16 pilot](b08_pilot/PILOT.md): keep fine t=16 and exact [15,16,17] source stencil. First-step nonprimary integration is possible as a bounded design; the authenticated body still gives only a one-sided contrast and no next integer L3 block or original 16-side Ward stencil.
- [B08 actual archive replay](b08_archive/proof.md): original magnetic t=2 T+S is recoverable. Four-origin near-zero resident and reweighted endpoint readouts have the same descriptive sign; heavy same-mass chains disagree. Only the full original-law integral obeys the t1 AP reduction; not individual rows or these estimates.
- [C15 native two-level transport](c15_transport/c15_w5_tag_conditional_transport.md): after fixing fine U,V, the all-tag endpoint graph gives an explicit Dobrushin shell sum. A complete same-law cumulant still includes an outer fine-field covariance independent of this inner contraction; no W5 smallness certified.
- [C16 full probe reduction](c16_probe/C16_NATIVE_NOISE_PROJECTOR.md): 21 real rows yield two scalar observables on the actual predictor plus the whole-coarse-law score. The exact matrix has 77,476 ordered nonzero off-diagonal entries, preventing a universal per-link reduction. Actual same-law moments and its physical coupling match still absent.
- [C14 correlated positivity correction](c14_repair/E07_LOCAL_CORRELATED_REPAIR.md): endpoint-star Gauss-selective repair exactly clips the bare physical negative spectrum at sharp operator cost. It changes the target law; neither unmodified D4 nor the dressed error is inferred.
- [E07 odd screw](e07_odd_screw/README.md): true full versus reduced skew Pf agree in modular arithmetic on the original N=2 fixture under AP/P boundary conditions. Analytic odd dimer elimination must preserve direct even seam and three-hop correction. No N=6 factor or integrated trace measured.

Replay [primary outputs](replay.txt), [archive sums](b08_archive/replay.txt), [48→16 geometry receipt](b08_pilot/replay.json) and [C16 receipt](c16_probe/project_native_noise.json). E07 NumPy command: `python3 -B -W error e07_odd_screw/check.py e07_odd_screw`; original input files are digest-pinned and included.
