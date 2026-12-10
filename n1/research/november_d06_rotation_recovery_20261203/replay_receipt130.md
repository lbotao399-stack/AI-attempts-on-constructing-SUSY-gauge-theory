# R130 actual source replay and scoped mathematical review receipt

Original D06 Issue #300 / evidence PR #303; human Renko6626, native Dot Astra (root + independent research and review), no Codex or different-model-family scientific grade. Frozen base b835013528a4142b43483464586e2182f50dd30b, main observed 30547abd7e244914dc7db866fa854e93794b83bb; unchanged D06 criterion at 496b64b7c802cf87e13431a8b22630ea45a352a2. Review pairs: active strip, actual ungated conditional energies, literal reverse V near/hot reprice, electric midpoint orbit, directional phase, original Ward current, and second link score. Seven distinct native AI reviews at their stated exact scope, no external human review. No route/grade/credit/G change or full D06 closure.

The parent reconstructed the actual repository-relative replay layout from immutable base tree 5bdd7fa46b3cbc373e97c78fa6cdf5f3f4dab3c1. All required historical files were fetched from GitHub at the base commit and verified byte-for-byte by their git blob SHA, including archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md; no development-path alias files were needed. Same-round dependencies use exact final reviewed content. All new Python scripts ran in the actual task directory using `python -I -B verify_*.py` individually. All new Lean modules compiled separately using the installed Lean4.36.0/mathlib audit project with `lake env lean -t0 -DwarningAsError=true <absolute-file>`. Both commands used native Dot cloud, not Codex. The clean final runs exited zero (13 Lean files, 99 printed declarations, no warnings/errors/sorryAx; 15 exact Python checkers). Full finite verification below is limited to the arithmetic, algebra, native stencils and source checks stated in each proof; analytic/asymptotic mathematics is reviewed separately and not claimed end-to-end Lean formalized.

## New evidence blob manifest (excluding this receipt)

```
ba06410cd1fbf4211d1a2fc99c1533fe6a3c4c07  DenseOrbit130.lean
4ce20ec897627b09e1a67f6055243880a18912d1  DenseOrbitReview130.lean
efc8770f0c6351aa7dc84127312d6a9b4836ed2e  OrbitPhase130.lean
8f9ee7ed03e18c50ee06f941f0e7875bc71a5b7e  OrbitPhaseReview130.lean
9b6370387ce3d8cc264f4e47242b6edf3dc358d3  ReverseGate130.lean
5c25605257e0527c7309cc3e821f09888235be45  ReverseGateReview130.lean
c41ff5fc85f562549ff920f62659b2c98d08d8cd  SoftGate130.lean
4e56cc7807a1f542f496cb98a24c104c9fbadca1  SoftResponse130.lean
e7ead38e16f8919dbea7be5f94cb70b5d3868e72  SoftResponseReview130.lean
291d9ff5e772caa989aac98a5044385eb1638443  WardMiddle130.lean
35404a6ce5606bbad51ab9fd82475c69779b0e8c  WardMiddleReview130.lean
a33631e7d1e04be049e5c53c541ec7df46e37e2b  WardSecondReview130.lean
3f6a7f28a3c9650d8d616af23e82966e0f4e7638  WardSecondScore130.lean
2387c8c7e780e60bf45b1422bd8e43468b46aecf  dense_orbit130.md
8191e456dd553228a8b3d4a0df0ad96904d96c4e  dense_orbit_review130.md
bdfc6a7d8cc30253cd497f52114d7aaebe69416b  next130.md
901955f7e764add1cf44f205bf3e88c6b2dd140b  orbit_phase130.md
68b293bbf749968e0744ba0b7fb887bd4a5faa91  orbit_phase_review130.md
bb4e1890ae2722e526f450ccc87bf512fe5fa3f3  reverse_gate130.md
cb4b7b17b4c82987bf14a5dd808475801e02e898  reverse_gate_review130.md
aae4e7d0b04257f692db6771832032c8b73293f4  soft_gate130.md
313e15abae8a95c99af033ca1dbb79e9de4120f7  soft_gate_review130.md
166c4df2f8e82e7e1467b40d68e73bdcf364ef2f  soft_response130.md
199249863a4a289e010dd84a03e7b4549f853bc9  soft_response_review130.md
1649b70d5c2d5a9715dbf0623ad82a5414733748  verify_dense_orbit130.py
65185e02d75b4dca7bb4382b279e504b693d0e1b  verify_dense_orbit_review130.py
e7747ec47d7e62c7c3f289f3720d9eb63c8b2061  verify_orbit_phase130.py
252a9b29414954fab1fbadb987cdffac75d56f0b  verify_orbit_phase_review130.py
aecdfef424709150e9838c211bf67aeef180b6ae  verify_reverse_gate130.py
e424bbb9804de8b5fb1fa45d89bcffe9273619fa  verify_reverse_gate_review130.py
53f963190867051a895297caf50a24ec07c7dfd3  verify_soft_gate130.py
4e774dcbe09e6310e8b1737e2504d6d01ab818a6  verify_soft_gate_review130.py
c08222c34bc917fc9b1e3cd34025814323726cfd  verify_soft_response130.py
9cfce1066290f153a80731f283d343d28f8514a0  verify_soft_response_review130.py
01889202c6aaaa1d49f79af76171bd26f3d118ef  verify_ward_middle130.py
b070aa27c3a9ab50c858a266cd5bf727b3a7000b  verify_ward_middle_contact130.py
337e1846a50ce78c1f3ce783c190b5381b2bd99e  verify_ward_middle_review130.py
b212ef8de48b2958e85ef2bb92d890b993b224c6  verify_ward_second_review130.py
774b59fcee7427291e9487a692597815a4365f11  verify_ward_second_score130.py
b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f  ward_middle130.md
6b607e2a2c467129d75eeb6aae1445baf92ed1ac  ward_middle_review130.md
5235f1bed58469c335d40a745b39d7fff9d2d36d  ward_second_review130.md
9162b6e81279cf8e0eb2839332e5d56167f87305  ward_second_score130.md
```

## Strict Lean replay

```
=== DenseOrbit130.lean ===
'D06DenseOrbit130.orbitCauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbit130.successiveLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbit130.freshCount' depends on axioms: [propext, Quot.sound]
'D06DenseOrbit130.supportGuard' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbit130.phaseDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbit130.phaseShift' depends on axioms: [propext, Classical.choice, Quot.sound]
=== DenseOrbitReview130.lean ===
'D06DenseOrbitReview130.adjointDefectBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbitReview130.freeRosterExponent' depends on axioms: [propext, Quot.sound]
'D06DenseOrbitReview130.orbitMassCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbitReview130.orbitListCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbitReview130.conditionalCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbitReview130.listLeakage' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06DenseOrbitReview130.entropyPrice' depends on axioms: [propext, Classical.choice, Quot.sound]
=== OrbitPhase130.lean ===
'OrbitPhase130.conditional_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitPhase130.tagged_coherence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitPhase130.coherence_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitPhase130.moment_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitPhase130.weighted_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitPhase130.antipode_hard_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
=== OrbitPhaseReview130.lean ===
'D06OrbitPhaseReview130.orbitCorrection' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06OrbitPhaseReview130.aggregateCorrection' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06OrbitPhaseReview130.selectedEffectLower' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06OrbitPhaseReview130.weightedMomentUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
=== ReverseGate130.lean ===
'D06R130ReverseGate.young_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.real_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.complex_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.mark_radius_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.radius_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.high_branch_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.branch_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.branch_fugacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.length_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.cold_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.far_and_max_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.cheap_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseGate.gamma_improvement' depends on axioms: [propext, Classical.choice, Quot.sound]
=== ReverseGateReview130.lean ===
'D06R130ReverseAudit.angularLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseAudit.faceSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseAudit.radiusExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseAudit.coldFloor' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseAudit.branchPolyMonotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseAudit.separatePrices' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseAudit.selfBand' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130ReverseAudit.crossBand' depends on axioms: [propext, Classical.choice, Quot.sound]
=== SoftGate130.lean ===
'D06R130SoftGate.gated_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.gated_score_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.gated_score_diff_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.weighted_contrast_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.gate_energy_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.two_observation_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.relative_loss_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.square_density_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.two_log_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.rare_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.robust_rate_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.eight_moment_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftGate.physical_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
=== SoftResponse130.lean ===
'D06R130SoftResponse.left_inner_facing' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.right_inner_facing' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.strip_separator' depends on axioms: [propext, Quot.sound]
'D06R130SoftResponse.inert_midband' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.strips_disjoint' depends on axioms: [propext, Quot.sound]
'D06R130SoftResponse.cancel_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.covariance_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.variance_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.odd_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.two_way_covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.odds_covariance_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.two_strip_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.variance_split_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponse.observed_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
=== SoftResponseReview130.lean ===
'D06R130SoftResponseReview.reverse_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponseReview.harmonic_risk' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponseReview.marginal_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06R130SoftResponseReview.full_layer_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
=== WardMiddle130.lean ===
'WardMiddle130.tFsubL' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddle130.avgMulDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddle130.cancelElectricCross' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddle130.jensenPair' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddle130.avgScalarSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddle130.middleTimeExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddle130.fourTerms' depends on axioms: [propext, Classical.choice, Quot.sound]
=== WardMiddleReview130.lean ===
'WardMiddleReview130.literal_collision' depends on axioms: [propext]
'WardMiddleReview130.reflected_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddleReview130.laplacian_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddleReview130.hard_pivot_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddleReview130.sinh_sq_from_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardMiddleReview130.extra_time_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
=== WardSecondReview130.lean ===
'WardSecondReview130.score_resolve' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondReview130.haar_sum_cancels' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondReview130.cube_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondReview130.bond_even_before_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondReview130.local_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondReview130.high_gap_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
=== WardSecondScore130.lean ===
'WardSecondScore130.score_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondScore130.Haar_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondScore130.bianchi_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondScore130.mixed_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'WardSecondScore130.higher_difference_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
ALL LEAN DECLARATIONS PASS
```

## Exact replay

```
=== verify_dense_orbit130.py ===
PASS 6 source pins; 125 exact adjoint curvature identities; 3500 SU2 normalized symmetric-power column identities; 1352 triangular fresh-face reverse elimination guards; 792 actual geometric roster shifts; 192 scalar phase identities and 340 orbit-character/diagonal-observable tests.
=== verify_dense_orbit_review130.py ===
PASS 7 immutable inputs; 3025 exact SU(2) S^3 Haar orthogonality integrals; 9 directional tree/exponent counts, 8112 irregular triangular elimination steps, 792 periodic full-roster shifts; 44 positive even C4 orbit-pinching and phase-shift states; 3450 noncommuting list leakage and 920 postselection cap fixtures.
=== verify_orbit_phase130.py ===
PASS 5 exact pins, 2112 exact noncommuting angular/regular Fourier checks, 288 real spatial shift/AP geometry checks, 1188 nonnegative screw antipode guards.
=== verify_orbit_phase_review130.py ===
PASS 7 immutable inputs; 72 genuine noncommuting angular pairs; 18 exact symbolic entropy chains, 36 same-orbit angular log-trace identities, 1728 traced C4^3 Fourier directional blocks; 216 full weighted cq reference KL identities and aggregate correction identities; 270 bounded translation postselection checks; 16 exact half-N counterdiagnostic checks.
=== verify_reverse_gate130.py ===
PASS 15 frozen actual inputs; 3721 exact Young and 1003 branch monotonic/fee guards; 9 native NB anchor and 10 two-leg count guards; 1800 exact real noncommuting SU2 square-PW hot/cold partition checks, 3000 cheap true-band spend tests. New gamma within rational [0.001695952274766, 0.001695952274767].
=== verify_reverse_gate_review130.py ===
PASS 21 pins; 1600 layer/cost guards, 7 large-J cases, 80 independent NB length counts, 275 exact radius decompositions, 3108 quaternion martingale/seam-order identities, 24 full torus incidence tests, 367 floor/saturation cases, 300 true cubic strand cross-spend rows.
=== verify_soft_gate130.py ===
PASS 5 immutable actual pins; 180 complex conditional gate/score fixtures including 705 exact zero/one gate fibers, 5760 powered rational q-moment/variance inequalities (q=4,8,16,32), 30 positive nested chain endpoint/relative-loss checks, 40 joint observed-mass prior/score-tilt checks, exact rare exponent and robust-rate threshold.
=== verify_soft_gate_review130.py ===
PASS 6 source pins, 1512 exact gated/ungated conditional q=8 comparisons, 22985 zero-support fibers, 360 per-mass-normalized joint score-square TV diagnostics, 432 projection chain telescopings, exact physical exponent guards.
=== verify_soft_response130.py ===
PASS 6 source pins; 20 true collar/strip geometries 160448 complete support windows incl wrap; 544 AP midpoint reflection/store checks; 5 exact local Gibbs hidden-state fixtures; 80 true marginal likelihood derivative/price tests, 5 strict observed-variance gains, 7808 genuine inert bit edits and 20/40 paired/fixed orbit checks.
PASS 7680x7680 original all-AP realified Wilson integer stencil, 3840 positive exact SU2 plaquette gates, 160 genuine reflected link edits (8 AP-wrap edges); exact d=6,r=3 mixed action difference zero for deep separated mass profile but nonzero for near profile.
=== verify_soft_response_review130.py ===
PASS 7 exact frozen pins; 389760 cyclic support-pair guards, 3000 arbitrary short local windows, 31808 actual doubled AP midpoint/sign cases; 9216 observed-good support/inert/active checks, 288 rational marginal derivative and reciprocal likelihood identities, 18 posterior variance decompositions, 18 strict hidden-to-marginal gains; 960 inert edits with genuine density changes.
=== verify_ward_middle130.py ===
PASS 972 actual four-clover leaves, 5832 original directed Wilson link-force derivatives, 1944 exact six genuine cube path-product and Bianchi chord guards; 324 local full E14 gauge decomposition and source-force checks.
PASS 1944 independent real-rational original per-plaquette chord endpoint certificates (R).
PASS 972 literal original Ward current splittings; 972 shifted-edge distinctness; 324 temporal diagonal decompositions, 5184 transported Jensen identities, 729 extra-weight guards; 34 actual SU(2) weak-field jet/axis parity tests; 40 exact relative two-sided placement identities.
=== verify_ward_middle_contact130.py ===
PASS {'ratio': 1728, 'recurrence': 576, 'transport': 288, 'adjacent-cut': 2592, 'same-centre': 64, 'nonzero-contact': 64}
=== verify_ward_middle_review130.py ===
PASS independent 12 pinned bytes; 250 actual later endpoint and repeated-trace checks; 18 actual weak-link cube/periodic parity jets;  64 relative collision tests ( 64 nonzero); 512 centered temporal reflection and hard-pivot identities.
=== verify_ward_second_review130.py ===
PASS independent second score: 7 pins; 2304 true link force components; 768 direct contracted Haar sums; 4608 seamed adjoint endpoint tangents; 768 actual cube identities; 768 Bianchi square expansions; 768 same future cut edge rosters; 256 full diagonal score/Haar identities; 1331 weighted thermal inequalities.
=== verify_ward_second_score130.py ===
PASS 972 actual four-clover leaves, 5832 original directed Wilson link-force derivatives, 1944 exact six genuine cube path-product and Bianchi chord guards; 324 local full E14 gauge decomposition and source-force checks.
PASS 1944 independent real-rational original per-plaquette chord endpoint certificates (R).
PASS 7 pinned actual inputs; 972 full true B own-link Haar divergences and 972 actual force pairings; 972 genuine score-sign checks; 972 noncommuting cube-to-electric square identities and 972 four-edge guards; 324 full current identities; 1152 rational weighted DC bounds.
ALL EXACT CHECKERS PASS IN ACTUAL REPOSITORY LAYOUT
```

## Scope checks

The actual November QCD pinned Priced bundle, its q<1 and clouded positive definiteness prerequisites, inverse/log trace and ordered labeled chain theorems were read at their exact cited lines in next130.md. No new actual common weighted Schur contraction or closure of tuned continuum/D10. The latest donor PR #268 overlap patch positive spectral majorant remains an overlap-only conditional local certificate with low spectral leakage/occurrence unproved; no source transfer. D06 remains open at its existing assessed partial grade. Main and other task scopes not edited.
