# MarkedProduct verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1bd7ab601f4cf65986049b8d59d425b003907d65) `1bd7ab601f4cf65986049b8d59d425b003907d65`. The [#2691 input](../overlap_charged_wave_20261231/) has tree `1e14846561f1395f3d31a9988ecfc9dae2468634` at this revision. Its tree and commit were preserved by [#2693](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2693). The submission branches from `e04d9169429048fb95d2a12aef0ef0ea1ce80e67`, where the locked inputs were checked again.

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional twelve inputs each have an exact source and object manifest.

| Input | Modules | SHA-256 of manifest |
| --- | ---: | --- |
| [#2368](../overlap_energy_selection_20261231/MODULES.sha256) | 53 | `c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5` |
| [#2414](../overlap_charge_square_20261231/MODULES.sha256) | 22 | `e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e` |
| [#2463](../overlap_fixed_words_20261231/MODULES.sha256) | 47 | `d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb` |
| [#2510](../overlap_periodic_tests_20261231/MODULES.sha256) | 23 | `22bc168269186993a256d6b7184efcb6af4d66aeb28cafbcb411bde43696d948` |
| [#2528](../overlap_magnetic_vacuum_20261231/MODULES.sha256) | 31 | `ca3131d7639c679d9e402fb1d091f787176daea3433a66dc93c88f5654028486` |
| [#2545](../overlap_first_period_20261231/MODULES.sha256) | 20 | `760378c6e96f57591c11dee68bd21f5d092f92c354e4e034dbc2d3c62b36dd76` |
| [#2558](../overlap_real_slopes_20261231/MODULES.sha256) | 31 | `56e7b239f4eac7785bd0d04b4a85c9ff681a78df5b9d99108f9a8532f03947d4` |
| [#2591](../overlap_trial_shift_20261231/MODULES.sha256) | 41 | `499a0eac072a2194d9709c776d45c9ce6f1986df3ae2ad28e75bf6eea7d4e9ae` |
| [#2620](../overlap_vacuum_share_20261231/MODULES.sha256) | 32 | `b68d6f21433fa434a3443c0336a96283f8791e10ffe916293bbe6beb27e37d3c` |
| [#2651](../overlap_pressure_ratio_20261231/MODULES.sha256) | 36 | `6d98ad7a91d632918c489a322589306b5220cfbd5c22823354aeb25ecd427d2f` |
| [#2673](../overlap_sparse_running_20261231/MODULES.sha256) | 45 | `2e33db2cf8cdc263585313e59d4c022a4e69cd2746472c71700ddde7a1a36c92` |
| [#2691](../overlap_charged_wave_20261231/MODULES.sha256) | 42 | `2942472767ec8ff7acee76e251fadf74d32a3ed1e5d2e32409ecfc78194a9b8b` |

There are 3,621 inherited project modules in total. The other 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the twelve preceding source and object manifests.

## Verification

The [reproduction commands](README.md#reproduction) use [verify.py](verify.py) for the first build. Run each module with `-j1 --trust=0 -DwarningAsError=true`, at most four processes in parallel. The other build uses [repeat.py](repeat.py) in a second clean directory in a different topological order, one process at a time. Both reuse the verified external modules. All 30 new sources, objects and per-module reports agreed byte for byte. A joint import reproduced all 110 individual reports. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`.

[Audit.lean.in](Audit.lean.in) extends the [#2691 checks](../overlap_charged_wave_20261231/Audit.lean.in) of the four pairs of construction and gap statements and the retained fields. Specialize the new supplier with the same programme, moves, names and fields as `WaveData.charged`. Its type must be definitionally equal to the implication obtained by replacing `Pair` with `Original` inside the original quantifiers in the premise and leaving the conclusion unchanged. [roster.py](roster.py) checks the counts of the estimate fields and the data conditions for [all four routes](README.md#construction-and-gap).

## Proof dependencies

[replay.py](replay.py) uses the repository's empty-kernel checker and the #2302 selector by @chidafenxiaogui-alt. The growth proof must use the cut, weighted estimates and both placements, with no dependency on the preceding charged-wave packet. The finite and selected applications are checked separately. Both must depend on the actual growth proof. Neither can invoke the old product estimate, the odd column, the anomaly exclusion, the construction or the gap. The finite proof uses the original finite correlation and sum transport. The selected proof must use the layer limits, inverse action and calibrated errors, and avoid the finite comparison. The controls have a separate dependency check.

| Group | Constants in proof closure |
| --- | ---: |
| Local to product | 15,199 |
| Finite test | 46,514 |
| Selected test | 47,168 |
| Algebraic and cut controls | 14,263 |
| All 110 roots with literal support | 47,340 |

The empty-kernel check accepted all 110 roots. The [run](VERIFIED.txt) gives the individual counts.

## Input checks and digests

The first signature check did not elaborate because the telescope API in Lean 4.19 expects an optional natural number. The audit now passes `some 7`. On resumption I rechecked all 30 source matches, the 110 per-module reports and the joint list. The corrected signature comparison and all kernel checks then passed. Only the signature auditor changed. [VERIFIED.txt](VERIFIED.txt) joins the successful module and joint stage of the first run, the resumed checks and the last line of the separate serial run, with a note identifying the join. A clean run of the commands above checks the final version directly.

The joint and statement comparison logs are reproducible in the run directory.

```text
f16e42883e60adc78ccc61b47f213126c9022f61ed6717798c87deaaa202f71e  MODULES.sha256
5100ab95008124ce90891e4ad710c2cb298159a376c9e27af27abf5e6a9ec150  axioms.json
a19fc3938b1a93e3e82724f948b97444d1c7c2f25497b116c84dc7860701ead7  VERIFIED.txt
ec6f114ea01451eba16c05a0630844cc183c05aef5eef48c1db914859d697f57  Joint.log
42fd8fc28e61969962d1c737c0f2c273d1e8588dedfb5078bcae21020d3568e8  Scope.log
```
