# MassScalar verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e04d9169429048fb95d2a12aef0ef0ea1ce80e67) `e04d9169429048fb95d2a12aef0ef0ea1ce80e67`. The [#2691 input](../overlap_charged_wave_20261231/) has tree `1e14846561f1395f3d31a9988ecfc9dae2468634` at this revision. Its tree and commit were preserved by [#2693](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2693). The submission branches from `3b6f98858f73b4d504a2e1a9a61be60977de6a20`, where the locked inputs were checked again.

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

The [reproduction commands](README.md#reproduction) use [verify.py](verify.py) for the first build. Run each module with `-j1 --trust=0 -DwarningAsError=true`, at most four processes in parallel. The other build uses [repeat.py](repeat.py) in a second clean directory in a different topological order, one process at a time. Both reuse the verified external modules. All 25 new sources, objects and per-module reports agreed byte for byte. A joint import reproduced all 61 individual reports. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the types of the four retained inner projections against the corresponding fields of `HalfT`. Replacing `LocalT` by `HalfT` in the body of `LocalMultiplet` must recover the old body. This checks the coefficient types, order of quantifiers and the zero-energy restriction. The auditor then compares all other data projections, matches the existence and gap statements in pairs, and enumerates the data and estimate inputs for all four routes. [roster.py](roster.py) checks the resulting lists.

## Proof dependencies

[replay.py](replay.py) uses the repository's empty-kernel checker and the #2302 selector by @chidafenxiaogui-alt. It checks each group before replaying the union. The scalar argument excludes both multiplet records. The algebra, stress and defect computations exclude the old multiplet hypotheses. Restoration must use the underlying scalar computation, the all-label square and its polarization, the local charge computation, the tensor calculation, disintegration and the rank argument. It must avoid the previous construction, the gap, and the old proof of stress translations. Each of the four gap theorems must reach both the restoration and the previous completion theorem without using the previous estimate records or the map from them. Counts overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `scalar` | 46,844 |
| `algebra` | 57,866 |
| `stress` | 34,936 |
| `defect` | 26,722 |
| `restore` | 75,632 |
| `MassScalar.final_of_open_reduced` | 95,132 |
| `MassScalar.final_of_massless_reduced` | 95,154 |
| `MassScalar.final_of_open_averaged_reduced` | 95,175 |
| `MassScalar.final_of_massless_averaged_reduced` | 95,197 |
| All 61 roots with literal support | 95,251 |

The empty-kernel check accepted all 61 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
d49684087b74c146df08dff423a29f7781b651b5db1d3b0dff2da90bdc891202  MODULES.sha256
2de7a442d0b7de0b2b7982cbb47995b82a6accbfc9308dd9eed44d73a6c26448  axioms.json
e9468ebb0151155d129550ad81435c5f01903fa1feea15831cf98202ccbcaffa  VERIFIED.txt
587762d2d01a4bf26cc9ac48e900137bdb4d7ed0ea133cfb7d66cef49bf951a4  Joint.log
f71bd88c26b7cc465eeb32740a8207523e53c4ac587c37664e162af19e17f456  Scope.log
```
