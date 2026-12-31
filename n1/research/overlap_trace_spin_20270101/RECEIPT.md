# TraceSpin verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Branch base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/4c4586afa8050f4079aa398b23e4461f1712df44) `4c4586afa8050f4079aa398b23e4461f1712df44`. The two runs used the same locked inputs before the publication branch advanced from `27dad4b552bd66ba88cf5ba5816159ddb0d8491e`. The source checks passed again on this base. The [#2718 input](../overlap_mass_scalar_20270101/) has commit `b38fb231a1d035cefd3827d9dfc41ebeff43b6d4` and directory tree `9fc24e9c19fefaa7541edf8019b6d3d8fb2de007`. This tree was preserved at merge `97f20c30149f6f52a6aa94c7a9012d4e21b5d60d` and on this base. The prior kernel receipt is [here](../overlap_mass_scalar_20270101/RECEIPT.md).

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional thirteen inputs each have an exact source and object manifest.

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
| [#2718](../overlap_mass_scalar_20270101/MODULES.sha256) | 25 | `d49684087b74c146df08dff423a29f7781b651b5db1d3b0dff2da90bdc891202` |

There are 3,646 inherited project modules in total. The other 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the thirteen preceding source and object manifests.

## Verification

The [reproduction commands](README.md#reproduction) use [verify.py](verify.py) for the first build. Run each module with `-j1 --trust=0 -DwarningAsError=true`, at most four processes in parallel. The other build uses [repeat.py](repeat.py) in a second clean directory in a different topological order, one process at a time. Both reuse the verified external modules. All 23 new sources, objects and per-module reports agreed byte for byte. A joint import reproduced all 72 individual reports. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`.

[Audit.lean.in](Audit.lean.in) compares the three retained equations with the projections of `MassScalar.LocalT`. Replacing `ThreeT` by `LocalT` in the body of `ThreeMultiplet` must reproduce the previous coefficient, energy and selection binders. The test then compares the remaining data projections, every consumer and the leaf and data lists of the four routes. [roster.py](roster.py) checks the resulting reports.

## Proof dependencies

[replay.py](replay.py) uses the repository's empty-kernel checker and the #2302 selector by @chidafenxiaogui-alt. The doublet, conservation, separation and algebra steps have individual checks. The trace proof must reach their underlying lemmas and the mass scalar proof. It must avoid the projection of the old trace, the supplied choice of numbers, full current variations, the construction and the gap. Each of the four gap proofs must reach both restoration theorems and the original completion without relying on the previous estimate records or their projections to the new ones. The checks inspect transitive dependencies of types and proofs. Counts overlap.


The first development signature supplied the entire `Action.Supplied` record to the algebra step. This brought `CurrentVariationsT` into the type closure through the unused choice of numbers and the audit rejected it. The published `implement_at`, `early` and `restore` take only the statement of the charge choice. [Programme](TraceSpin/Programme.lean) projects this choice when invoking `restore`. Both builds and the checks below refer to these revised signatures. The exclusion of `CurrentVariationsT` in the early steps remains in force.

| Group | Constants in proof closure |
| --- | ---: |
| `doublet` | 37,562 |
| `conservation` | 26,809 |
| `separation` | 45,488 |
| `algebra` | 54,972 |
| `trace` | 74,791 |
| `TraceSpin.final_of_open_triple` | 95,247 |
| `TraceSpin.final_of_massless_triple` | 95,269 |
| `TraceSpin.final_of_open_averaged_triple` | 95,290 |
| `TraceSpin.final_of_massless_averaged_triple` | 95,312 |
| All 72 roots with literal support | 95,366 |

The empty-kernel check accepted all 72 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
d436c38e365553971a89479cc47358a7b479026aa94d13db794cadcfd0e940b3  MODULES.sha256
a7c3135fe9562db1505e0da1253960cd08a6faaa725abf1920ce825d53437379  axioms.json
10e8c81933dd7c5b0999b703e6c553a927deb9bce72d4e5a23535f016fb0823b  VERIFIED.txt
b47bcaee1b322d5821a510afdc8ffcd61964850bad20d49ebb2453e6fe5423ee  Joint.log
e9572dae25ec7da18ad052eb2144a9582cae63efe75e091a5575ae7a6969b4e9  Scope.log
```
