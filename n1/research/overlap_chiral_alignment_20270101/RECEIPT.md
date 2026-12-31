# ChiralAlignment verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Branch base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7ef770e21c666f304ff4716f41a3a1040501d23c) `7ef770e21c666f304ff4716f41a3a1040501d23c`. [#2746](../overlap_axial_current_20270101/) has commit `c41b8294e999a7c6a8ddb31fcfb28052f58692a2` and tree `6076343a7c896d57974e16f16245d07edac8e394`. The tree is identical at merge `af7c03c7334905f6deda059921ce0d2b566961a2` and at this base. The verification ran on the same sources at `9b176ad3c96802f04c75d884dcd037889d686a73`. After the fast-forward to the branch base we rechecked both source locks and compared all sixteen packet directories for changes. See [the prior verification](../overlap_axial_current_20270101/RECEIPT.md).

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional sixteen inputs each have an exact source and object manifest.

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
| [#2732](../overlap_trace_spin_20270101/MODULES.sha256) | 23 | `d436c38e365553971a89479cc47358a7b479026aa94d13db794cadcfd0e940b3` |
| [#2746](../overlap_axial_current_20270101/MODULES.sha256) | 32 | `6e884cd4cddfd6384bcc45636a7593587b1d70da146b9b0e3807b38dca4a6e63` |
| [#2334](../overlap_lattice_symmetries_20261231/MODULES.sha256) | 17 | `cf3827ef9d9c3c4c98ebadc89f163cd5b20d3e5e2be79a8cc6a8483ac4d87165` |

There are 3,718 inherited project modules in total. The other 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the sixteen preceding source and object manifests.

## Verification

The [reproduction commands](README.md#reproduction) use [verify.py](verify.py) for the first build and [repeat.py](repeat.py) in a separate directory with serial compilation in reverse topological traversal of the entry list. Both use `-j1 --trust=0 -DwarningAsError=true` and reuse the locked external modules. The commands give a full clean reproduction from the final sources.

The two builds agree byte for byte on all 42 triples of source, object and individual report. The first also rebuilt the joint import and checked all 144 reports against the individual ones. Only `propext`, `Classical.choice` and `Quot.sound` occur. Both runs compiled just this packet. We reused the inherited objects after checking the listed inputs.

[Audit.lean.in](Audit.lean.in) checks the calibrated test down to its fixed probe, relative tolerance, positive floor and ordered frequent samples. It checks the two signatures at the original level and their common real witness quantifier. After comparing the new conclusion on the given name to the old one, it checks the full programme, the retained data projections and all four pairs of construction and gap consumers. [roster.py](roster.py) compares the lists of estimate fields and data conditions.

## Proof dependencies

[replay.py](replay.py) uses the repository's empty-kernel checker and the selector contributed by @chidafenxiaogui-alt in #2302. Ten checks separate the bare and suffix calculations, the frame and probe criteria, the fixed reading, the original current, the two directions on the programme, the zero comparison and the counterexamples. In particular, the probe must reach the full selected readings and the highest-component argument without the full frame, the dotted equation or the mixed identity. The forward supplier cannot use the converse. The converse needs the high reading and early algebra but cannot use recovery of the axial law. Each gap root must pass through the measured route and the three earlier restorations without the converse or the more restrictive raw-coordinate supplier. Counts include transitive dependencies of statements and proofs and overlap between groups.

| Group | Constants in proof closure |
| --- | ---: |
| `bare` | 38,668 |
| `suffix` | 38,920 |
| `aligned` | 62,547 |
| `probe` | 62,562 |
| `fixed` | 62,563 |
| `clover` | 63,116 |
| `supply` | 62,714 |
| `converse` | 63,790 |
| `zero` | 65,559 |
| `counterexamples` | 32,943 |
| `ChiralAlignment.final_of_open_calibrated` | 95,454 |
| `ChiralAlignment.final_of_massless_calibrated` | 95,476 |
| `ChiralAlignment.final_of_open_averaged_calibrated` | 95,497 |
| `ChiralAlignment.final_of_massless_averaged_calibrated` | 95,519 |
| All 144 roots with literal support | 95,870 |

The empty-kernel check accepted all 144 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
f78db59025c05ea398fde1eea1c125d8d189c7b66d3b7541e421958fe625acf2  MODULES.sha256
11061b10c76e0eb5caf29b480ef380c64153ccdcb8d3c0a8a9a10e3c1cbfcfff  axioms.json
72137f4827bfb33c7ca9ebb132071cf77178ef0858c8a371d249016dac22ea79  VERIFIED.txt
63fd313e33428ebc947176a0ecb827f98c825867b988de18a3caaf99acc524ec  Joint.log
bc08b1b0b1578a20ed66c8834d3bd14c74da89b013c3873aabd8f3a7f4f481f6  Scope.log
```
