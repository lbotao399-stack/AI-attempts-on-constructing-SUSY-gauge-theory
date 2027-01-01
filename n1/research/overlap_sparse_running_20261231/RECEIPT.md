# SparseRunning verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/97a850389f26e8f8401920bbd84a6fbe49f732cf) `97a850389f26e8f8401920bbd84a6fbe49f732cf`. The [#2651 input](../overlap_pressure_ratio_20261231/) has tree `e0d1b93221d29e46165d8f57fa2d6f0f3d5e3f86` at this revision.

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional ten inputs each have an exact source and object manifest.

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

There are 3,534 inherited project modules in total. The other 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the ten preceding source and object manifests.

## Verification

[Reproduction commands](README.md#reproduction). [verify.py](verify.py) checks the 45 new modules with `-j1 --trust=0 -DwarningAsError=true`, with up to four processes. [repeat.py](repeat.py) recompiles them serially in a fresh directory in a second topological order. Both methods use verified external inputs. All new sources, objects and per-module reports agreed byte for byte. The joint import reproduced all 109 axiom reports. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`.

[Audit.lean.in](Audit.lean.in) compares the four pairs of construction and gap statements with the previous gap statements, changing only the estimate record. It compares 22 unchanged projections (including both parent projections) and checks that `onePair` has the quantifiers of `runningWitness`, applied to the original programme with the candidate limit and the original name parameter. [roster.py](roster.py) compares both lists of estimates and all four lists of data conditions. The counts and their scope are in the [table](README.md#construction-and-gap).

## Proof dependencies

[replay.py](replay.py) adapts the original empty-kernel checker and the #2302 selector by @chidafenxiaogui-alt. It checks six groups separately. Converting the previous estimates may use the old running input. The construction and gap proofs must use the actual pair, the common-block test, the compressed dynamics, the dimension estimate and the new charge argument. They exclude the old running input, the conversion from it, the stronger preselection assumption, and the previous construction theorems. Only the gap corollaries may use `LatticeGap.final_of_existence` in the two terminal groups.

| Group | Constants in proof closure |
| --- | ---: |
| Original pair and equivalence | 50,139 |
| Input from the old estimate | 48,164 |
| Six-dimensional example | 30,367 |
| Full trajectory before selection | 42,428 |
| Four construction proofs | 81,428 |
| Four gap implications | 95,130 |
| All 109 roots with literal support | 95,408 |

The empty-kernel check accepted all 109 roots. The [run](VERIFIED.txt) gives the individual counts.

## Input checks and digests

During staging the first precheck found object links without their sources. A second precheck rejected a development copy of FixedWords.Box. I used the published FixedWords source and object pairs with the hashes required by the original manifest. Both prechecks ended before compilation of any new module. All source and object checks in the supplied scripts are unchanged for those dependencies. No linked input was rebuilt.

The joint and statement comparison logs are reproducible in the run directory.

```text
2e33db2cf8cdc263585313e59d4c022a4e69cd2746472c71700ddde7a1a36c92  MODULES.sha256
af87f8b1848fb33a1805f8cffab5c7164d181aedeac923f4915cd81e2e52b59a  axioms.json
7f020dd2d40fc7481fd60aa91a23382a9c749a76c88029c59ac227d3a231bf97  VERIFIED.txt
a71cf8ec13a0d7d92c2661dc0464f80d1174ebb702475a13dca4e1f50b9e9b17  Joint.log
c94e980cdcf1b43cabbbd369770de54ac2c88c74c9bf8b9976e5946867cae6b5  Scope.log
```
