# ChargedWave verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/908db173db4bf4819ab8fc8c36acb3c159603711) `908db173db4bf4819ab8fc8c36acb3c159603711`. The [#2673 input](../overlap_sparse_running_20261231/) has tree `93c9df71c155fc61e4ded398ee7128745f791164` at this revision.

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional eleven inputs each have an exact source and object manifest.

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

There are 3,579 inherited project modules in total. The other 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the eleven preceding source and object manifests.

## Verification

[Reproduction commands](README.md#reproduction). [verify.py](verify.py) checks the 42 new modules with `-j1 --trust=0 -DwarningAsError=true`, with up to four processes. [repeat.py](repeat.py) recompiles them serially in a fresh directory in a second topological order. Both methods use verified external inputs. All new sources, objects and per-module reports agreed byte for byte. The joint import reproduced all 109 axiom reports. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`.

[Audit.lean.in](Audit.lean.in) compares the four pairs of construction and gap statements with the previous gap statements, changing only the estimate record. It compares 22 unchanged projections (including both parent projections) and checks that `charged` has the quantifiers of `onePair`, applied to the original programme with the candidate limit and the original name parameter. [roster.py](roster.py) compares both lists of estimates and all four lists of data conditions. The counts and their scope are in the [table](README.md#construction-and-gap).

## Proof dependencies

[replay.py](replay.py) adapts the original empty-kernel checker and the #2302 selector by @chidafenxiaogui-alt. It checks seven groups separately. The sum proof must use the even product, the profile and the undivided pairing. It must avoid the odd product identity and the drift, the mixed calibration and the old designated pair. The two-column comparison has its own test. Conversions from the previous packet and a finite example are isolated. The general exclusion is checked before any construction or final theorem. The four construction proofs use the actual two directions and the charge argument. They cannot appeal to the previous running hypothesis, the older constructions or a gap theorem. The four final corollaries must use the bridge from existence.

| Group | Constants in proof closure |
| --- | ---: |
| Single sum before selection | 46,338 |
| Two-column comparison | 46,420 |
| Compatibility with the previous estimates | 38,992 |
| Example separating the readings | 13,967 |
| Exclusion for arbitrary charged directions | 57,742 |
| Four construction proofs | 81,432 |
| Four gap implications | 95,134 |
| All 109 roots with literal support | 95,488 |

The empty-kernel check accepted all 109 roots. The [run](VERIFIED.txt) gives the individual counts.

## Input checks and digests

The first dependency audit rejected the sum proof because rewriting the entire pair of transported columns also pulled in the identity for the odd column. I changed `sum_forward` to expand just its first component. The deny list still checks for `minus_prod`. Both directories were rebuilt from source for the eight affected modules. The other 34 modules had already been compiled separately in each directory and were reused after checking their source bytes. The first line of the log lists the eight. The final joint import, comparison of statements and kernel replay use the corrected sources. The supplied commands reproduce the finished packet from clean output directories.

The joint and statement comparison logs are reproducible in the run directory.

```text
2942472767ec8ff7acee76e251fadf74d32a3ed1e5d2e32409ecfc78194a9b8b  MODULES.sha256
ca435be2a40d939db0f3e7c0eb35f7820181d732a73a88bc5774608a43effa19  axioms.json
3bea5db963c50f37166210111585f7ac835cf65ffd6b14dfc09d4b28464e28e9  VERIFIED.txt
288dc7f430d62c49375ced5599464b051912cec89f8b6eb941b76c00fb406c29  Joint.log
70345a5a0df7891df82721adc6ec7ccd6c64f952ec55870e1162e7a859ff057e  Scope.log
```
