# PressureRatio verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/469cb68692830616a3c49836f7fe1476a03dee90) `469cb68692830616a3c49836f7fe1476a03dee90`. The [#2620 input](../overlap_vacuum_share_20261231/) has tree `fdcdcdda927b39991251368ca250aa4b94eeb518` at this revision.

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional nine inputs each have an exact source and object manifest.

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

There are 3,498 inherited project modules in total. The remaining 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the nine preceding source and object manifests.

## Verification

[Reproduction commands](README.md#reproduction). [verify.py](verify.py) checks the 36 new modules with `-j1 --trust=0 -DwarningAsError=true`, with up to four processes. [repeat.py](repeat.py) recompiles them serially in a fresh directory in a second topological order. Both methods use verified external inputs. All new sources, objects and per-module reports agreed byte for byte. The joint import reproduced all 87 axiom reports. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the five estimate fields, the common weight witness and the four pairs of construction and gap statements against #2620, substituting the replacement record to compare their outer types. [roster.py](roster.py) compares the estimate and data lists. Exact zero retains 24 estimates and a small residual retains 25. The [data conditions](README.md#construction-and-gap) are unchanged. This is a change of hypotheses within the same list size.

## Proof dependencies

[replay.py](replay.py) adapts the original empty-kernel checker and the #2302 selector by @chidafenxiaogui-alt. It checks the dependencies of the selection, the sublevel criterion, the implication from #2620, the analytic examples, and the construction and gap theorems separately. Selection requires the moving logarithmic estimate and common extraction as well as the original vacuum, matching and restoration results. It excludes the old comparison, the original sign hypothesis, the #2620 selection theorem and the conversion from its five inputs. The construction proofs exclude the final mass-gap implication. The [run](VERIFIED.txt) records the following dependency counts.

| Group | Constants in proof closure |
| --- | ---: |
| Original selection | 49,049 |
| Sublevel criterion | 42,055 |
| Implication from #2620 | 30,665 |
| Analytic examples | 43,512 |
| Four construction proofs | 81,209 |
| Four gap implications | 94,911 |
| Full 87-root replay with literal support | 95,028 |

The empty-kernel replay accepted all 87 roots from the closure of 95,028 constants.

## SHA-256

The joint import and type logs are reproducible in the run directory.

```text
6d98ad7a91d632918c489a322589306b5220cfbd5c22823354aeb25ecd427d2f  MODULES.sha256
dfdf0e8177913c0bf0073cadcda89f452f33a2c10f0b016dce609218e7da8140  axioms.json
77c55f9da6212ff61689938676bfe0e2dfa24a3268cca1ec9fd190c993f35fc7  VERIFIED.txt
55d93ad801054f5a049d6b4578905a6d0811c65f70098099b1a3a43fca5fa2fb  Joint.log
6277fafba328ed0fcfd6d2489601d9fd2ad144cbd4c2042ac93b31a57dde3a27  Scope.log
```
