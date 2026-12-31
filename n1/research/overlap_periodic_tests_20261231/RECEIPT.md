# Verification of the periodic tests

## Scope and revisions

The [claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8249705434) used `ce2b4ad8b57e260c67a758d80809f39099850958` and [#2463](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2463) at `bec9d3894536c6e38212f9596d0873fef13b74a1`. The [comparison list](original.txt) is the exact list from [#2475](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2475), merged in `43b0f4fbb6f4f636bae00285fbb2e072a62fea6b`. It agrees with the list on `69bafa07e26dbae7a26820851980c32ae5cec016`. The #2463 directory tree is `6c6c81eeca0c9e49c745c420a2910b338d3726ea` on both the submitted and integrated versions.

[Commands](README.md#reproduction) use Lean 4.19.0 commit `6caaee842e94` on x86-64 Linux, CPU only. I ran the two source checks from #2463, then the verifier in this directory with previously verified inputs. The base source check and graph check passed again on `69bafa07e26dbae7a26820851980c32ae5cec016`. Each new module used `-j1 --trust=0 -DwarningAsError=true` with up to three single-threaded processes during the fresh build.

## Reused inputs

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional three inputs each have an exact source and object manifest.

| Input | Modules | SHA-256 of manifest |
| --- | ---: | --- |
| [#2368](../overlap_energy_selection_20261231/MODULES.sha256) | 53 | `c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5` |
| [#2414](../overlap_charge_square_20261231/MODULES.sha256) | 22 | `e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e` |
| [#2463](../overlap_fixed_words_20261231/MODULES.sha256) | 47 | `d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb` |

## New modules and checks

There are 23 modules, with 64 explicit theorems, 14 definitions, 2 abbreviations and 3 structures. Development and a fresh build in a separate output directory gave identical [46 file hashes](MODULES.sha256). The [64 separate axiom reports](axioms.json) matched the joint import. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

[Audit.lean.in](Audit.lean.in) and [roster.py](roster.py) compare the flattened records, their projection types and all four pairs of full signatures. The only changed projection is `periodicEstimate`. The numbers of estimates remain 26 and 27. The data sets, including the thinnings, agree before and after. The direct counts are 73 and 69, the averaged counts 72 and 68. These numbers count different kinds of input and should not be added.

The [replay adapter](replay.py) uses the pinned [GoT checker](../gap_of_theory_20261227/Replay.lean) and [#2302 driver](../lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in) from the charge calibration work of @chidafenxiaogui-alt. It checks the union of the dependencies within each of three groups, then replays all theorem roots together from an empty kernel. Construction must use the two Baire steps and the original shift and selection arguments. Its dependency set excludes `LatticeGap.final_of_existence` and `GoT.gapOfTheory`. The final implications must use the first of those. All three groups exclude the original `PeriodicEstimate` and the old programme records. The separate one-way comparison theorem from the previous estimate is in the full replay.

| Group | Constants in dependency closure |
| --- | ---: |
| Two integral test theorems | 47,794 |
| Four construction theorems | 81,124 |
| Four final implications | 94,823 |
| All 64 roots plus literal support | 94,877 |

The [kernel run](VERIFIED.txt) accepted all 64 roots. The two builds and the kernel replay were run by the submitting operator. A distinct scientific review is requested for the limit order, moving mesh tests and numerator equivalence. The abstract example in [Section 3](PROOF.md) is a written check. No estimate on the interacting ensemble is certified by the run.

| Output | SHA-256 |
| --- | --- |
| Joint.log | `f84836bbb3937758a925bf61527fc518d59251c4de2e859419d559395de86a4d` |
| Scope.log | `273a943434940b819f41ddcaa67a6230b5b5c62dec95e7862235058f23bcd685` |
| axioms.json | `3c5bfeb45b6d1b1b2ae463c06670d38413225527c03a8d1b47e02ecddc428aa5` |
| MODULES.sha256 | `22bc168269186993a256d6b7184efcb6af4d66aeb28cafbcb411bde43696d948` |
| VERIFIED.txt | `e919266235a1ad20d15cf54e89dc346a41800a4b2f9880090ab79880ad1a1f97` |
