# Verification of the fixed-word construction

## Revisions and tools

The [initial claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8248215901) used `3d4522b83beffe75ad1e9e6d8e34d745540c875c`. The compilation graph includes [#2414](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2414) from `df6906a8e762d697000c8b7972e1909dc9628bca`. The [baseline census](original.txt) is the exact file from [#2422](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2422) at `972ddbc41ede82dc27a708cb46646d51740eb411`. It agrees byte for byte with the live list at `f75d3295d5c743863ad6d93a69b6536f9d758b16`. I reran both source checks there and confirmed the same 3,065 files and 5,678 edges at `ce2b4ad8b57e260c67a758d80809f39099850958`. The packet leaves that shared list unchanged.

I used Lean 4.19.0 on x86-64 Linux, commit `6caaee842e94`, CPU, with the libraries in the locked Lake manifest. New files used `-j1 --trust=0 -DwarningAsError=true`. The separate verification stage used at most three single-threaded Lean processes. Commands are in [README.md](README.md#reproduction). I used the first two checks and the last command with existing verified inputs.

## Inputs

The 3,065-module input graph has 5,678 project imports. It includes the current `D4Bridge.NativeProjection` import. The SHA-256 of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`.

The original build used 2,474 verified source/object pairs and rebuilt the remaining 591 inputs. The two inventory digests were `56d815d24138a6e42238f92edfd82f01fa522ab86ea3ad9d23f20042e827ad8f` and `238424848066a3d30425dee8f9b67cb559b0f5a560c7faa0dd0cf52767c6b4de`. See [the earlier verification record](../overlap_charge_square_20261231/RECEIPT.md) for provenance. The full collection of 3,065 project inputs was reused in this run.

The two additional input manifests were checked before compilation. The process checked the source and object of every module, including equality with the Lean sources in the repository.

| Input | Modules | SHA-256 of manifest |
| --- | ---: | --- |
| [#2368](../overlap_energy_selection_20261231/MODULES.sha256) | 53 | `c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5` |
| [#2414](../overlap_charge_square_20261231/MODULES.sha256) | 22 | `e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e` |

## New proofs and type comparison

The 47 proof modules contain 89 theorems, 8 structures and 3 definitions. I checked them in the development tree and again in a new output directory that had no prior `FixedWords` objects on the search path. The [94 source and object hashes](MODULES.sha256) agreed. All 89 [axiom reports](axioms.json) agreed between individual builds and joint import. They contain only `propext`, `Classical.choice` and `Quot.sound`. There were no new warnings.

[Audit.lean.in](Audit.lean.in) imports the earlier and new theorems together. It checks the projection types and the complete dependent signatures, including the coupling, thinnings and choice. Replacing only the new records by the corresponding records of #2414 recovers all four outer types. Changing the conclusion from `Existence` to `Final` is the only difference between the two new sets of four statements. The earlier records have one more field, `filledCells`. The contact estimates use the same positive-mass clause and allow a derivative order depending on the length bound at mass zero.

[roster.py](roster.py) checks the fields and their order against the pinned list. The count is 27 to 26 at zero mass and 28 to 27 with small residual mass. It compares the separate sets of conditions inside the data types. All four stay fixed at 73, 72, 69 or 68 as detailed in [README.md](README.md#entry-points).

## Proof dependencies

[replay.py](replay.py) uses the pinned repository [kernel driver](../gap_of_theory_20261227/Replay.lean) and adapts the [root selection by @chidafenxiaogui-alt](../lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in) from #2302. It traverses types and proofs. The grouped counts include library dependencies and overlap.

| Roots | Constants reached | Check |
| --- | ---: | --- |
| Ward readings and early spin and square | 64,251 | Includes `ChargeSquare.original`. Excludes the full short-distance frame and the extraction of its rotation part |
| Four construction statements | 81,098 | Requires selection, magnetic readings, geometry, filling, charge square, coupling choice and `LatticeGap.existence_with`. Excludes both the gap theorem and the final implication |
| Four final statements | 94,797 | Requires the construction ingredients and `LatticeGap.final_of_existence` |
| All 89 theorems | 94,797 | Excludes both uniform filled-grid statements, the old contact and leaf bundles, `EnergyGrowth`, `Energy.Model.Good`, `Recon.ScalarEstimates` and `SlopeSelection.seven_of_eight` |

The [full run](VERIFIED.txt) replays the 89 roots plus the literal support of the kernel driver from an empty kernel. The total is 94,813 constants. The theorem and constant counts refer to different things.

| Output | SHA-256 |
| --- | --- |
| Joint.log | `8e877812ef7be46c5eb81df510c38b1c21a62d6ebe502531d52c321ff7e86198` |
| Scope.log | `476b9373028af2dbf27b91dd43b039e2da35d8128d737f82e717a7e4ff768252` |
| axioms.json | `65f894a7e0957913deeb02cb0500230805688146869dd8c5d34f044828813e6c` |
| MODULES.sha256 | `d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb` |

Pre-submission whitespace checking found one trailing space on an `open Recon.Smooth` line in each of five files. I removed those spaces and [recompiled the five modules twice](FORMAT.txt) with the same settings. Their axiom reports and object files were identical to those used for joint verification and kernel replay. The manifest above has the final source hashes. The manifest before trimming was `7cb00531bdab695ea79143dde9df5d626a15e763d32e779461e04f4b362a9700`. Only the five source hashes changed.

Both builds were run by the submitting operator. Separate review is requested for the quantifiers of the cell estimates and the two uses of uniform boundedness. The proof does not supply the remaining physical estimates.
