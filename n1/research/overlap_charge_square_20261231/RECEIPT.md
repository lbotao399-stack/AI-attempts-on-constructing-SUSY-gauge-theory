# Verification of the charge square

The starting revision was `1b2ac16f7701e00fb5547afc59b7e750000beab4`. I rechecked the input sources and the two lists at `3d4522b83beffe75ad1e9e6d8e34d745540c875c` after #2403 and #2388. The live programme list there agrees with [the original list](original.txt) after deleting just `family.growth`. This packet does not modify the live census.

## Shared input and reproducibility

The verifier uses Lean 4.19.0, commit `6caaee842e94`, x86_64 Linux, on CPU. Every new file was compiled by a single-threaded Lean process with `--trust=0 -DwarningAsError=true`. The independent stage scheduled at most two of these processes at a time.

The 3,065 project inputs consist of 2,107 GoT-side sources and 958 on the rest of the open lattice graph. The graph contains 5,678 project import edges. The lock uses the actual repository files, including the updated import in `D4Bridge.NativeProjection`. The older snapshot alone cannot be used for its dependent cone.

* `inputs.py` reproduced the SHA-256 of the ordered module, source SHA and path rows, `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`.
* The name and source SHA rows in the remote input tree gave `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`.
* We checked source and object hashes for 2,474 reused upstream entries. There were 2,027 from an earlier kernel build, 177 from the independent charge calibration check and 270 from a current combined library. We built the other 591 entries from source. The two inventory digests were `56d815d24138a6e42238f92edfd82f01fa522ab86ea3ad9d23f20042e827ad8f` (reused) and `238424848066a3d30425dee8f9b67cb559b0f5a560c7faa0dd0cf52767c6b4de` (rebuilt). These record that particular staging run. For a new build use the paths from `inputs.py` and the graph from `upstream.py`.

The full upstream rebuild option was not run. The empty-kernel check below replays the dependencies of the selected theorems, including those supplied as objects. The `#print axioms` reports cover theorem statements and proofs. The constants count also includes transitively used library declarations. It therefore exceeds the number of new declarations.

## Two stages of verification

The proofs were checked in a development tree and a separate verification tree. Every [source and object digest](MODULES.sha256) of the 22 new modules agreed between the trees. Object hashes refer to the stated Linux toolchain. This includes 65 theorems, ten definitions, three structures and an inductive type.

1. The first build used the whole frame. I then isolated the rotation comparison and added an exclusion test on the ordered statement. This test initially **failed** on `LatticeDag.RingSplit.Frame.Shell._proof_2`, reached through a bundled upstream construction. I removed that construction from the proof, using its individual constituents instead. The [square-only stage](SQUARE.txt) rebuilt the four affected files, retained 17 checked files, checked the 61 reports separately and together, and replayed 94,984 constants from an empty kernel.
2. The [combined stage](VERIFIED.txt) verified the source, object and log of each of those 21 modules against [prefix.sha256](prefix.sha256). It verified all 53 source and object pairs of [the selection package](../overlap_energy_selection_20261231/MODULES.sha256) against the same upstream inputs. It compiled `ChargeSquare.Selected`, imported all 22 modules together, and checked all eight consumer types and both leaf differences. The [individual reports](axioms.json) matched the 65 joint reports. The proof dependency replay from an empty kernel accepted 95,506 constants. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

For stage 2 the verification command in [README.md](README.md) included `--resume "$SQUARE_ONLY"`. The source-only alternative omits that option. In the packet directory, the command `grep '\.lean$' MODULES.sha256 | sha256sum -c -` checks the Lean sources.

## Dependency exclusions

The [driver](replay.py) uses the repository's pinned [replay code](../gap_of_theory_20261227/Replay.lean) and the [root selector](../lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in) from @chidafenxiaogui-alt's #2302. It checks both the statements and proof terms. In addition to the kernel replay it traversed four sets of dependencies.

| Roots | Constants | Exclusions checked |
| --- | ---: | --- |
| `operator_square`, `programme_square` | 55,117 | The same-chirality square hypotheses, full label algebra, original leaf bundles, whole frame, its bundled clauses and the extraction of its rotation part |
| `from_ordered` | 64,759 | Same exclusions except that `RSquareHalf` occurs in the conclusion |
| `supply_square` | 66,971 | Original full square, label algebra and leaf bundles. This corollary projects the rotation comparison from the given frame |
| Four `*_seven` applications | 95,110 | `EnergyGrowth`, `Energy.Model.Good`, `Recon.ScalarEstimates` and the conversion `seven_of_eight` |

The [type checks](Audit.lean.in) compare the retained projections and dependent types before [the census](roster.py) counts the leaves. The combined applications drop `rSquareHalf` from the seven-estimate consumers, giving 27 massless and 28 residual estimates. The direct and averaged data conditions are unchanged.

| SHA-256 | Output |
| --- | --- |
| `9dfcf5849f23bc438c21dc34572a9f88ba444d76b1b1f08f545907d46b2de613` | Joint.log |
| `9f858e78469d0efd441dc4d2d7a8153062d378bfc3d680e2f160bb1ebbd6befc` | Scope.log |
| `f341d0e575536988c0ec9011591865430ec29ebf21436f0975ed2e2d25d04223` | axioms.json |

Both stages were run by the submitting operator. Independent review is requested, especially of the use of the short-distance representation before the shell estimates, and of the common invariant domain in the positivity argument.
