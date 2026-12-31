# Verification of energy selection

The proof was developed on `0238e2d697a7673b63b3b5ffa10464331da86413`. The same tree of scientific inputs was checked at `7d8ac581bd070294a4e765b82893fdb7fcae74a0`. The source checks in this packet also pin the two census files and the kernel driver.

## Shared input and reproducibility

The verifier uses Lean 4.19.0, commit `6caaee842e94`, x86_64 Linux, on CPU. Every new file was compiled by a single-threaded Lean process with `--trust=0 -DwarningAsError=true`. The independent stage scheduled at most three of these processes at a time.

The 3,065 project inputs consist of 2,107 GoT-side sources and 958 on the rest of the open lattice graph. The graph contains 5,678 project import edges. The lock uses the actual repository files, including the updated import in `D4Bridge.NativeProjection`. The older snapshot alone cannot be used for its dependent cone.

* `inputs.py` reproduced the SHA-256 of the ordered module, source SHA and path rows, `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`.
* The name and source SHA rows in the remote input tree gave `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`.
* We checked source and object hashes for 2,474 reused upstream entries. There were 2,027 from an earlier kernel build, 177 from the independent charge calibration check and 270 from a current combined library. We built the other 591 entries from source. The two inventory digests were `56d815d24138a6e42238f92edfd82f01fa522ab86ea3ad9d23f20042e827ad8f` (reused) and `238424848066a3d30425dee8f9b67cb559b0f5a560c7faa0dd0cf52767c6b4de` (rebuilt). These record that particular staging run. For a new build use the paths from `inputs.py` and the graph from `upstream.py`.

The full upstream rebuild option was not run. The empty-kernel check below replays the dependencies of the selected theorems, including those supplied as objects. The `#print axioms` reports cover theorem statements and proofs. The constants count also includes transitively used library declarations. It is not a count of contributions.

## Fresh source and kernel checks

The development and clean stages produced identical sources and objects for all [53 modules](MODULES.sha256). The development copy of Scale was rebuilt after exporting its formula under the same name as in the clean stage. The SSH transport disconnected during the final check. The process continued on the compute host, where we retrieved the [complete output](VERIFIED.txt). From this directory, `grep '\.lean$' MODULES.sha256 | sha256sum -c -` checks the sources. Object digests refer to the clean Linux build.

* The package contains 204 theorems, 69 definitions and 11 structures. The [individual axiom reports](axioms.json) match the reports from a separate joint import. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
* [Type comparisons](Audit.lean.in) check each retained estimate and the four dependent entry types. [The census](roster.py) checks the original and reduced lists. Only `family.growth` is absent. The programme rows stay at 21 and 22, and the data counts are unchanged in all four presentations.
* [A dependency check](replay.py) traced 94,991 constants from the four applications to `LatticeGap.Final`. It rejects every name under `LatticeDag.Energy.EnergyGrowth`, `LatticeDag.Energy.Model.Good`, `Recon.ScalarEstimates` or `SlopeSelection.seven_of_eight`. The last declaration is a convenience conversion for callers who already have eight estimates. It is never used to obtain the new selection result.
* The separate empty-kernel replay accepted 95,021 constants for **all** 204 roots, including that conversion. The census and type-checking programs are external to the proofs.

| SHA-256 | Output |
| --- | --- |
| `1e6cec65a62bd636d3edc05543baff9c1958b32ca8d3ae867833127b1b1fd769` | Joint.log |
| `2aede4dcd670fcaba61d28e9506276f3a6cdf914b8eedac204cbe7576bccf36f` | Scope.log |
| `6b4dad4827144c03951c44f1f7260d0b3ae75e57e9e74e4f64e66234a995b0cd` | axioms.json |

Both stages were run by the submitting operator. Independent mathematical review is requested, in particular of the clipping comparison and the order of the subsequences.
