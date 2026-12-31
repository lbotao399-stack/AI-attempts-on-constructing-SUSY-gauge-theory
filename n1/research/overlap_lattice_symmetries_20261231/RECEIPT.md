# Verification of the lattice reflection and current package

Claim input `4087a3d745e00a844a75d6b0f1442a2eb4d9ad09`. Integration base `0238e2d697a7673b63b3b5ffa10464331da86413` includes the replay selector of #2302. The 3,065 scientific source inputs agree on both versions. The [reproduction commands](README.md#reproduction) read those sources directly.

## Shared input and reproducibility

The verifier uses Lean 4.19.0, commit `6caaee842e94`, x86_64 Linux, on CPU. Every new file was compiled by a single-threaded Lean process with `--trust=0 -DwarningAsError=true`. The independent stage scheduled at most three of these processes at a time.

The 3,065 project inputs consist of 2,107 GoT-side sources and 958 on the rest of the open lattice graph. The graph contains 5,678 project import edges. The lock uses the actual repository files, including the updated import in `D4Bridge.NativeProjection`. The older snapshot alone cannot be used for its dependent cone.

* `inputs.py` reproduced the SHA-256 of the ordered module, source SHA and path rows, `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`.
* The name and source SHA rows in the remote input tree gave `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`.
* We checked source and object hashes for 2,474 reused upstream entries. There were 2,027 from an earlier kernel build, 177 from the independent charge calibration check and 270 from a current combined library. We built the other 591 entries from source. The two inventory digests were `56d815d24138a6e42238f92edfd82f01fa522ab86ea3ad9d23f20042e827ad8f` (reused) and `238424848066a3d30425dee8f9b67cb559b0f5a560c7faa0dd0cf52767c6b4de` (rebuilt). These record that particular staging run. For a new build use the paths from `inputs.py` and the graph from `upstream.py`.

The full upstream rebuild option was not run. The empty-kernel check below replays the dependencies of the selected theorems, including those supplied as objects. The `#print axioms` reports cover theorem statements and proofs. The constants count also includes transitively used library declarations. It is not a count of contributions.

## Results on 31 December 2026

* An independent early replay of the 73 supporting theorem roots accepted 36,860 constants. It excluded both applications to `Final`.
* The second build used a new directory containing links only to the upstream objects. All 17 new modules compiled from source. Their 75 theorems, 18 definitions, one abbreviation and two structures include the two final consumers. The 17 objects matched the development build byte for byte. See [module digests](MODULES.sha256).
* The second build compared the individual [axiom lists](axioms.json) with a fresh combined import of every module. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. The [verifier log](VERIFIED.txt) records acceptance of 95,135 constants for **all 75** theorem roots in an empty kernel.
* The scope check matched both outer types. It found the same 8 family fields, 21 massless fields and 22 residual fields before and after. The named conditions changed from 72 to 70 at zero mass, and stayed at 68 with residual mass. The proof of equivalence of the data clauses is part of the replay. The scope check itself uses metaprogramming and is kept outside the theorem proofs.

| SHA-256 | File in the fresh run |
| --- | --- |
| `2e25312f2ade429feebd24a92e728d9bc0ae4ee6ce867565719be2898c169870` | `Joint.log` |
| `dde5a1352f66dd0ce5e106d974b7ce846345c401663724a0dc08e84451f45c1d` | `Scope.log` |
| `4c93ef20cea905eb3726bcbccaef82cfe38e3937ad7ea4b10fb9d8be549059f5` | `axioms.json` |

The checks were run by the submitting operator. Independent scientific review remains separate.
