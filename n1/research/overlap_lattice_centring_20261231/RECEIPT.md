# Verification of the two scalar laws

The proof was developed on `0238e2d697a7673b63b3b5ffa10464331da86413`. The same tree of scientific inputs was checked at `4dfebd93dbebbd4869258ce18f46451c1dcfffc5`. The source checks in this packet also pin the two census files and the kernel driver.

## Shared input and reproducibility

The verifier uses Lean 4.19.0, commit `6caaee842e94`, x86_64 Linux, on CPU. Every new file was compiled by a single-threaded Lean process with `--trust=0 -DwarningAsError=true`. The independent stage scheduled at most three of these processes at a time.

The 3,065 project inputs consist of 2,107 GoT-side sources and 958 on the rest of the open lattice graph. The graph contains 5,678 project import edges. The lock uses the actual repository files, including the updated import in `D4Bridge.NativeProjection`. The older snapshot alone cannot be used for its dependent cone.

* `inputs.py` reproduced the SHA-256 of the ordered module, source SHA and path rows, `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`.
* The name and source SHA rows in the remote input tree gave `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`.
* We checked source and object hashes for 2,474 reused upstream entries. There were 2,027 from an earlier kernel build, 177 from the independent charge calibration check and 270 from a current combined library. We built the other 591 entries from source. The two inventory digests were `56d815d24138a6e42238f92edfd82f01fa522ab86ea3ad9d23f20042e827ad8f` (reused) and `238424848066a3d30425dee8f9b67cb559b0f5a560c7faa0dd0cf52767c6b4de` (rebuilt). These record that particular staging run. For a new build use the paths from `inputs.py` and the graph from `upstream.py`.

The full upstream rebuild option was not run. The empty-kernel check below replays the dependencies of the selected theorems, including those supplied as objects. The `#print axioms` reports cover theorem statements and proofs. The constants count also includes transitively used library declarations. It is not a count of contributions.

## Fresh source and kernel checks

The development and clean runs produced byte-identical Lean inputs and objects for the [16 modules](MODULES.sha256). To check only the sources from this directory use `grep '\.lean$' MODULES.sha256 | sha256sum -c -`. Object rows refer to the clean Linux run.

* The new files contain 48 theorems, seven definitions, two abbreviations and two structures. All 48 [individual axiom reports](axioms.json) matched a separate joint import. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
* For four entry points the [type comparison](Audit.lean.in) substitutes only the old data type for its replacement. The [roster check](roster.py) uses the upstream lists and the actual structure projections. It confirms 8 family, 21 exact-zero and 22 residual fields, with two fewer named data requirements for each presentation. These metaprograms are external to the proof.
* [The clean run](VERIFIED.txt) replayed the transitive dependencies of the 48 theorem roots, 95,229 constants in total, in an empty kernel. This includes the conversions and applications, with the stated physical assumptions still present.

| SHA-256 | Output |
| --- | --- |
| `5bfb01b63ccc5a1b89093ef90039bb432fc072b29b7d797591d1b89d49bf3ddb` | Joint.log |
| `649db2ef6cf0883f8d782164b1a69ace013a5394cc4f4347bed989f05c2a1ad2` | Scope.log |
| `8e13120847e17948b058ce0a458316aa56d417a9c370d8e33ae53fdfdf38cc27` | axioms.json |

Both runs were made by the submitting operator. Independent mathematical review is requested.
