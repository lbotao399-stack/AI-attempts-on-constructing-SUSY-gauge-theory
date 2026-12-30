# Verification at the pinned finite input

Use a full Git checkout containing `1776054202219dd3a510b56df618bd9046c7707b` and `2476233047e956928bff0bae7ad141cf84db8288`. Run from this directory. The [XuGap toolchain](../mass_gap_formal_20261227/lean-toolchain) and the libraries in the [pinned package manifest](../mass_gap_formal_20261227/lake-manifest.json) must be available. The exact checker is standard-library Python. The numerical checker also uses NumPy and the [existing matrix builder](../mass_gap_u04_actual_ward_gram_20261230/check_overlap.py).

```sh
sha256sum -c SHA256SUMS
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_rational.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B -W error check_original.py
python3 -I -B -W error verify.py --git --jobs 2
```

[`verify.py`](verify.py) checks [the input manifest](inputs.json), source hashes, Git blob identity by group with `--git`, imports, declaration counts and named report sets. The source-only option stops after inventory. The last command checks the Lean release and package revisions, then writes the entire dependency closure to a fresh temporary root. It uses `lean -j1 --trust=0` with the isolated root and package libraries on `LEAN_PATH`. It rejects package paths with an existing `XuGap` directory. Every report must use only the standard subset of `propext`, `Classical.choice` and `Quot.sound`. Unexpected output, missing or repeated reports, diagnostics and failed subprocesses are errors. Six joint clients import **all** 43 local modules each and repeat the local reports in disjoint groups of at most 40.

| Layer | Outputs | Reports |
|---|---:|---:|
| Finite overlap, exterior and measure inputs | 56 | 461 |
| Ordinary determinant and pressure inputs | 45 | 222 |
| New sources with 165 theorems | 43 | 216 |
| Joint public clients | 6 | 216 |
| Total | 150 | 1,115 |

The two input groups are drawn from [the physical sources](inputs.json) and [the ordinary determinant package](../mass_gap_u04_actual_ward_gram_20261230/README.md). The matrix diagnostics additionally verify the imported builder digest. [Test details and limitations](checks.md) explain the distinction between finite identities, synthetic measures and the desired uniform interacting estimate.

For author-side staged checks, already compiled trust-zero inputs are reusable only with matching source bytes, transitive inputs, output hashes and named-report checks. The published last command deliberately rebuilds the full source closure without these caches. A source inventory, a staged replay and a fresh full rebuild are separate checks.
