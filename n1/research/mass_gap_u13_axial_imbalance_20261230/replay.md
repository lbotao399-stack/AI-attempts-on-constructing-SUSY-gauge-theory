# Verification and scope

Use a Git checkout containing the trees in [inputs.json](inputs.json) and libraries built for the pinned [toolchain](../mass_gap_formal_20261227/lean-toolchain) and [Lake manifest](../mass_gap_formal_20261227/lake-manifest.json). Run in this directory with Python 3. Only the link check needs NumPy.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_exact.py
python3 -I -B -W error check_laws.py
python3 -I -B -W error check_affinity.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B -W error check_original.py
python3 -I -B -W error verify.py --git --jobs 2
```

[The verifier](verify.py) checks every input's SHA-256 and Git blob identity. With `--git` it also checks the recorded tree at each input revision. It checks the module dependency closure, the local declaration names against all reports, acyclicity and the absence of orphan imports. The final command writes a fresh temporary tree and uses `lean -j1 --trust=0`. Its `LEAN_PATH` consists of this tree and the pinned dependency libraries. A separate `--project` can supply those libraries.

| Source group | Files | Axiom reports |
|---|---:|---:|
| Original finite, occupied and measured sources | 102 | 740 |
| Ordinary Ward Gram | 37 | 188 |
| Native contact files | 3 | 16 |
| Fields adapter | 1 | 39 |
| Centered contact | 17 | 73 |
| Chiral defect | 20 | 102 |
| New imbalance files | 66 | 265 |
| Generated importing clients | 7 | 265 |
| Total | 253 | 1,688 |

The new files contain 206 theorems. The seven generated clients each import **all** new modules and repeat the local reports in shards of at most 40. The only accepted dependencies in the reports are `propext`, `Classical.choice` and `Quot.sound`. Any missing or unexpected report, duplicate declaration, unexpected compiler output or nonzero exit fails the run. The existing three `ActualFilledCentered` sources alone have their unused section-variable lint disabled. No local theorem has that exception.

The [Fields input](../post100_actual_physical_source35_20261230/B7/contact-evaluator/LatticeGap/Fields.lean) uses the same adapter as the [contact proof](../mass_gap_u04_centered_border_20261230/replay.md). The broad initial imports are replaced by their explicit dependencies. Original bytes from `import XuGap.ActualU1FiniteInput` onward are retained and declaration reports are appended. The adapter output has its own pin.

The staged author check may reuse already compiled trust-zero input objects. It checks the exact sources, transitive input digests, object digests and individual report sets before reuse. The public verifier always builds in a clean tree. [The finite tests](diagnostics.md) are separate from the Lean checks. The physical use of the original signed coefficient estimates, the equivalence along cutoff sequences and the supplementary marked and affinity arguments are written specializations. They are not assertions that the remaining interacting inputs have been proved.
