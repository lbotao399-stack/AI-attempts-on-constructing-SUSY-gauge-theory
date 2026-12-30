# Replaying the finite proof

Use a Git checkout with the pinned input history in [inputs.json](inputs.json), Python 3 and dependency libraries built for the [toolchain](../mass_gap_formal_20261227/lean-toolchain) and [Lake manifest](../mass_gap_formal_20261227/lake-manifest.json). Only the link calculation needs NumPy. Run from this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_rational.py
python3 -I -B -W error check_laws.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B -W error check_links.py
python3 -I -B -W error verify.py --git --jobs 2
```

The [verifier](verify.py) checks SHA-256 and Git blob identities. The `--git` option also checks each recorded revision. The source check verifies the dependency closure, absence of orphan inputs, acyclicity and local declaration coverage. The final command builds the required modules into a fresh temporary tree with `lean -j1 --trust=0`. The search path consists of this tree and the dependency libraries. The `--project` option permits a separate directory for these libraries.

| Group | Modules | Reports |
|---|---:|---:|
| Original finite, occupied and measured inputs | 102 | 740 |
| Ward Gram | 43 | 212 |
| Native contact modules | 3 | 16 |
| Fields adapter | 1 | 39 |
| Centered contact | 17 | 73 |
| Defect | 23 | 111 |
| Resolvent | 16 | 96 |
| One-probe index | 56 | 240 |
| Two-mass order | 36 | 152 |
| Importing clients | 4 | 152 |
| Total | 301 | 1,831 |

The 36 new modules contain 117 theorems. Each generated client imports all 36, then repeats a distinct subset of at most 40 reports. The only dependencies accepted in the reports are `propext`, `Classical.choice` and `Quot.sound`. Unexpected output, a nonzero exit or any missing, duplicate or unexpected report fails the check. The three inherited `ActualFilledCentered` modules use the existing unused-section-variable linter exception.

The [Fields input](../post100_actual_physical_source35_20261230/B7/contact-evaluator/LatticeGap/Fields.lean) follows the [contact replay](../mass_gap_u04_centered_border_20261230/replay.md). A pinned adapter uses explicit dependencies in place of the broad starting imports, preserves all bytes from `import XuGap.ActualU1FiniteInput` onward and appends declaration reports. The transformed source has a separate digest.

The staged author run reuses earlier trust-zero inputs only after checking source, dependency and object digests and the exact report lists. The public replay starts with an empty module tree. The [finite tests](diagnostics.md) and [asymptotic specialization](binding.md) are separate. The formal theorems state which finite mass estimates and comparison probabilities are required.
