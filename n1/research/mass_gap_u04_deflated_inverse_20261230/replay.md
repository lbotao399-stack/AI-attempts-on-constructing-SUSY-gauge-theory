# Verification and scope

Use a Git checkout with the revisions listed in [inputs.json](inputs.json). The full replay expects libraries built for the pinned [Lean toolchain](../mass_gap_formal_20261227/lean-toolchain) and [package manifest](../mass_gap_formal_20261227/lake-manifest.json). In this directory run

```sh
sha256sum -c SHA256SUMS
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_residual.py
python3 -I -B -W error check_columns.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B -W error check_original.py
python3 -I -B -W error verify.py --git --jobs 2
```

[The verifier](verify.py) checks the hashes, input Git objects with `--git`, transitive reachability, local declarations, report sets and expected counts. The final command writes a fresh temporary tree and compiles at `lean -j1 --trust=0` with only that tree and the pinned dependency libraries on `LEAN_PATH`. The three existing `ActualFilledCentered` imports retain the unused-section-variable lint exception. The existing `CommonFieldsInput` adapter replaces broad imports and adds reports, with a separate hash as in the [centered proof](../mass_gap_u04_centered_border_20261230/replay.md). Compiler diagnostics, extra output, missing or repeated reports and any axioms beyond `propext`, `Classical.choice` and `Quot.sound` fail the run.

| Group | Modules or clients | Axiom reports |
|---|---:|---:|
| Finite original regulator, exterior algebra and measurement | 102 | 740 |
| Gram and determinant inputs | 43 | 209 |
| Adapters and fields | 4 | 55 |
| Centered proof | 17 | 73 |
| Degree, index and population | 45 | 203 |
| New modules with 181 theorems | 49 | 227 |
| Joint import clients | 6 | 227 |
| Total | 266 | 1,734 |

Every joint client imports all 49 new modules. Together they repeat every new declaration's report in blocks of at most 40. A staged replay may reuse prior trust-zero objects after matching the exact source, transitive input digests, object hashes and axiom reports. The published fresh replay does not use staged objects. An inventory check alone does not run Lean.

## Separate falsification tests

* [Scalar](check_residual.py) runs 30,114 exact checks. The finite grid covers through seven slots including ties, fractional budgets, the empty set, overfilled budgets and zeros. It also compares the factor 46 with an exact equal-slot example, and tests the quartet law after clearing roots.
* [Matrix](check_columns.py) runs 8,979 exact rational checks. It computes principal minors by the permutation formula and enumerates the distribution of the record including impossible paths. The matrices include nonnormal, rank-deficient, diagonal and orthogonally rotated examples. Checks include all degrees, the bordered determinant, skip paths, the exact falling-factorial expectation, and a counterexample to unweighted sampling.
* [Physical](check_original.py) runs 41,867 numerical checks on eight side-two AP configurations with NumPy. It verifies the digest of [the original link builder](../mass_gap_u04_actual_ward_gram_20261230/check_overlap.py), which checks its own upstream input. The two resonant backgrounds have eight massless zero slots each. For three positive masses and four radii per configuration there are 480 paths with a fixed seed. In the author run the worst scaled equality error was below $8\cdot10^{-11}$. The largest observed ratio of a single rooted record to $R/p_m$ was about $47.61$, consistent with a bound of 47 on the **mean**. Counts of pivot-dependent tests and floating-point details may differ on other numerical stacks.

The exact matrix checks use rational entries. The Lean calculation covers complex matrices. The numerical link tests sample columns on specified fields. They supply neither Haar quadrature nor an interacting cutoff estimate. The factorial asymptotic, confidence amplification, fixed-projection illustration and solve cost discussion are written arguments.
