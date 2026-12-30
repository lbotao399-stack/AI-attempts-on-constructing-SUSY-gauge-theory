# Sources, strict replay and numerical checks

Run from this directory in a checkout with the [pinned input files](inputs.json). The [existing XuGap toolchain](../mass_gap_formal_20261227/lean-toolchain) and [Mathlib manifest](../mass_gap_formal_20261227/lake-manifest.json) are used. The pinned package libraries must be built beforehand.

```sh
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_defect.py
python3 -I -B -W error check_truncation.py
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_physical.py
python3 -I -B -W error verify.py --git --jobs 2
```

The [verifier](verify.py) checks the manifest SHA-256, each input digest, Git tree identities at the declared commits with `--git`, transitive dependencies, local declaration coverage and the expected report set. Source-only mode stops at that inventory. The last command builds an isolated fresh module tree using `lean -j1 --trust=0`. Only the isolated output tree and the pinned package libraries are on `LEAN_PATH`. Each declaration must report a subset of `propext`, `Classical.choice` and `Quot.sound`. Diagnostics are errors. The three pre-existing `ActualFilledCentered` inputs alone use the unused-section-variable lint exception from [the centered proof](../mass_gap_u04_centered_border_20261230/replay.md).

| Layer | Modules | Named axiom reports |
|---|---:|---:|
| Physical and exterior proofs | 102 | 740 |
| Ordinary determinant and pressure modules | 56 | 240 |
| Native, charge and separation | 3 | 16 |
| Field algebra | 1 | 39 |
| Centered proof | 24 | 101 |
| New sources with 173 theorems | 51 | 216 |
| Joint public clients | 6 | 216 |
| Total | 243 | 1,568 |

Physical, exterior, native and field inputs use `00127d9dee63e326ffd064cd3e2f9d3d77dc93bc`. The ordinary proof uses `2476233047e956928bff0bae7ad141cf84db8288` from [#1787](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1787). The centered read uses `211ec8ecc1457fa4759f61ccbab9b4d78cdc5218` from [#1810](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1810). The sole header adaptation is [the original field file](../post100_actual_physical_source35_20261230/B7/contact-evaluator/LatticeGap/Fields.lean) as `CommonFieldsInput`. The reduced Mathlib header and added named reports are checked against a separate digest. The original declarations are unchanged. A staged replay can reuse upstream objects with matching source, digest and axiom records. The final command above rebuilds the whole dependency closure.

## Independent finite diagnostics

* [Rational algebra](check_defect.py) has 8,617 checks and witnesses. Synthetic charge, reflection and kinetic blocks include index zero, two and four of both signs where applicable, plus balanced kernels and nontrivial rotations. Fraction-free elimination checks ranks and determinants without tolerances. There are 158 violations of a putative extra mass power, 154 nonzero sharp cases, 20 saturated massless words and 224 general mixed border checks. Synthetic blocks test the algebra. No index-two gauge field is asserted.
* [Exact truncation](check_truncation.py) has 15,248 checks and witnesses. It compares the subset formula, convolution and rational Lagrange reconstruction, tests optimized thresholds at degeneracies, zero support, binomial extraction, fixed moments, the sharp second-moment constant and the degree obstruction.
* [Original AP matrices](check_physical.py) use NumPy and the digest-checked link builder from [the native centered test](../mass_gap_u04_centered_border_20261230/check_native.py). There are 11,264 checks and witnesses on five $2^4$ backgrounds with zero index, including two flat torons with eight null modes, nonconstant perturbations and transported rows. The tests compare the two chiral grades, mass interpolation, exact and partial volumes, rational trace probes and centered determinants. A ten-row near-cancellation motivates two independent Pfaffian evaluations. The signed recurrence is compared at the scale of its absolute matching sum, and the pivoted skew elimination is compared to the log determinant of the full border. The two saturated singular cases use the full skew border directly. No bulk inverse is evaluated in those cases. The largest scaled equality error in the reported run was below $4.5\cdot10^{-13}$.

These computations test the finite estimates. They provide no probability bound uniform in the cutoff or volume.
