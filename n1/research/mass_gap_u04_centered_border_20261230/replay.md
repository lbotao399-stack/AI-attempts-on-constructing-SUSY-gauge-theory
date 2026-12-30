# Source map and verification

Use the [XuGap toolchain](../mass_gap_formal_20261227/lean-toolchain) and [project manifest](../mass_gap_formal_20261227/lake-manifest.json). From this directory, with those libraries already built, run

```sh
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_centered.py
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_native.py
python3 -I -B -W error verify.py --git --jobs 2
```

[The verifier](verify.py) checks the [input manifest](inputs.json) including SHA-256 hashes, Git blobs at the recorded commits with `--git`, the transitive import closure, local declaration coverage and expected reports. Source-only mode checks the inventory without compiling. The last command builds in a fresh temporary module tree, with only that tree and the pinned package libraries on `LEAN_PATH`. Each compilation uses `lean -j1 --trust=0`. Every report must have only the standard axioms `propext`, `Classical.choice` and `Quot.sound` or a subset. The three upstream `ActualFilledCentered` files alone have the unused-section-variable lint disabled. Diagnostics on the replay are errors.

| Layer | Modules | Named axiom reports |
|---|---:|---:|
| Existing physical and exterior inputs | 100 | 720 |
| Ordinary determinant and comparison | 54 | 235 |
| Native, charge and separation | 3 | 16 |
| Field algebra input | 1 | 39 |
| New modules with 94 theorems | 29 | 117 |
| Joint public clients | 3 | 117 |
| Total | 190 | 1,244 |

The first, third and fourth groups come from `00127d9dee63e326ffd064cd3e2f9d3d77dc93bc`. The second comes from `2476233047e956928bff0bae7ad141cf84db8288` in [#1787](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1787). The verification recipe is explicit about one import adaptation. [Fields.lean](../post100_actual_physical_source35_20261230/B7/contact-evaluator/LatticeGap/Fields.lean) is staged as `XuGap.CommonFieldsInput` with a reduced Mathlib header and appended named reports, following the [cell proof](../mass_gap_u04_filled_cells_20261229/replay.md). The original file and the staged bytes are separately hashed. The physical definitions themselves are unchanged. The local modules and all other Lean inputs use their original bytes.

## Additional checks

* [Exact tests](check_centered.py) perform 1,323 checks and witness counts with Gaussian integers and rationals. They compare the signed recurrence with a direct coefficient and determinant, test zero vacuum, saturation, order, omitted and reversed corrections and two path stencils. Counts of sensitivity witnesses concern instances that distinguish an incorrect formula.
* [Numerical tests](check_native.py) use NumPy and the digest-checked [AP overlap construction](../mass_gap_u04_actual_ward_gram_20261230/check_overlap.py). Five backgrounds on a $2^4$ torus include two flat resonances with eight null modes and a link-dependent transported row example. The 2,074 checks cover the contact, shear, phase, clip and endpoint. A massless array with four plus and two minus entries on an index-zero background is checked directly for zero. The phase of a zero determinant is undefined.

The finite tests help detect convention and translation mistakes. They establish no law uniform in lattice size. A staged trust-zero run can reuse audited byte-identical upstream sources and objects. The clean replay above recompiles those inputs. Neither replay identifies a renormalized physical dictionary.
