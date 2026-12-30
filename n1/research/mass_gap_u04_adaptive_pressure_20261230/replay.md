# Reproduce the finite checks

Use a checkout containing the pinned revisions in [`inputs.json`](inputs.json), with prebuilt package libraries for the [existing Lean toolchain](../mass_gap_formal_20261227/lean-toolchain) and [package manifest](../mass_gap_formal_20261227/lake-manifest.json). Run here.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_coefficients.py
python3 -I -B -W error check_separation.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B -W error check_backgrounds.py
python3 -I -B -W error verify.py --git --jobs 2
```

The [verifier](verify.py) checks hashes, Git tree identity with `--git`, import closure, declaration coverage and expected axiom reports. The last command builds every source at `lean -j1 --trust=0` in a fresh temporary tree. Only that tree and pinned package libraries enter `LEAN_PATH`. Each declaration's report must use a subset of `propext`, `Classical.choice` and `Quot.sound`. Extra output, missing or repeated reports, diagnostics and failed subprocesses are errors. The existing three `ActualFilledCentered` imports use the original unused-section-variable lint exception. The `CommonFieldsInput` adapter changes the broad imports and appends reports on the original declarations, with a separate hash, as in [the centered proof](../mass_gap_u04_centered_border_20261230/replay.md).

| Layer | Outputs | Reports |
|---|---:|---:|
| Finite overlap and exterior | 102 | 740 |
| Ordinary determinant and pressure | 46 | 217 |
| Native adapters and fields | 4 | 55 |
| Centered proof | 17 | 73 |
| Index and fixed degree | 45 | 203 |
| Positive mass identities | 14 | 87 |
| New sources with 112 theorems | 32 | 146 |
| Joint public clients | 4 | 146 |
| Total | 264 | 1,667 |

The clients each import every new module, and together repeat the 146 local reports in blocks of at most 40. An author-side staged replay can reuse trust-zero imports with matching input bytes, transitive hashes, compiled artifacts and reports. Source inventory, staged verification and a fresh full replay are separate checks. The published full command does not require author caches.

## Independent calculations

- [Coefficient checker](check_coefficients.py) · 18,617 exact integer and rational checks. Explicit subset enumeration is compared to the dynamic polynomial. The tests cover signed exchange, adjacent degree bounds, insertion and factorial moments, the optimal integer constant, ties, null events, the physical chord and 380 deterministic searches with up to 96 slots.
- [Separation checker](check_separation.py) · 2,378 exact checks of the two synthetic laws including 61 moving scales. See [the accompanying analysis](separation.md).
- [Background checker](check_backgrounds.py) · 13,998 numerical table and 1,464 original matrix checks, using NumPy. It verifies the digest of [the existing positive comparison checker](../mass_gap_u04_positive_resolvent_20261230/check_original.py), which verifies the [original AP builder](../mass_gap_u04_actual_ward_gram_20261230/check_overlap.py). Eight actual side-two configurations include two rank-deficient backgrounds. Separate synthetic spectra force the crossing through index 161. The 288 atomic mixtures include six masses down to $10^{-12}$, six radii and four weight prescriptions on each of the two rosters. The largest scaled equality error in the table checks was below $2.65\times10^{-10}$. The tests use log units to avoid underflow.

The mixtures test the finite probability identities. They are not quadrature for the interacting lattice or numerical evidence for the uniform hypothesis. The finite Lean argument and the written counterexamples have separate roles.
