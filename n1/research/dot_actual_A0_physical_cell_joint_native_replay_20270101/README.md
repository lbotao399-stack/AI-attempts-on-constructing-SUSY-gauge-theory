# Literal physical A0 cell restriction and common-lift chain replay

The original actual physical cell symbol and Fourier coefficient definitions have been split out verbatim from `OriginalActualPhysicalFlatSymbolEntry851` into `Native/OriginalActualPhysicalFlatCellCore851.lean`. The full historical module is retained; a combined build must import the core and remove duplicate declarations. The new exact theorem `actualA0PhysicalCellRestrict432` identifies the actual complex A0 cell's restriction to real physical momenta with the original finite physical cell symbol. The alias center is the **integer** cast of the natural floor `(L-1)/2`; the equality uses `Int.natCast_ediv` before the complex cast. No saturated offset or changed phase is used.

## Native replay

After a clean cloud environment recovery, the native toolchain was restored from Lean v4.32.0, Lean commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`; Mathlib commit `81a5d257c8e410db227a6665ed08f64fea08e997` with pinned dependencies. `DEPENDENCIES.tsv` records the 69 exact selected source modules in dependency order, including the two new sources, and each SHA256. Previously archived source-only duplicates were not substituted for corrected native versions. The build used `--trust=0`. The final roster check reports 69 passed, zero failed, zero blocked, reusing only unchanged successful objects compiled in this fresh recovery environment. The joint import `Audit.lean` was subsequently verified: all three roots report only `propext`, `Classical.choice`, and `Quot.sound`. Exact logs are included. Independent Author narrow source/statement review accepted the integer-cast physical restriction and the two common-lift strip roots.

For a fresh serial replay, provide the repository checkout containing these archived source paths and the pinned Mathlib and dependency library search paths:

```
python3 replay.py --repo /path/to/repository --lean /path/to/lean --lean-path /path/to/mathlib/lib/lean:/path/to/other/pinned/libs --out /path/to/empty/replay-directory
```

The script verifies all 69 source hashes and runs the actual dependency order and joint audit. The script is a portable reproduction of the recovery replay, not a claim that a second completely fresh serial run has been executed.

Scope: fixed actual bare and hard-two diagonal history, actual common analytic cell strip across all lifted displacements and literal physical real restriction. Does not prove quantitative history-uniform strip, Fourier coefficient bounds, full physical M/N/stationary row binding, or any complete U1 gate. No score change.
