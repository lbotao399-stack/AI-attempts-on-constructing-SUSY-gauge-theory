# Replay

Run from this directory in a checkout containing the [source inputs](inputs.json). Use the [pinned Lean toolchain](../mass_gap_formal_20261227/lean-toolchain) and the [manifest](../mass_gap_formal_20261227/lake-manifest.json) in the existing XuGap project. The Mathlib dependencies must already be built. The local Lean files have no special build requirement beyond that project.

```sh
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_gram.py
python3 -I -B -W error check_profile.py
python3 -I -B -W error check_overlap.py
python3 -I -B -W error verify.py --git --jobs 2
```

[The strict verifier](verify.py) checks the manifest digest, upstream SHA-256 hashes, Git tree entries with `--git`, dependency closure, direct report inventory and local declarations. It replays in a fresh directory with only that directory and the pinned package libraries on `LEAN_PATH`. It invokes `lean -j1 --trust=0` and checks every named report against the allowed set `propext`, `Classical.choice` and `Quot.sound`. Public clients import all local files simultaneously in seven blocks of up to 40 checks. Diagnostic lines and failed reports are errors. Omitting `--git` skips the source tree lookup when Git objects are unavailable. The file digests are still required.

| Scope | Files | Named axiom reports |
|---|---:|---:|
| U01 and U02 inputs | 54 | 441 |
| New modules with 206 theorems | 63 | 258 |
| Joint clients | 7 | 258 |
| Total | 124 | 957 |

The source-only mode checks file provenance and the declaration inventory. It does not invoke Lean. A staged replay can reuse already checked, byte-identical sources and objects. The last command above always builds its own U01, U02 and local objects in a new directory. A passing result concerns this finite proof and the conditional implication. It cannot verify the missing uniform estimate.

## Independent arithmetic

* [The Gaussian integer program](check_gram.py) compares the actual permutation formula, exterior multiplication and fraction-free determinants. Its 8,798 assertions and witnesses include 1,002 bordered squares, 1,002 equation-row squares, 141 nonzero words at vanishing vacuum, 186 detections of replacing transpose by adjoint, and 2,100 directional comparisons. It separates the test of row direction from the cheaper uniform norm.
* [The rational program](check_profile.py) performs 18,216 checks on exact roots, filter bounds, scale changes, the mesh and positive mixtures with singular components. Multiplicities $4p$ turn the determinant root into a rational function in the sampled examples. The original and auxiliary weights give different moments in every tested mixture.
* [The NumPy program](check_overlap.py) performs 1,362 numerical checks. It constructs two identity-based and two commuting toron backgrounds on the actual $2^4$ AP lattice. It also checks the free Fourier expressions through side 32. It factors $S^4+t^8 I$ before taking the log determinant to avoid cancellation at small $t$. It uses fixed link and row seeds. These are diagnostics, with a tolerance of $10^{-8}$, not a proof by numerical sampling.

Only the third arithmetic program needs NumPy. No program fetches dependencies or edits a score, definition or review record.
