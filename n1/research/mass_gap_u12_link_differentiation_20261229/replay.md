# Replaying the finite link calculation

Run from this directory in the repository. Use Python 3 with NumPy,
the Lean 4.19.0 toolchain and the materialized package revisions and
Mathlib build of [the formal project](../mass_gap_formal_20261227/).
The Git comparison needs commit `2a99be2de6cea0c57f0409e01b36778a66a3fb76` locally.

```sh
python3 -I -B -W error verify.py --git --sources-only
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B -W error verify.py --git --finite-only
python3 -I -B -W error -u verify.py --git --lean-only --jobs 2
```

Omit the last choice flag to run both checks. The environment variable
`LEAN_REPLAY_TIMEOUT` changes the per-command timeout in seconds.
The default is 14400. Progress reports are printed as each module passes.
The replay can be long on a shared CPU.

## What to verify

1. [verify.py](verify.py) checks the digest of [inputs.json](inputs.json),
   the source blobs and the dependency graph. It expects 249 U01/U02
   input files and 29 native Ward files with 1,650 input reports.
   The 47 new Lean files give 238 theorems and 311 named reports.
2. [check_words.py](check_words.py) compares the full vector and its
   Gaussian reading with exact integer polynomial interpolation.
   There are 10,531 checks in dimensions 2, 4 and 6. The data include
   196 nonzero reading derivatives, 94 at a vanishing vacuum and
   108 lists with repeated labels. Altering drift, the old pair,
   scalar birth, sign, spin or gauge density is detected.
   These are independent finite algebra tests with general skew matrices.
3. [check_links.py](check_links.py) uses 301 numerical checks on four
   $2^4$ AP backgrounds. It compares a spectral derivative, a differentiated
   sign iteration and a finite difference. It also checks the Wilson and
   transport tangents, the Majorana form and numerical collar quadrature.
   All tolerances are in the script. These comparisons test implementation
   and conventions. They are not estimates on a continuum limit.
4. The Lean path for the full replay is a new temporary source tree and
   the pinned package libraries. It excludes any prebuilt XuGap library.
   The toolchain, manifest and each package revision are checked.
   The verifier runs `lean -j1 --trust=0` on the dependency closure.
   Six final clients each import the entire new package and repeat the
   311 reports in blocks of at most 60. The total is 331 compilations.
   The report checker rejects missing names, extra output, duplicate reports,
   and axioms outside `propext`, `Classical.choice` and `Quot.sound`.

For code review start at [WardIndexMixed](WardIndexMixed.lean) and follow
[the proof map](README.md). A successful source check or numerical run
alone is insufficient evidence of a completed Lean replay.
