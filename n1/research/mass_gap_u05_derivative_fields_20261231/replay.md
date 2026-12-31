# Reproduce the derivative and dimension proof

Run from this directory in a checkout with full Git history.
I used Git, Python 3.12.14, elan, Lean 4.19.0 (`6caaee842e94`)
and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Use the [official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/mass_gap_formal_20261227)
for the locked dependencies. Build its libraries including
`Mathlib.olean` first. [verify.py](verify.py) checks the lock
digest, compiler version and the dependency Git revisions.
The [matrix checks](checks.md) need only Python's standard library.

## Immutable inputs

[inputs.py](inputs.py) reads Git blobs and reconstructs the
import graph. It uses 2,107 modules from the
[historical GoT build](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227).
The other 334 [paths](inputs.tsv) are pinned to
[fa3cc575c22a579d39aab5ec513fa9926e0292f7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fa3cc575c22a579d39aab5ec513fa9926e0292f7). The entry modules for the supplemental
inputs are `LatticeOpen.Leaves`, `LatticeDag.Ordered.Root`,
`LatticeDag.FreeLevel`, `OneChoice.Split` and `LatticeMove.Reflected`.
The upstream sources are used byte for byte. The build checks
coverage of both the historical graph and the new root.
There is no import from a changing working tree.

## Commands

A complete source build in a fresh directory can take hours.

```sh
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
python3 -I -B -Werror -u verify.py --sources-only
python3 -I -B -Werror check_matrices.py
stage=$(mktemp -d)
python3 -I -B -Werror -u verify.py --out "$stage/all" --jobs 2
python3 -I -B -Werror -u audit_build.py "$stage/all"
python3 -I -B -Werror -u test_audit.py "$stage/all"
```

For an independent staged rebuild with retained historical inputs,
use a new directory for each output.

```sh
python3 -I -B -Werror -u verify.py --build-inputs-only \
    --got-objects "$stage/all" --out "$stage/inputs" --jobs 1
python3 -I -B -Werror -u verify.py --input-objects "$stage/inputs" \
    --out "$stage/second" --jobs 2
python3 -I -B -Werror -u audit_build.py "$stage/all" --compare "$stage/second"
```

* `--got-objects DIR` reuses only the complete historical input
  graph. `--input-objects DIR` reuses all 2,441 inputs. Both options
  compare the associated source bytes. Use only trusted builds.
  The source comparison alone cannot authenticate a compiled object.
* `--replay-only DIR` repeats the kernel check on an existing output
  and writes the generated driver, roster and kernel log there.
* [audit_build.py](audit_build.py) checks a retained build. It
  recomputes reachability, the local declaration inventory,
  individual and joint axiom reports, the driver and the recorded
  object digests. [test_audit.py](test_audit.py) changes one input
  at a time in a private copy. It unlinks the test path before
  writing to it. The audit does not rerun the proof checker.
* The binary digests identify this toolchain's output. A mismatch
  requires investigation before claiming reproducible object files.

## What was checked

On 31 December 2026 UTC I compiled the 22 local modules with one
Lean thread per process, `--trust=0` and `-DwarningAsError=true`.
The first build called the builder functions directly with 2,441
verified input sources and retained objects. It repeated every
axiom query under one import in `PublicCheck.lean`. I ran
`verify.py --replay-only DIR` on that build. The kernel check
finished at 06:09:36 UTC.

For the second build I kept the 2,107 historical objects, recompiled
all 334 supplemental modules with `--build-inputs-only`, then ran
`--input-objects` for the 22 local modules and joint test above.
The workspace restarted during kernel replay. I reran
`--replay-only` on the retained second build, which passed at
06:59:07 UTC. The two kernel logs agree. At 06:59:17 UTC the
`--compare` audit confirmed byte equality of the 2,463 project
sources and objects and the joint object. The two builds share
the historical inputs and the Lean installation.

The kernel run re-elaborates `GoT.Defs` and `GoT.Stmt.Root` in
isolation. It checks the statement and theorem, the origins and
kinds of the local roots and their transitive dependencies.
The generated Lean driver also checks the form of the predicates,
the reconstruction hypotheses and conclusions, the order of
choices for a new schedule and the fixed-schedule conclusion.
The whitelist is `propext`, `Classical.choice` and `Quot.sound`.
These checks refer to [the four implications](Result.lean).
They do not certify that the interacting fields satisfy the inputs.

| Check | Observation |
|---|---|
| Project sources and import edges | 2,463 and 4,449 |
| Local declarations | 254 theorems, 99 definitions, 17 structures and one abbreviation |
| Matching axiom reports | 365 with all three allowed axioms, four with just `propext` and `Quot.sound`, two with none |
| Kernel | 10,407 modules including libraries and 77,861 replayed constants |
| Audit controls | 81 rejected mutations and one rejected compiled object mismatch |

The digests use SHA-256.

| Item | Digest |
|---|---|
| 334 input paths | `88ed3f1a18f41eef6128618de2b33a9afe761fed546601351e39f9c8de35dc52` |
| Complete upstream manifest | `461a16d11d73dbfd66721a4224a1b1f0492b1ad88c456bce5b269d7ac491272b` |
| `manifest.json` | `c427bf82eb06925b7ba28765c4cd924029400e7527c688a06bbf66cfe37be048` |
| `roots.txt` | `7439b577f3dc5268be811a3eb1967c23efd9ba010342ac5ada3195154e693d47` |
| `Replay.lean` | `249fbc55970a9fbc8dbe572cb61e8a1856af81dc574697a12c6eef810e793938` |
| `readings.json` | `b1504bed1f42e98aa179746555fc8a4e4be6b7e1f26332ecbdcc168fbda1b94e` |
| Project objects and joint object | `ad10764ae1268965cec5258dae6ce830fef84b911d4756e9daa5aeb36da64ed6` |
| Project sources and objects in the comparison | `3a419843238f13bd4583600b88dee55d523e75c1c77125478dc04fecf8fffc1f` |
