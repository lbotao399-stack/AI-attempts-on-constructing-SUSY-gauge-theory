# Reproducing the history checks

[Overview](README.md) · [Application checks](scope.md)

Use Python 3.11 or later, Lean 4.19.0 (commit `6caaee842e94`) and the
dependencies specified by the [formal project](../mass_gap_formal_20261227/lake-manifest.json).
Make the Mathlib dependencies available there first, including
`Mathlib.Tactic` for the original inputs. A different copy of the
same pinned project can be selected with `--project`. Run here with
the pinned Git objects available.

```sh
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error verify.py --git --finite-only
python3 -I -B -W error -u verify.py --git --lean-only --jobs 2
```

The [verifier](verify.py) checks the graph, file hashes, report
lists and import closure. `--git` also matches source bytes to the
trees in [the manifest](inputs.json). The 231 pinned Lean inputs
carry 1,341 named reports. The new 42 modules contain 157 theorems
and 215 named reports. The full command builds from source in an
empty temporary directory, using the package libraries alone.
Four additional clients each import all local modules and together
repeat every local report. The per-process limit is 14,400 seconds
unless `LEAN_REPLAY_TIMEOUT` is set. Each invocation uses
`lean -j1 --trust=0`. Only `propext`, `Classical.choice` and
`Quot.sound` are allowed in the reported axiom sets.

## Finite controls

[check_history.py](check_history.py) makes 44,167 exact checks. Two
enumerations of cyclic repair weights agree through length seven.
An alternating proper cycle of length four receives zero weight.
The test also compares raw sampling by translated noise and by
density, three orders of integration of a signed read, and
marginals and variation before and after projection. Null tags
can have different predictions. An active forgotten bit makes
the one-sided flag charge necessary. The group grid here implements
finite identities and does not approximate Haar integration.

[check_transport.py](check_transport.py) makes 5,400 exact checks
with rational unit quaternions and the Pauli frames. The examples
use sides two through five, positive and reversed steps, all-four
antiperiodic seam signs, path products, branches, changes of frame,
chirality, paired rows and a deliberately wrong partner map.

The combined finite count is 49,567. These are regression tests.
The body of each mathematical claim is in the Lean sources. An
inventory pass or a finite run does not certify a fresh Lean replay.
