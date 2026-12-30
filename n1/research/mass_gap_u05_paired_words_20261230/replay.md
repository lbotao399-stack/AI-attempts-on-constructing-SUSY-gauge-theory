# Reproduce the ordered comparison

Run from the directory containing this page, with the full Git history
and the locked packages built under [the official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/mass_gap_formal_20261227).
The proof run uses Git, elan, Lean 4.19.0 (`6caaee842e94`),
Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the Python
standard library. For the numerical controls I used Python 3.12.14,
NumPy 2.3.5 and SciPy 1.17.0.

[inputs.py](inputs.py) reads the 2,107 reachable sources of the
[historical GoT theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227)
from Git. The other 408 pinned upstream modules are in
[inputs.tsv](inputs.tsv). They include the lattice definitions,
the ordered comparison target and the [twisted vacuum calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/mass_gap_u05_twisted_vacuum_20261230/README.md).
The manifest gives the import graph, source digests, Git object
identities of inherited sources and local axiom queries.

## Commands

Use a fresh output directory. The complete build can take hours.

```sh
python3 -I -B -W error verify.py --sources-only
stage=$(mktemp -d)
python3 -I -B -W error -u verify.py --out "$stage/all" --jobs 2
python3 -I -B -W error audit_build.py "$stage/all"
python3 -I -B -W error negative.py "$stage/all"
python3 -I -B -W error check_words.py
python3 -I -B -W error check_contacts.py
python3 -I -B -W error check_history.py
```

* With `--got-objects DIR` the builder reuses only the 2,107
  historical objects. With `--input-objects DIR` it reuses the
  2,515 upstream objects. Both modes compile all local files.
  Each reused object must have its corresponding `.lean` at
  the same module path. Use only trusted objects. A match of
  source bytes cannot authenticate an object.
* Add `--build-inputs-only` to a fresh or historical-object build
  to stop at the 2,515 upstream files. `--sources-only` needs no
  Lean objects.
* `python3 -I -B -W error -u verify.py --replay-only "$stage/all"`
  repeats just the kernel pass on a retained build, rewriting
  the driver, roster and kernel log.
* [audit_build.py](audit_build.py) checks a retained run. With
  `--compare DIR` it audits both runs and compares the bytes of
  every project source and object. [negative.py](negative.py)
  changes one file at a time in a separate tree. A log check
  alone cannot establish that the proof ran.

## Verification record

The first reported proof run used the command above with
`--input-objects` and two jobs, one thread per Lean process,
`--trust=0` and warnings as errors for the local files.
I ran the source check, both audits and all three controls.
Every module asks about its own declarations. A fresh process
then imports only [Result.lean](Result.lean) and asks about them all.
This catches missing imports and disagreements in axiom reports.

The kernel check recompiles `GoT.Defs` and `GoT.Stmt.Root`
separately and compares the objects. The extension of the pinned
driver checks module, name and kind of each local root. It checks
the types of `verified`, `finite_bound` and `mean_criterion`
and the target of `analytic_reflection`. In particular the latter
must conclude `LatticeDag.Ordered.ReflectionPositiveO` for the
original trajectory and notes after the convention, continuity
and comparison premises. The replay checks the reachable proof
dependencies, including the historical theorem. The Lean installation
and built libraries remain trusted. The scientific interpretation
of the formal definitions requires a separate scope review.

| Check | Observed |
|---|---|
| Project sources and project import edges | 2,737 and 4,784 |
| Local files and declarations | 222 and 1,001 |
| Kinds | 698 theorems, 259 definitions, 14 abbreviations, 30 structures |
| Both sets of 1,001 axiom reports | 973 with the three standard axioms, 12 with `propext` only, 11 with `propext` and `Quot.sound`, 5 empty |
| Kernel | 10,681 modules overall, 77,093 constants, accepted `GoT.gapOfTheory` and all local roots |
| Sensitivity of the retained-run checks | 40 rejected mutations and one detected object mismatch |

SHA-256 digests for comparing builds follow.

| Item | Digest |
|---|---|
| `inputs.tsv` | `0eb50941d21b740fede8901e9a4788d7455b77f01e00d78482bdfe42f3614ae5` |
| Upstream graph and sources | `79c3c1438a8df51495896919f8fe700d766b8dc498eab373fd2edc6724442073` |
| `manifest.json` | `e535837eee5f4b876781e3473ea160c9deff7394620a50d00c34ea91946a10f1` |
| `roots.txt` | `605dcb7b5629c4915ecc033377968a1b090b25a8e710ad945b4820b9f092cce7` |
| `Replay.lean` | `bc202a7f15a69d225329825f177daff1838b75c1cedc83eac85b9bbf16b8332c` |
| `readings.json` | `4cd6019bacb22f15e60b151be6aeb38ebff6a6fa71faa3fe3ac7444b401296ad` |

## Independent controls

[check_words.py](check_words.py) compares exterior minors,
signed transport and left and right evolution on eight CAR modes,
two sites and one color. The largest discrepancy in 10,368 complex
readings was $1.52\cdot10^{-14}$. The 32 Gram tests gave minimum
eigenvalue $-3.8\cdot10^{-15}$, within rounding error. Changing
the order, phase, coefficient conjugation, mass, parity operator
or transport gave discrepancies of 81.9, 21.7, 79, 16.8, 21.7
and 7.54.

[check_contacts.py](check_contacts.py) uses Gaussian integers
for the action of the field rows on arbitrary right vectors.
It checked 21,840 operator rows, 6,046 vacuum rows, 7,225 pairs
of disjoint packets and 48 triples. Removing the contact term,
changing its site test, reversing its sign or changing its
position parity was detected in 1,500, 1,448, 1,500 and 1,312
cases respectively.

[check_history.py](check_history.py) tested 84 scalar tables with
316,736 site entries. Four changes of orientation, center, axis
and conjugation failed in 30, 56, 48 and 82 tests. Across 24
pairs of four-link laws the largest ratio of the integrated
absolute difference to the allowance was 0.1008. Across 28
noncommuting sums the largest relative charge was 0.03552.
Reversing the order changed a sample by 0.06375. These controls
probe finite identities and estimates. They do not bound the
interacting comparison error.
