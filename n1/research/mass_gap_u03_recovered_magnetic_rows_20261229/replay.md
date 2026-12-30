# Rebuilding the recovered calculation

Use Python 3.9 or newer and a clone containing both Git trees specified
below. Start at the repository root.

```bash
cd n1/research/mass_gap_u03_recovered_magnetic_rows_20261229
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error -m unittest discover -s .
```

## Proof inputs

[verify.py](verify.py) follows the full project import graph from
`Recovered.Complete` and checks reachability of the local sources.
The source tree is pinned at
[d961b799](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d961b79957032effab09e37f6815ff60fd41ccd7)
with the single historical `XuGap.lean` import list from
[b861ff27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b861ff272878c7f5121363e73bce8288b78eccd2)
as used by `OperatorTransfer`. Each donor is read from a matching
Git blob or from matching working bytes. Its relative path and
SHA-256 are registered in `donors.json`. The expected digest is
`090284829d3e02d4ed85a2074305670447bffa6b246bc03826592b4979558d4e`.
The driver also checks the applicable earlier overlap audit hashes.

The eight direct roots checked for inclusion are `CellTerminal`,
`TwistRows` and the following six in `XuGap`.

* `ActualStationaryVariableRecovery948`
* `ActualStationaryReflectedPairReality948`
* `ActualStationaryTwoPhaseReality948`
* `ActualStationaryReflectedGraphRegistration948`
* `ActualStationaryCurvedQ0Source948`
* `ActualStationaryCompleteGeneratedRead948`

Use Lean 4.19.0 (`6caaee842e94`) and build the packages of the
[XuGap manifest](../mass_gap_formal_20261227/lake-manifest.json)
under `../mass_gap_formal_20261227/.lake/packages` at their listed
revisions. The full Mathlib aggregate is needed, at
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The toolchain and package
builds are trusted inputs. The driver checks the package revisions,
checks for shadowing of the project roots by package build outputs,
and sets the Lean search path to the output tree and the package
libraries.

## Full check

```bash
work=$(mktemp -d)
python3 -I -B -W error -u verify.py --jobs 2 --out "$work/original"
python3 -I -B -W error audit_replay.py "$work/original"
```

The output directory must be new. Each project module is compiled
with `lean -j1 --trust=0` and a per-process timeout of 21,600 seconds.
The driver expects the source's individual `#print axioms` reports,
including 72 guarded checks in `LocalBounds.Small` which it queries
again after import. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. It checks every explicitly
named local definition, abbreviation, structure and theorem in the
declaration format used here. Lean-generated auxiliaries do not
have separate reports. A final import of `Recovered.Complete` alone
rechecks the 774 names together. The simple textual screens in the
driver help catch mistakes. The formal evidence comes from Lean.

[audit_replay.py](audit_replay.py) restages the sources, checks
each file and both manifests, parses the saved logs with a second
parser and requires the fully qualified local names and the joint
axiom report to match the individual reports. Its fingerprints use
SHA-256 of sorted indented JSON with a trailing newline, except
for the public log which uses the file text. This is a consistency
check of replay output. It does not load objects or authenticate
arbitrary cached artifacts.

| Scope | Lean modules | Individual reports |
|---|---:|---:|
| Pinned imports | 1,707 | 9,161 |
| This directory | 158 | 774 |
| Total before joint check | 1,865 | 9,935 |

## Finite tests

The 33 Python tests include the noncommuting jet algebra, curved
inverse reserve, reflected paths, slot order, price recovery, winding
multiplicities, ordered volumes, signed comparisons and Haar floor.
The separated tests exercise windows, moving contact mass, disjoint
sets of successful stages, derivatives in both slots and cancellation
of the common center. The log tests cover mutations and ambiguity
in namespace resolution. These examples do not verify a physical
estimate or replace the formal proofs.

## Replay record

On 29 December 2026 UTC the source check and all 33 tests passed.
The original 1,707 imported modules passed with 9,161 reports.
The staged replay uses the driver functions with previously compiled
modules from the same work session. The 1,668 common imports were
shared with the original magnetic checks. The remaining 39 imports
were compiled in this run. Resumption checked SHA-256 receipts for
the source, object and report of each reused module in dependency
order. Local changes invalidate their dependents. All imports in
this replay retain their original context, including the 37
`import Mathlib` headers. A narrower development tree is excluded
from these counts.

The final staged run completed on 30 December 2026 UTC, exit 0.
All 158 local files passed. The joint check from `Recovered.Complete`
matched all 774 individual reports, and the separate audit passed
with the counts above.

| Audited item | SHA-256 |
|---|---|
| Sources | `46c25edcb4033e7e9f3ea254cb9e84070005060fac57af12211c69dd9645d84e` |
| Local sources | `bd85d03077fd876e8f16831ac1b66b1f16a491b2d0159b6b607042a4a22bb09a` |
| Reports | `9efc76dfae9b465295bb443c38e9d3ce3ac20e183b798265d8b40088f123cf64` |
| Local reports | `47210f5e50a54e10cc17b3d4b2396ee099e28f22e2b22fd2fbf530f6122a8aad` |
| Joint log | `e1dae9c65cef7e445267902ca145859aec40ccaf6e8384977ae4411729519723` |

The figures in this record are for the staged proof with the exact
imports. A separate clean run of the command above started on
29 December. Its result is pending as of this revision.
