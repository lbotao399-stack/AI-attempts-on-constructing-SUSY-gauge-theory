# Replaying the magnetic physical-test and regularity estimates

Use a clone with the two commits below and Python 3.9 or newer. These
quick commands run from the repository root.

```bash
cd n1/research/mass_gap_u14_magnetic_dirac_regularity_20261229
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --focused --sources-only
python3 -I -B -W error test_logs.py
python3 -I -B -W error test_regularity.py
python3 -I -B -W error test_physical.py
```

[verify.py](verify.py) walks the transitive closure from
`Regularity.Conclusion`. The inputs are fixed by Git trees at
[a002e876](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a002e87657453c850337ec0c5d6a2112a4485110)
and, only for the 19-import `XuGap.lean` aggregate used by
`OperatorTransfer`, [b861ff27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b861ff272878c7f5121363e73bce8288b78eccd2).
The latter keeps the original import surface. The driver compares
working bytes with the Git blob or obtains the frozen blob directly.
It checks the donor catalog SHA-256
`34003defd7ab5ebdef2443f0e1fe7687ad1fa7b4148679f3b96dd614da811d22`, the local
file list, reachability, explicit declaration reports and a source
screen for additional trust. The screen is a guard against mistakes.
The compiler and axiom reports supply the proof checks.

## Rebuild

Use Lean 4.19.0 `6caaee842e94` with the packages in the
[XuGap manifest](../mass_gap_formal_20261227/lake-manifest.json)
built at those revisions under `../mass_gap_formal_20261227/.lake/packages`.
Mathlib is `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The package builds must be trusted. The driver checks revision
identities and excludes project libraries in their search roots.
The default rebuild needs the full `Mathlib` aggregate.

```bash
work=$(mktemp -d)
python3 -I -B -W error -u verify.py --jobs 2 --out "$work/original"
python3 -I -B -W error audit_replay.py "$work/original"

python3 -I -B -W error -u verify.py --focused --jobs 2 --out "$work/focused"
python3 -I -B -W error audit_replay.py "$work/focused" --focused
```

Each rebuild starts in a new directory. All project sources compile
with `lean -j1 --trust=0` and a per-process timeout of 21,600 seconds.
The driver repeats 72 guarded reports in `LocalBounds.Small` and then
imports `Regularity.Conclusion` alone to recheck every named local
declaration. Permitted axioms are `propext`, `Classical.choice`,
`Quot.sound`. [audit_replay.py](audit_replay.py) independently
restages and compares the sources, parses the logs, requires full
local declaration names and checks the public reports against the
individual reports. Its hashes use sorted, indented JSON with a final
newline, except the public log hash which uses the actual text.
This is a consistency check of existing output. It cannot authenticate
an arbitrary object or replace a fresh compiler run.

## Focused context

Only `--focused` applies [imports.json](imports.json) to staged
donors. 35 aggregate importers get explicit Mathlib subimports. In
all, 52 files change in a dependency cone of 753 donor modules.
The names and before/after hashes are recorded in `focused.json`,
whose SHA-256 is `7873fb379913e3e504a763ec64028f301ce434ac0ddc77cf953361bb9e9f837b`.
The local Lean files never change between modes.

Under the narrower imports, the default instance size was insufficient
at `EightRead.eight_small` and `WilsonLift.linkMap`. Their local limit
is 8192. Two proofs needed specialization. The scalar-tower search in
`XuGap.ActualNativePhysicalSignComparator` failed, so the scoped step
uses definitional equality. `WilsonAction.mean_action` hit a reduction
limit, so the scoped proof identifies the terms via `link_eval` and
`mean_value` before applying `tsum_congr`. The types are preserved in
source. These are changes in elaboration context and two proof terms.
We report the original and focused runs separately.

## Observations on 29 December 2026 UTC

Both source-only modes and the test commands above passed. The
focused build was run in stages using the driver's source, build and
public-check functions. For resumption and sharing of this session's
fresh dependency builds, each reused module was checked against its
source, object and report SHA-256 receipt in dependency order. The
packaged rebuild commands do not have a cache-reuse switch.

```json
{
  "local_modules": 140,
  "local_reports": 798,
  "local_reports_sha256": "fd57e9ec880a42332f4c11825f16f1ff65c0b283fe64a787bba7683b24a0d981",
  "local_sources_sha256": "7bc658d24dba862f6acc39e203593b2a0d2db681f064ea95c75451e2ec4e5a49",
  "mode": "focused",
  "modules": 1833,
  "public_log_sha256": "7a926607b5516ee773e2a4cd02fb8ee8c014bc71eccbf153060a69c0da2d1fbd",
  "reports": 9919,
  "reports_sha256": "186839256424489a415a214dae404e4552fe374a63cbf4a85a11452c9504419e",
  "sources_sha256": "f6f5cf9da644b60e384b2e10da68b8ff9b64242666c4796cd1280ba002e5690f"
}
```

The full focused closure passed all module checks. The joint import
also passed for all 798 local declarations. Earlier preliminary builds used
a smaller donor count before adding the U03 inputs. The table above
uses the current 1,693-module donor closure and 140 local modules only.
The preliminary runs do not enter its counts.

The staged focused replay printed both final success lines and produced
the joint object. An independent log and source check exited zero.
The outer development shell reported status 1 with no accompanying
diagnostic. A fresh run of the published focused driver in a new
directory is in progress to check that separate exit status.

## Original imports on 29 December 2026 UTC

All 1,833 modules passed with the original imports and proof terms.
The joint check rechecked every one of the 798 local declarations.
The outer shell and the independent audit both exited zero.
This was a staged replay of [the proof tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/842cfba4c3cf25d8bc60af68e17f7d164ae96584/n1/research/mass_gap_u14_magnetic_dirac_regularity_20261229).
It reused 1,578 already checked donor modules from the original-import
Wilson build, with SHA-256 receipts for each source, object and log
in the dependency closure. It built the additional 115 original
donors, all 140 local files and the joint check. No focused object
entered this run.

```json
{
  "local_modules": 140,
  "local_reports": 798,
  "local_reports_sha256": "fd57e9ec880a42332f4c11825f16f1ff65c0b283fe64a787bba7683b24a0d981",
  "local_sources_sha256": "7bc658d24dba862f6acc39e203593b2a0d2db681f064ea95c75451e2ec4e5a49",
  "mode": "original",
  "modules": 1833,
  "public_log_sha256": "7a926607b5516ee773e2a4cd02fb8ee8c014bc71eccbf153060a69c0da2d1fbd",
  "reports": 9919,
  "reports_sha256": "ac62ccb714db5b03bc59ae2f400eda1d2d171d1483e2155372d249282d6314da",
  "sources_sha256": "06280b69dbf63221c98dc225f364a53b43e847d12403a1a733e6970f0c6a28c6"
}
```

The local sources, local reports and public check have identical
hashes in both modes. Comparing all 9,919 reports, exactly 13
donor declarations add `Quot.sound` to `propext` with the original
imports. Eight are in `ActualStationaryGeneratedJets948`, three
in `NativeStationaryInverseJets947` and two in
`ActualStationaryTwoPhaseReality948`. Both sets of reports meet
the same axiom policy. The original-import result above is the
one to use for the pinned dependencies.

## Supplementary checks

Five [operator and scale checks](test_regularity.py), five
[physical normalization checks](test_physical.py) and three
[log parser tests](test_logs.py) passed. These cover the Clifford
symbol, quaternionic signs including a negative test, radial gain,
cap support, the resolvent sign and $1/n$ factor, exact site and mass
scaling, cutoff thresholds, coordinatewise comparison, and diagnostic
mutations. They test finite identities. The bounds over all scales
are supplied by Lean.
