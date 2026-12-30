# Replaying the Wilson patch and energy estimates

Use a clone with the two commits below and Python 3.9 or newer. These
quick commands run from the repository root.

```bash
cd n1/research/mass_gap_u14_wilson_magnetic_patch_20261229
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --focused --sources-only
python3 -I -B -W error test_logs.py
python3 -I -B -W error test_wilson.py
python3 -I -B -W error test_joint.py
```

[verify.py](verify.py) walks the transitive closure from
`WilsonPatch.Conclusion`. The inputs are fixed by Git trees at
[a002e876](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a002e87657453c850337ec0c5d6a2112a4485110)
and, only for the 19-import `XuGap.lean` aggregate used by
`OperatorTransfer`, [b861ff27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b861ff272878c7f5121363e73bce8288b78eccd2).
The latter keeps the original import surface. The driver compares
working bytes with the Git blob or obtains the frozen blob directly.
It checks the donor catalog SHA-256
`76cc7f8bdd82bb51b095167b72c1276650ba1b24a40595c9672bd25b29b42efa`, the local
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
imports `WilsonPatch.Conclusion` alone to recheck every named local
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
donors. 32 aggregate importers get explicit Mathlib subimports. In
all, 48 files change in a dependency cone of 638 donor modules.
The names and before/after hashes are recorded in `focused.json`,
whose SHA-256 is `7f22140a34530c0893a8f24a15c4a086ca075986cbc0230bddb0edd57be2faef`.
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
original and focused builds were run in stages using the driver's source, build and
public-check functions. For resumption and sharing of this session's
fresh dependency builds, each reused module was checked against its
source, object and report SHA-256 receipt in dependency order. The
packaged rebuild commands do not have a cache-reuse switch.

```json
{
  "local_modules": 93,
  "local_reports": 554,
  "local_reports_sha256": "b1f850b96313e257707e8c4348b85eae7f1d8d804050cea07558c0e7758e8f74",
  "local_sources_sha256": "42dea65b5ce4ce8d8813738c3dafde1dbadc11a12fdab915b87432a073e786c3",
  "mode": "focused",
  "modules": 1673,
  "public_log_sha256": "dc803455c3b6fdbb6f1f3a6e94b08fb4b33ece114d0e4a82bd4b19540aa55934",
  "reports": 9274,
  "reports_sha256": "567fff308c6ce77d1a4b579825675981c7df46f6aa1cb2099e3ba2c2381ec702",
  "sources_sha256": "f0a5882c4f10ca8fb80fd3cea708663e987f0e68281a8f63aad3603a6cfb4d26"
}
```

Both single-import repeats passed for all 554 declarations.
These totals cover the closure through `WideThreshold`, including
22 donors beyond the earlier 1,558-module build. The first
full-import attempt on `LocalBounds.Continuum` reached a 5,400 second
timeout. The unchanged input passed with the longer allowance.
The original build used 224 exact donor results from the concurrent
native calculation after checking their receipts. All 1,580 donors
and 93 local modules passed under the original imports, followed by
the joint check and the separate audit. The source digest of this
original run is
`ffe4bc3ef52c37f406d93c4f9f608700de254622a05b1feb4f2b721195df232d`.
The mode is `original`. Every other field in the JSON above matches,
including the full 9,274-report digest and the public log digest.

The individual compiler reports are outputs of `build`, including
the guarded checks in `LocalBounds.Small`. The final pass used one
worker for the local files. No focused source or focused object
entered that pass. This is a staged replay of the
[original proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3684dad9b7f186f1a01cd0d04b88a3556c57eaf3/n1/research/mass_gap_u14_wilson_magnetic_patch_20261229),
with both logs read back by `audit_replay.py`.

The [Wilson checks](test_wilson.py) exercise the periodic minor through
side seven, tree counts, the quaternion group, rational Haar moments
and scalar division. The [joint-rate checks](test_joint.py) cover all
4,096 four-level weight vectors, every rooted direction tree and
noncommuting framed constructions with boundary slabs. Three
[parser tests](test_logs.py) exercise missing, repeated, foreign,
unexpected and wrapped reports. All eleven tests passed. They
exercise finite identities and bookkeeping only.
