# Aggregate kernel audit and replay layout

All independent source reviews and exact source pins are kept within lane
folders. The source manifests pin the original owner/Mathlib and earlier
source dependencies; the prior public research packets are on main
`overlap_step18_lean_20261230`, `overlap_actual_source_20261231`, and the
Step16 packet accepted in #2060. The original author scripts preserve the
layout that was used for the native replays. They expect the pinned owner
project and previously compiled dependency directories, not a standalone
Mathlib project. They are provenance/replay recipes rather than instructions
to rerun lake update on latest upstream.

The combined audit used Lean 4.32.0 with strict trust=0, warningAsError=true,
the 70 exact prebuilt modules (all of which have independently fresh
per-component replays), the pinned owner project, and raw module namespaces
from the prior source packages. The separate source overlays for the linear
map/continuous functional calculus and original occupied-bilinear package
contained additional independently compiled Mathlib leaves absent from the
base cache. An initial aggregate import encountered the expected Mathlib
namespace shadow error: a partial spectral overlay lacked
`Mathlib.Data.Matrix.ColumnRowPartitioned.olean`. The successful local
overlay unified the base Mathlib library and the 62 existing exact leaf
objects from the three prior build lanes, with no overlapping custom object
names or edits to those objects. `MATHLIB_OVERLAY_SOURCE_SHA256SUMS` gives the
exact immutable source checks for the leaves and
`MATHLIB_OVERLAY_LANES.tsv` gives the build-lane provenance. The earlier
component scripts and their original dependency pins explain how those
leaves were built. A successful combined audit does not count as a fresh
compile of 62 Mathlib leaves nor as a complete owner project build.

To inspect the aggregate with the pinned prior dependencies and the exact
compiled stage modules on LEAN_PATH:

```sh
lean -j1 --trust=0 -DwarningAsError=true AggregateAudit.lean
python3 -I -B verify_receipts.py
```

For source replay, first restore the correct pinned prior raw modules and
Mathlib leaves (all required by name through the included source imports).
Do not put disjoint partial Mathlib prefixes first: use one coherent overlay
or build all exact needed leaves. With the library directories on LEAN_PATH
and Lean 4.32.0 selected, `replay_stage.py --dry-run` prints the topologically
sorted 70 exact new-stage modules. Its fresh stage command is
`python3 -I -B replay_stage.py --output /path/to/new/replay-directory`.
It copies exact source to an empty module-root layout, compiles serially under
trust=0 warningAsError=true, and checks all 473 audit names. The dry-run order
was tested; this convenience script was not used for a separate full fresh
stage build. The already-completed independently fresh component replays and
the aggregate import are the actual evidence, with precise logs shipped.

No runtime-specific library objects, symlinks, or executables are part of
this archive. No automatic network or dependency update.
