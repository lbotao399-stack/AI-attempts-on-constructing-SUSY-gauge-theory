# Exact source and aggregate audit

All nine independent component source manifests and review evidence are
included. Prior raw-module dependencies are exact accepted #2132
(overlap_rooted_source_spectrum_20261231), #2124
(overlap_actual_source_20261231), #2091 (overlap_step18_lean_20261230)
and #2060, plus pinned owner project. Original author scripts describe
the actual native layout rather than telling readers to update Mathlib.
All source/owner pins in lane documents apply.

The strict aggregate audit used Lean 4.32.0, trust=0, warningAsError=true,
55 exact prebuilt source modules, raw prior namespace libraries and one
coherent Mathlib base overlay supplemented by 95 distinct previously built
exact leaf objects from six specified lanes. IntegralEqImproper overlaps
relative/Haar overlays with identical object bytes. The exact leaf source
checks and build-lane provenance appear in MATHLIB_OVERLAY_SOURCE_SHA256SUMS
and MATHLIB_OVERLAY_LANES.tsv. The aggregate imports existing independently
replayed exact modules rather than recompiling owner dependencies from
scratch; no machine-specific objects are shipped.

With the pinned prior dependencies and exact compiled stage modules on
LEAN_PATH:

    lean -j1 --trust=0 -DwarningAsError=true AggregateAudit.lean
    python3 -I -B verify_receipts.py

The first command prints 511 exact audit names (510 author, one reviewer
extra abbreviation). The second verifies 510 author names and exact locks.
replay_stage.py --dry-run prints all 55 modules' topological order.
With correct raw-module libraries and pinned coherent Mathlib already on
LEAN_PATH, python3 -I -B replay_stage.py --output /path/to/new compiles
unchanged source in an empty module-root layout and audits 511 names.
Dry-run tested, not additionally used to fresh-replay all 55; the independent
fresh component replays plus strict aggregate import are actual evidence.
No automatic network or package updates.
