# Native parent critical-path resume (draft, NOT launched)

The current parent command uses `build-target-two.py` with exact target order `Paper.Target Paper.TargetTests YM.CF.Matter.Rep Paper.Step03 Paper.Step04 Paper.Step06 Paper.Step07 Paper.Step11 Paper.Step24 YM.CF.Scree.Brief Paper.Step08 Paper.Step09 Paper.Step10 Paper.Step12 Paper.Step13`, earliest target rank plus lexical ready order. It rebuilds the graph JSON on each execution. The proposed `build-target-priority-next.py` uses the immutable existing graph SHA `9dc6a2cb31fc487cab818c66fd7f40b1014d770e5bb0c9edcba634a65f463672`, all 6,381 local source hashes from `native-priority-all-graph-source-pins.tsv` SHA `80501a6d58ddecb6387f577ab23bc1c9adeb28f6453e6d7788b02297014759e5`, and higher-priority actual smooth-history prerequisite goals: Archer, Stage.API, Correction, Delivery, Step13, then other original goals. Among ready jobs of the same goal rank, choose longest remaining same-priority downstream dependency path, then immediate successor count, then module name. Graph/path provenance does not establish a physical theorem.

Read-only unit-cost dependency simulation `native-graph-priority-audit.py`/`native-graph-priority-audit-20270101-1533.log`: 2-worker current lexical after hypothetical exact 33-object sync reaches Archer/Stage.API/Delivery at rounds 1213/2083/2102, full 2180. New priority+critical path: 596/1712/1955, full2153. At hypothetical3 workers old 809/1472/full1556; new 400/1142/full1437. These are equal-cost dependency rounds only, not compile walltime predictions; CPU/memory constraints govern actual worker count. Current parent and independent lanes must not be duplicated.

## Safe migration procedure (root decision only)

1. **Do not run new scheduler concurrently with active old parent or independent queue.** Existing `build-target-two.py` has no controlled pause hook. Do not send Ctrl-C or kill active Lean jobs merely to switch policy. Prefer next naturally agreed/verified safe checkpoint. If a stop is necessary, root must confirm all Lean children have exited and old scheduler cannot start another before installing new objects. Never infer PASS from an interrupted command or an orphan object; preserve unreceipted artifacts for later recheck.
2. After all old builders drain, preserve the previous stdout logs (including active `target-build.log`) under distinct immutable filenames. Re-run exact startup sync dry-run; only root-approved `sync-startup-receipts.py --commit-after-parent-paused` after drain, with unique `SYNC_STAMP`. This copies only dependency-hash-matching native passes, exclusively, and writes a separate historical ledger. All previous parent/source/receipt identities remain unmodified.
3. Run new scheduler in read-only default mode first, from `author-port`:

```sh
python3 build-target-priority-next.py --workers 2
```

It verifies pinned graph and all local source hashes; recursively admits historical PASS only if existing object/log, source freshness, exact per-module dependency receipt or historical dependency mtime, and recursive reusable imports hold. The earlier exact16 startup modules copied with no parent PASS ledger are admitted only against immutable p28 source/object/log hashes, actual strict native Ink/Clock build logs, and recursive dependency freshness. No generic object-exists check is treated as PASS. Dry run v2: all 2060 historical names reusable, 4321 pending, 219 ready; two current active old logs not yet historical PASS. These are snapshot diagnostics, not final counts.

4. If dry-run reports stale artifacts after drainage, inspect first. Explicit `--quarantine-stale-after-pause` preserves those existing artifacts under unique staging quarantine, never deletes or overwrites them. No quarantine in dry-run. Root may accept exact new source receipts through a new pinned ledger instead of recompiling; do not fabricate missing compile exit or historical import digests.
5. Only with old builders and independent queue drained, launch unified parent workers (choose worker count from actual current CPU constraints). Example below for two workers; root explicitly authorizes switch:

```sh
stamp=20270101-safe-checkpoint-01
python3 -u build-target-priority-next.py --workers 2 --stamp "$stamp" \
  --execute-after-all-builders-paused > "target-build-priority-$stamp.log" 2>&1
```

If required and confirmed after dry-run, add `--quarantine-stale-after-pause`. New scheduler acquires exclusive lease; no previous graph/source overwritten. Native command is original Lean4.32 `-j1 --trust=0` with same parent/import roots and fixed Mathlib cache. Actual source and direct object digests are checked before/after; strict exit0 with no errors/sorry and exact output digest receipt. Per-module staging + exclusive hardlink output install prevent overwriting and duplicate disk bytes. Parent historical PASS appears only after install and verification. All future native receipt records include source, direct dependencies, object, log and graph SHA.
6. New scheduler can pause safely **after the current native children return**. From an independent shell, `touch PAUSE_NATIVE_PRIORITY_PARENT`; it stops submitting new jobs, waits for all active Lean children (no cancellation), saves exact results and prints `native children drained True`. Verify exit and absence of old/new competing workers. Remove the pause marker only for next authorized launch. Never use Ctrl-C for this intended drain. `SIGUSR1` to the new scheduler PID alone is also a supported drain request; pause-file is simpler. Existing old builder does NOT have this handler.

No scheduling or proof score is changed by this draft. Root integrates only at a safe checkpoint.
