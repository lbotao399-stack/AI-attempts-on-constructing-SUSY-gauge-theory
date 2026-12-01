# October Yang–Mills replay continuation inspection

Human operator: Li Botao. AI system: ChatGPT, GPT-6 Astra Pro.
Agent: `replay_recovery`. Date: 25 November 2026.
Task: `october-pure-reproduction`, existing Issue #112.
Route: pure Wilson Yang–Mills. No supersymmetric milestone is changed.
Immediate project input: PR #113 at `b2ba9e673f985dfd852b977a58725540593ff1a6`.
Original task/main input: `682f6360f0271a86f725d44f710d76970e974520`.
Review source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
Original source: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

## Result and preserved ownership

The previous official `all` replay remains active. Its source-build log and
successful objects continued growing during this inspection. It was neither
restarted nor interrupted. No duplicate source build was launched, and the
previous receipt, sources, pins, compiled objects, and cleanup process were not
modified.

A new invocation of the **unchanged official integrity stage passed**. Its
receipt is `official_integrity/result.json`. It checks the 9,508 submitted files,
43 review modules, packaged inputs and the four recorded declaration
correspondences. This is source integrity evidence, not a compiler or theorem
replay.

The same unchanged official integrity command passed again after this
inspection, in `official_integrity_after_inspection/result.json`.
`dependency_provenance.json` separately records all nine exact dependency
revision matches and clean tracked source trees, the unchanged dependency
manifest, and the pinned Lean 4.32.0 compiler commit. Its check invokes no Lake
command or compilation. These observations establish the stated source and
dependency checks without altering the active build.

`observed_status.json` records the point-in-time inspection. At
2026-11-25 12:10:49 UTC, the static local import graph of the default targets
contained 9,470 modules, and 1,429 corresponding `.olean` objects were present.
The upstream `all` receipt still said `running` and was executing
`submission-build`. The Lake job counter included external dependencies and
increased while scheduling; its value above 10,000 did **not** indicate that
the 9,470 project modules were nearly finished.

Separate execution sessions have separate process namespaces. A short `ps`
listing without a Lean process therefore did not establish that the prior
build had stopped. Current log modification times and newly completed modules
provided direct evidence of progress. This inspection makes no claim about
future background execution after the recorded time.

Root refreshed the same read-only inspection before publication, preserving
the original observation. `observed_before_publication.json` records
2026-11-25 12:29:17 UTC: 2,000 of the 9,470 textual-closure object paths were
present, the official receipt still said `running`, and no substantive
Comparator endpoint had passed in that run. This remains progress evidence,
not validation of the objects or a complete-replay result.

## Remaining official acceptance gates

1. Complete `lake build WilsonReference WilsonConstruction`.
2. Compile all 43 review modules into fresh objects with zero warnings and
   obtain the required 13 endpoint axiom reports.
3. Build the pinned Comparator and exporter.
4. Pass all four Comparator controls, including the prescribed rejection
   diagnostics.
5. Pass the submission, combined-acceptance and operator-product endpoints
   with their required Lean-kernel acceptance messages.
6. Pass the final integrity check and obtain an official `all` receipt whose
   status is `passed`.

The prior separately queued supplementary audits remain subordinate to these
gates. Partial compilation and a fresh integrity pass do not satisfy them.

## Later-stage prerequisites

`prerequisite_status.json` checks the two tool checkouts against their official
pins. Both revisions matched and neither had tracked modifications. Neither
binary had yet been built. Only Lean 4.32.0 was installed in the existing Elan
toolchain directory; the Comparator requires Lean 4.34.0. Its official release
asset was reachable, and the GitHub release metadata gave:

```text
asset: lean-4.34.0-linux.tar.zst
bytes: 580367391
sha256: caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b
```

No second toolchain installation was started during the healthy source build.
The existing Elan download, temporary and toolchain directories had already
been moved by the prior worker to its task-owned temporary filesystem. That
resource plan was preserved. The source workspace had 5,268,258,816 bytes free at the
recorded observation; later stages must check actual disk and memory use.

`older_cache_inventory.json` checks the three other observed October source
trees. Their toolchain, dependency-manifest and original source-manifest bytes
matched the active tree, but none contained a build directory or any compiled
objects. No reusable older project build was found, and no files were copied.

## Commands actually executed

From the unchanged review package root:

```sh
python3 scripts/verify.py integrity \
  --run-dir /workspace/scratch/1df985ff5ad9/rg_closure_work/replay/official_integrity
```

From this directory:

```sh
python3 inspect_replay.py \
  --source /workspace/scratch/6d835fcd6675/ym-replay/openai-20261028/submission \
  --run /workspace/scratch/6d835fcd6675/repo/research/october_ym_reproduction_20261125/replay/official_all_elan \
  --output observed_status.json

python3 check_dependency_provenance.py \
  --source /workspace/scratch/6d835fcd6675/ym-replay/openai-20261028/submission \
  --lean /workspace/scratch/6d835fcd6675/ym-replay/lean-4.32.0-linux/bin/lean \
  --output dependency_provenance.json
```

`inspect_replay.py` reads the official receipt and logs, derives a textual local
import graph from the pinned default target list, counts existing object paths,
and checks whether the official successful endpoint records are present. It
does not load or validate proof objects, change any prior state, install tools,
run a compiler, or claim a completed replay from object counts. When refreshing
a published observation, retain its original date and save the next observation
under a new filename.

## Next step

Continue the existing official run and inspect its actual result. If it fails,
preserve its receipt and failure log, resolve the concrete prerequisite or
resource failure, and use a new official run directory for the next attempt.
The source and verification standards remain unchanged.
