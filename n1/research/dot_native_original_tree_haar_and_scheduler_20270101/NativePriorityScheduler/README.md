# Reviewed pinned native priority scheduler (source-only archive, not launched)

Final scheduler source `build-target-priority-next.py` SHA256 `6258e890e3611c3022a7c0f23202d5e436f5f5a7106121a45b0bee0536e59633` received an independent static ACCEPT conditional on all old producers drained, immutable sources/dependency cache/toolchain, unique stamp, and root-approved safe execution checkpoint. The exact read-only dry-run v4 log SHA256 is `3bf6a32115661620ed85adfe3b612a277afd48c334479cdac4757f64faacae33`. The earlier checkpoint/safety/final regex-signal supplements preserve decision history; the final source supersedes their older code hashes. No new native compiler was launched by this draft or dry-run. This archive records reproducibility metadata, not graph completion or mathematical proof/score.

## Relative reconstruction

Use an independently restored native tree laid out with sibling `author-port/`, `author-lane/`, `toolchain/`, and `mathlib/` directories. Restore the exact original source tree from the already frozen public port replay note and exact pinned `target-graph.json` import-name metadata (SHA256 `9dc6a2cb31fc487cab818c66fd7f40b1014d770e5bb0c9edcba634a65f463672`). The scheduler does not regenerate graph JSON. Place `build-target-priority-next.py` into `author-port/` and the full-source pin TSV into `author-lane/`:

```sh
# From this source-only archive, binary gzip OR seven lexical text chunks is sufficient.
cat native-priority-all-graph-source-pins.gz.b64.*.txt | base64 -d > native-priority-all-graph-source-pins.tsv.gz
sha256sum native-priority-all-graph-source-pins.tsv.gz
gzip -dc native-priority-all-graph-source-pins.tsv.gz > native-priority-all-graph-source-pins.tsv
sha256sum native-priority-all-graph-source-pins.tsv
```

The uncompressed TSV (589905 bytes) contains exactly 6381 module-name / observed native source SHA256 pairs, SHA256 `80501a6d58ddecb6387f577ab23bc1c9adeb28f6453e6d7788b02297014759e5`. Deterministic gzip (290075 bytes) SHA256 `ff90435123c660d81f11fe03bb366e66c2d3c3a0d2824592d72f8fbf6e062db9`. Text chunks independently decode to exactly those bytes. This is local source-content identity metadata, not an independent upstream fetch or all-cache/graph proof.

The optional historical Startup receipt `packet28-author-native-startup-ink-manifest.txt` goes into `author-lane/`; `startup-ink-build.log` and `startup-clock-build.log` go into `author-port/`. These frozen hashes support conservative recursive reuse of the earlier 16 original native Startup objects only when the actual parent source/object/log bytes and dependency freshness match. The archive does not include object files or upstream proof text; missing objects or logs receive no historical reuse credit.

The final command for **read-only** diagnostics, from `author-port/`, is:

```sh
python3 build-target-priority-next.py --workers 2
```

Do not use the execute switch except after all old parent and independent native producers have verifiably drained and root approves the unique checkpoint. Consult the separate checkpoint and safety notes for explicit exact sync/lease/quarantine/drain procedure. The pinned graph and local source hash table do not imply any unresolved module has compiled.
