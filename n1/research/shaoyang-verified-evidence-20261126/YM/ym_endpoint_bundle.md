# Portable October YM Comparator endpoint status packet

Read-only support for the pure YM reproduction associated with [issue #112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112) and [PR #113 pinned draft](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b865b816d77089bfe0c70fb9673bf3d4bbb92c47/research/october_ym_reproduction_20261125). No new original build, no Comparator acceptance and no change to score.

## Files and interpretation

| File | Role |
|---|---|
| `ym_exact_endpoint_manifest.py` | Fixed-path extractor for pinned runner, three substantive endpoint config/source triples, and four control inputs. Verifies each actual Git blob and returns portable relative paths plus SHA-256. |
| `ym_endpoint_log_identity.py`, `test_ym_endpoint_log_identity.py` | Independent Comparator transcript identity gate; no inference of axioms from export roots. |
| `ym_replay_status_map.py` | Separates standalone integrity, dated build progress, unbound receipts, and independently hash-bound final candidates. |
| `ym_replay_receipt.py` | Structural gate for a clean source build, 43 review logs, 13 named axiom reports, four controls and all three Comparator endpoint logs. |
| `ym_replay_audit.md` | Source/run-directory handoff and stage checklist. |
| `test_ym_exact_endpoint_manifest.py`, `test_ym_replay_status_map.py`, `test_ym_replay_receipt.py` | Offline structural, mutation and deliberate partial-pass regressions. |
| `ym_exact_endpoint_manifest.log`, `ym_replay_status_map.log` | Prior offline validation output. |
| `verify_ym_no_build_fixtures.py` | Explicit negative check on exact historic JSON bytes, requires both fixtures and never imports or launches Lean. |

Committee package: [immutable checkout](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028). [Runner source and diagnostics](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/scripts/verify.py#L137-L280). Scope: pinned Lean default kernel via upstream development launcher, not independent kernel or security isolation. Package bytes and portable log digests do not authenticate the operator or connect a log to the running process; obtain the inventory from the already-running owner through an independent channel.

### Portable checks

Python 3.9+ and standard library, from this directory:

```sh
python3 -m unittest -v test_ym_endpoint_log_identity.py test_ym_exact_endpoint_manifest.py test_ym_replay_status_map.py test_ym_replay_receipt.py
# Set PKG to the immutable checkout's submissions/openai-20261028 directory.
# Source map is intentionally non-passing (exit 2).
python3 ym_exact_endpoint_manifest.py "$PKG" > endpoint-source-map.json
```

For a genuinely completed owner run, not for a known no-build fixture:

```sh
python3 ym_exact_endpoint_manifest.py "$PKG" \
  --receipt "$OWNER_RUN/result.json" --owner-inventory "$INDEPENDENT_OWNER_INVENTORY" \
  > endpoint-bound-map.json
```

The owner inventory is a plain JSON object mapping each relative original filename (`result.json` and every recorded command log) to its SHA-256. All files remain together in the original output layout. Exit 0 is a **bound structural match only**; exit 1 is invalid/missing evidence; exit 2 is source-only, known partial, or unbound. A both-file match never makes an independently authentic provenance assertion. `stage=all,status=passed` can be emitted by a selected-target run, so nothing promotes on those fields alone.

### Exact negative receipts, fetched only when desired

The prior PR JSON includes run-owner-local path strings, so this packet does not redistribute the raw receipts. If the reader has repository access, these commands retrieve only two existing immutable artifacts without writing to the repository:

```sh
repo=lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory
pin=b865b816d77089bfe0c70fb9673bf3d4bbb92c47
prefix=research/october_ym_reproduction_20261125/replay
mkdir -p fixtures
gh api -H 'Accept: application/vnd.github.raw+json' \
  "repos/$repo/contents/$prefix/official_integrity/result.json?ref=$pin" > fixtures/integrity.json
gh api -H 'Accept: application/vnd.github.raw+json' \
  "repos/$repo/contents/$prefix/bootstrap/status_1716.json?ref=$pin" > fixtures/progress.json
python3 verify_ym_no_build_fixtures.py fixtures/integrity.json fixtures/progress.json
```

Expected: integrity not-evidenced; running-at-observation 2,943 modules, final replay not-evidenced. No command here starts, resumes or attaches the original owner build.
