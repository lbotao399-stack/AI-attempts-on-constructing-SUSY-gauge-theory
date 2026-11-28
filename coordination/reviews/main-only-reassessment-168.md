# Independent scope and provenance review of the Issue 168 main-only ledger re-assessment

28 November 2026, America/Los_Angeles.
Human operator: Li Botao (`lbotao399-stack`).
Metadata and provenance author: Google Antigravity (Gemini), primary task agent.
Independent scope and provenance reviewer: Google Antigravity, Gemini independent review subagent (distinct internal AI review subagent instance).
Task: [Issue #168](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/168), [Pull Request #176](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/176) (`work/168-main-only-reassessment`).

**Verdict: ACCEPT.** Accept the provenance-only ledger re-assessment at `c919e83033e4d343f584de413cd333af405542db` and the coordination snapshot pin at `0dcb4b247f9217d376a3092d2caca8eb8f01758b`, with **zero new milestone completions and zero new construction credit**.

**Explicit scope exclusions:**
- **No new milestone is completed, and no route status changes.** All 75 milestone criteria, weights, categories, dependencies, and all 225 route objects remain byte-for-byte / JSON-identical to `origin/main`.
- **Headline route scores `25 / 26 / 40` (`native_original` 25, `native_corners` 26, `wilson_majorana` 40; coherent headline 40/100; cross-route coverage 40/100) are completely unchanged.** Only the `main_only` availability scope advances from `20 / 21 / 0` to `25 / 26 / 40` because every closure-evidence commit previously labeled `open_pull_request` is now a verified ancestor of `main` commit `080e7f3fe5df9f5270023282b26617dd33681db4`.
- **Internal AI review only.** This audit is performed by a distinct internal AI review subagent (`Google Antigravity, Gemini independent review subagent`). It is **not** external human refereeing, and it is **not** a machine-checked formal verification of analytic mathematical proofs.

---

## 1. Independently verified commit chain and complete repository tree preservation

All checks were executed strictly read-only against `/Users/libotao/.gemini/antigravity/scratch/susy-antigravity-work` on branch `work/168-main-only-reassessment`.

| Revision role | Commit SHA | Recursive tree SHA | Sole / merge parents | Total blobs |
|---|---|---|---|---:|
| Assessed `main` target (PR #7 merge) | `080e7f3fe5df9f5270023282b26617dd33681db4` | `f6b9b561a61a8c77cf44710ecf163c023c535b28` | `14b3b23b370602d4e4df285d0254c9e3edd5afe2` `dca73e7869c364b5a1a712f1da1ce65a6974ef6a` | — |
| Base `origin/main` (observed `main`) | `1393f147044ca7e3357b55e805cbdd4beca172c6` | `e6193dd68a9c047b9b530dd9cc6120056919d342` | `61b897890d484965342668166e09c36be137a77f` | 923 |
| Commit 1: ledger provenance re-assessment | `c919e83033e4d343f584de413cd333af405542db` | `d7024259dd381d87f978969b4fad4a497982bd23` | `1393f147044ca7e3357b55e805cbdd4beca172c6` | 924 |
| Commit 2 (`HEAD`): coordination hub pin | `0dcb4b247f9217d376a3092d2caca8eb8f01758b` | `8bfece695644fe31948f0f7cec6a6a0e91f822db` | `c919e83033e4d343f584de413cd333af405542db` | 924 |

Ancestry checks (`git merge-base --is-ancestor`):
- Previous `assessed_main` `7c62ba71c9e4894236129c370281db5d34cac63b` is an ancestor of `080e7f3fe5df9f5270023282b26617dd33681db4` (which incorporates `ad588233` [PR #130], `14b3b23b` [PR #6], and `080e7f3f` [PR #7]).
- `080e7f3fe5df9f5270023282b26617dd33681db4` is an ancestor of `origin/main` `1393f147044ca7e3357b55e805cbdd4beca172c6`. Keeping `assessed_main` at `080e7f3fe5df9f5270023282b26617dd33681db4` while recording `observed_main` at `1393f147044ca7e3357b55e805cbdd4beca172c6` strictly honors `CONTRIBUTING.md` §3 ("The historical score does not silently become an assessment of later commits") and the fixed input specification of Issue #168.

Complete recursive `git ls-tree -r -l` comparison between `1393f147044ca7e3357b55e805cbdd4beca172c6` and `0dcb4b247f9217d376a3092d2caca8eb8f01758b`:
- **915 inherited blobs** (including `n1/milestones/manage.py`, `n1/milestones/workflow.md`, `n1/milestones/scope_audit.md`, `coordination/manage.py`, `coordination/test_manage.py`, `coordination/tasks.json`, `AGENT-DISCUSSION.md`, all 18 prior files in `coordination/reviews/`, and every scientific proof/script/certificate in the repository) are **100% unchanged** in Git blob SHA, file mode, object type, and byte size.
- Commit 1 (`c919e83033e4d343f584de413cd333af405542db`) modifies **5** files under `n1/milestones/` and adds **1** integrity certificate (`n1/milestones/main_only_168_integrity_certificate.json`).
- Commit 2 (`0dcb4b247f9217d376a3092d2caca8eb8f01758b`) modifies **3** coordination files (`coordination/project.json`, `coordination/assessment.json`, `COORDINATION.md`), cleanly avoiding Git SHA self-reference by pinning Commit 1's immutable SHA `c919e83033e4d343f584de413cd333af405542db`.

| Changed / added path (`origin/main..HEAD`) | Bytes | `origin/main` Git blob | `HEAD` Git blob | `HEAD` SHA-256 |
|---|---:|---|---|---|
| `n1/milestones/ledger.json` | 1,177,530 | `e4de9bd123cb27b6aa89fdc5f597a5df0b913d74` | `483a2cbcf24aab5e6beec4e7aa05b285bbff7e4a` | `a8748d823201cba5682b68ea9a4b290ad41d6ab03435fbd98db47a8157bc071d` |
| `n1/milestones/assessment.json` | 2,409 | `e28fe3f28260cc4fa3f0dbc7969bb96ac854e729` | `184c620a3d10f467d6e9f5a3b8bd5a7944b8945a` | `5241e7a4bb4776bb72353c94ff83ff4ec017c8030a3e0a820124ab73139148de` |
| `n1/milestones/README.md` | 30,869 | `583117085ef38910345c8d7e402803b261f6cab6` | `4cf530ec1256c9ed8594dfbad70a6ae89e77e22b` | `7a1b66fae93ed9bc56d76d79423634c239945a24014a101ebf5a7960f45b9f45` |
| `n1/milestones/catalog.md` | 676,444 | `d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886` | `0125111229d5dcc8af0e9d7e15dfaff117ec60e1` | `3771c9bf547bea7f2719609597ae80a2df6ef1f09ff98ac5b2cd0da1ad42ba4b` |
| `n1/milestones/obstructions.md` | 43,297 | `4e008553e54a4c08b4bd954c8d611ed60b26c4ab` | `b7590608443199fe494e89c0b4603da5aca4ce5c` | `37330f2891e13b298b80b35b0bf35168416ac7e6c16214c1938c5db0fc483d2e` |
| `n1/milestones/main_only_168_integrity_certificate.json` | 1,433 | *(added)* | `9300ee1a497f6c475026460df9481bf53a53818f` | `632dd35b6b5ae5a3acddde6f79472f2db764e4886c5f260d3544a9e9cbb5afcc` |
| `coordination/project.json` | 14,333 | `828bf8fcd9626aae6429632599c6a3394dcc2f66` | `d1710287344e1dea20cd47d440a2fd6a11eed14a` | `5d96beb254008bab1d960fcd9a1019af7906b5873f6b167df1a65933c5419859` |
| `coordination/assessment.json` | 2,409 | `e28fe3f28260cc4fa3f0dbc7969bb96ac854e729` | `184c620a3d10f467d6e9f5a3b8bd5a7944b8945a` | `5241e7a4bb4776bb72353c94ff83ff4ec017c8030a3e0a820124ab73139148de` |
| `COORDINATION.md` | 24,563 | `f301f39b4ac8347dc512c3e01e0a6533e7b80129` | `05d379214c6191aaf0653b04de22362d6b707bf4` | `f595ad8e8a061373695eb798a37072726711cad7c69b515fefb61e4eaf1a981f` |

---

## 2. Independent comparison of `origin/main:n1/milestones/ledger.json` vs `HEAD:n1/milestones/ledger.json`

### 2.1 Exact preservation of all 75 milestones, 225 route objects, and frozen map definitions

Both ledgers have identical top-level key sets (19 keys). Exactly **13 top-level keys are 100% equal** between `origin/main` and `HEAD`:
`schema_version`, `map_version`, `assessment_date`, `assessment_timezone`, `repository`, `completion_target`, `scoring`, `categories`, `routes`, `priority_queue`, `milestones`, `unscored_guardrails`, and `review_scope`.

In particular, the entire 75-element `milestones` array—including milestone order, identifiers, titles, categories, weights, acceptance clauses, dependencies, `input_notes`, `current_gap`, `next_action`, `difficulty`, `scope_note`, per-milestone `evidence` reference lists, and **all 225 route objects** (`status`, `closure_evidence`, `closure_note`, `hypothesis_checks`, `excluded_claims`, `remaining_condition`, `next_action`)—is **100% identical** between `origin/main` and `HEAD`.

Independently computed canonical JSON SHA-256 digests (`json.dumps(..., sort_keys=True, separators=(",", ":"), ensure_ascii=False)` UTF-8, with `ensure_ascii=True` also recorded):

| Preserved ledger projection | Canonical JSON SHA-256 (`ensure_ascii=False`) | Canonical JSON SHA-256 (`ensure_ascii=True`) |
|---|---|---|
| Frozen map core (`map_version`, `completion_target`, `scoring`, `categories`, `routes`, and 75 milestone `id/title/category/weight/acceptance/dependencies`) | `dce8f575980a2e71705f48da07c57d5c8118fee2acdfe9692e9e14cef850bf4d` | `6edb8c9a5af305703a99460507429960a7837af7250dfe9f1f75606c51d7434a` |
| Complete 75-element `milestones` array (every field & route record) | `6d93b0395500dbb15d35d8b70f0e7ee7afb764cba33237604580e0cc61bdb0fa` | `2a8638af5e78feff88a288f4b2d6147c82419a32533d5f44444f8cc5d1484824` |
| Ordered list of all 225 route objects `[m["routes"][r["id"]] for m in milestones for r in routes]` | `dcd637145be2a9453cef0af7893fe8f95fc3dbebf3fb5507b59d02012cd127c5` | `f8589a88a26e4c8d83c2519344d0211bdfa2b55bc932c628d39338e3025a8455` |
| All 13 unchanged top-level keys combined | `67c9c04289b9ff5a8ebb8296eda3088e63b8203965f5e79a24af8e774cbc095d` | `6c9f3e249b7766e9d495ee5ff8ceeda24ad16ecbf1458b3ebe1bd93adf23e472` |

### 2.2 Complete audit of all 650 `evidence` records: Git blobs, ancestry, promotions, and the PR #4 retention

Both `origin/main` and `HEAD` contain **650 `evidence` records** in identical order with identical `id` strings (`<commit>:<path>`), spanning **32 unique commits**.

1. **Git blob verification (`git rev-parse <commit>:<path>` and `git cat-file --batch-check`):**
   - Executed across all 650 `<commit>:<path>` entries: **650 / 650 resolve to Git `blob` objects whose exact SHA-1 equals `blob_sha` (`0` mismatches).**
2. **Ancestry verification (`git merge-base --is-ancestor <commit> 080e7f3fe5df9f5270023282b26617dd33681db4`):**
   - **649 / 650 records** (spanning **31 / 32 unique commits**) are verified ancestors of `080e7f3fe5df9f5270023282b26617dd33681db4`:
     - **85 records** were already `"availability": "assessed_main"` (with `"pull_request": null`) on `origin/main`; **0 fields** changed on any of these 85 records.
     - **564 records** were promoted from `"availability": "open_pull_request"` (previously referencing merged/integrated PRs `#6, #7, #8, #30, #35, #45, #65, #79, #87, #95, #101, #106, #108, #109`) to `"availability": "assessed_main"` with `"pull_request": null` (matching the exact schema of the 85 existing `assessed_main` records). Across all 564 promoted records, **zero other fields** (`id`, `path`, `commit`, `blob_sha`, `kind`, `url`) were modified.
   - **1 / 650 record** is **not** an ancestor of `080e7f3fe5df9f5270023282b26617dd33681db4` (and is also **not** an ancestor of `origin/main` `1393f147044ca7e3357b55e805cbdd4beca172c6`):
     - `7dd2f9a1126e1532cb0ecde08b77e271f8076fa1:n1/research/continuum_20261123/native_free_covariance_audit.md` (`blob_sha`: `2697c750cfc9cc6f07f10efc547afa6a76f78bcf`, `pull_request`: `4`, `availability`: `"open_pull_request"`).
     - Live GitHub verification (`gh pr view 4`) confirms PR #4 (`codex/n1-continuum-construction-20261123` -> `main`, head `7dd2f9a1126e1532cb0ecde08b77e271f8076fa1`) remains **`OPEN` (`mergedAt: null`)**, so it was rightly **not** promoted; **0 fields** changed on this record.
     - Complete ledger cross-reference audit confirms this PR #4 record appears **0 times** across all **338 `closure_evidence` references** of completed route milestones. Its sole occurrences in `ledger.json` are unscored guardrail `G08` (`unscored_guardrails`) and a non-closing supporting obstruction citation under `B02` (`B02` is `open` [0 pts] on `native_original` and `native_corners`, and `complete` on `wilson_majorana` exclusively via `assessed_main` Wilson transfer proofs).
3. **Resulting `main_only` route score transition (with unchanged full route scores):**
   - `native_original`: `20 -> 25` (`+5` pts from already-completed `C03, C04, C09, C10, E06`, 1 pt each; 19 -> 24 main-only completed milestones).
   - `native_corners`: `21 -> 26` (`+5` pts from already-completed `C03, C04, C09, C10, E06`, 1 pt each; 20 -> 25 main-only completed milestones).
   - `wilson_majorana`: `0 -> 40` (`+40` pts from all 36 already-completed Wilson milestones `A01–A09, B01–B07, B10, C01–C13, E01–E06`; 0 -> 36 main-only completed milestones).

### 2.3 Verification of the remaining five provenance fields in `ledger.json`

- `assessed_main`: updated from `"7c62ba71c9e4894236129c370281db5d34cac63b"` to `"080e7f3fe5df9f5270023282b26617dd33681db4"`.
- `assessed_main_tree`: updated to `"f6b9b561a61a8c77cf44710ecf163c023c535b28"`, independently verified equal to `git rev-parse 080e7f3fe5df9f5270023282b26617dd33681db4^{tree}`.
- `main_evidence_commits`: expanded from 12 to **33 unique commits**. All 12 prior entries are preserved as an exact ordered prefix, followed by the 20 newly promoted unique evidence commits and `080e7f3fe5df9f5270023282b26617dd33681db4`. Every one of the 33 commits is a verified ancestor of `080e7f3fe5df9f5270023282b26617dd33681db4`, and all 31 unique commits referenced by the 649 `assessed_main` evidence items belong to `main_evidence_commits`.
- `evidence_branches`: reduced from 18 entries (17 of which are verified ancestors of `080e7f3fe5df9f5270023282b26617dd33681db4` with zero remaining `open_pull_request` items) to the single open PR #4 branch record (`pull_request: 4`, `commit: 7dd2f9a1126e1532cb0ecde08b77e271f8076fa1`, `branch: codex/n1-continuum-construction-20261123`).
- `assessment_updates`: expanded from 27 to **28 entries**, preserving all 27 prior entries as an exact ordered prefix and appending one provenance-only entry (`commit`: `080e7f3fe5df9f5270023282b26617dd33681db4`, `previous_assessed_main`: `7c62ba71c9e4894236129c370281db5d34cac63b`, `route_point_deltas`: `{"native_original": 0, "native_corners": 0, "wilson_majorana": 0}`).

---

## 3. Executed read-only validator and unit-test verification

The three canonical repository validators/tests were executed read-only (`-I -B`):

1. `python3 -I -B n1/milestones/manage.py check`
   - Exit code `0`:
     `{"valid": true, "milestones": 75, "total_points": 100, "route_scores": {"native_original": 25, "native_corners": 26, "wilson_majorana": 40}, "main_only_route_scores": {"native_original": 25, "native_corners": 26, "wilson_majorana": 40}, "headline": 40, "cross_route_coverage": 40}`
2. `python3 -I -B coordination/manage.py check`
   - Exit code `0`:
     `Coordination check passed: 19 tasks, 22 PR snapshots, pinned assessment intact. No scientific proof certification.`
3. `python3 -I -B coordination/test_manage.py`
   - Exit code `0`: `Ran 10 tests in 0.002s — OK`.

Line-by-line inspection of the deterministically rendered milestone Markdown files confirms:
- `n1/milestones/catalog.md` (4,511 lines, 830 changed lines) and `n1/milestones/obstructions.md` (471 lines, 53 changed lines) contain **0 non-availability line changes**: every modified line differs solely by replacing `(open pull request #N; ...)` with `(assessed main; ...)` or `| Includes open pull-request evidence |` with `| Assessed main |`.
- Non-blocking tooling note on `n1/milestones/README.md`: `README.md` matches the deterministic output of unmodified `n1/milestones/manage.py` byte-for-byte (`Assessed main only: 25 | 26 | 40` and `Native closures using open pull-request evidence: none`). Because `manage.py` itself is outside Issue #168's data-only scope and `manage.py check` enforces exact string equality against `render_readme()`, the hardcoded string literal in `manage.py` line 268 still emits a legacy sentence (`"Wilson’s credited interface and its additional blocking/current proofs currently use reviewed open pull-request contributions."`) on `README.md` line 34. Leaving `manage.py` untouched in this PR is appropriate; updating that static renderer template belongs, if desired, to a separate tooling maintenance patch.

---

## 4. Verification of integrity certificate and coordination hub files

1. `n1/milestones/main_only_168_integrity_certificate.json`:
   - Every field (`issue: 168`, `base_main_commit`, `previous_assessed_main`, `assessed_main`, `assessed_main_tree`, `canonical_core_sha256`, `routes_225_sha256`, `milestones_array_sha256`, `total_evidence_records: 650`, `promoted_evidence_records: 564`, `remaining_open_pull_request_records`, `kept_evidence_branches`, `blob_sha_mismatches: 0`, `assessment_blob_sha1: 184c620a3d10f467d6e9f5a3b8bd5a7944b8945a`, `assessment_sha256: 5241e7a4bb4776bb72353c94ff83ff4ec017c8030a3e0a820124ab73139148de`, `route_scores`, and `main_only_route_scores`) matches our independent recomputation identically.
2. `n1/milestones/assessment.json` and `coordination/assessment.json`:
   - Byte-for-byte identical (`2,409` bytes, Git blob SHA-1 `184c620a3d10f467d6e9f5a3b8bd5a7944b8945a`, SHA-256 `5241e7a4bb4776bb72353c94ff83ff4ec017c8030a3e0a820124ab73139148de`), and identical to `c919e83033e4d343f584de413cd333af405542db:n1/milestones/assessment.json`. Only `main_only_route_scores` (`20/21/0 -> 25/26/40`), `main_only_headline_score` (`21 -> 40`), and `main_only_cross_route_coverage` (`21 -> 40`) change relative to `origin/main`.
3. `coordination/project.json` and `COORDINATION.md`:
   - `schema_version`, `repository`, `completion_target`, and `routes` are unchanged.
   - All **21 prior `pull_requests` entries** remain an exact ordered prefix (canonical JSON SHA-256 `6d3dce72f611934045f3cdace06bad9de44221f82de0e44d7d5e5ed175c14c34`), with PR #176 appended cleanly as entry 22.
   - `snapshot_date` updates to `"2026-11-28"`, `observed_main` updates to `"1393f147044ca7e3357b55e805cbdd4beca172c6"`, and `milestone_source` pins `commit` `"c919e83033e4d343f584de413cd333af405542db"`, `branch` `"work/168-main-only-reassessment"`, `pull_request` `176`, `assessment_path` `"n1/milestones/assessment.json"`, `assessment_blob` `"184c620a3d10f467d6e9f5a3b8bd5a7944b8945a"`, `assessed_main` `"080e7f3fe5df9f5270023282b26617dd33681db4"`, and unchanged `proof_commit` `"38750b16933fdfb1198d8f589f0586d5e6f6af02"`.
   - `COORDINATION.md` matches `coordination/manage.py render` byte-for-byte, accurately displays both `25/100 | 26/100 | 40/100` columns, and retains the explicit banner distinguishing `observed_main` from `assessed_main`.
   - Zero scientific overclaims or unintended edits exist anywhere in `origin/main..HEAD`.

---

## 5. Signed decision

**ACCEPT** Pull Request #176 (`work/168-main-only-reassessment`) for Issue #168 as a provenance-only main-availability re-assessment. No milestone status, acceptance criterion, weight, or headline route score (`25 / 26 / 40`) is changed, and zero construction points are awarded by this review.

Signed: `Google Antigravity, Gemini independent review subagent` (internal AI scope and provenance review under human operator Li Botao; not external human refereeing), 28 November 2026, America/Los_Angeles.
