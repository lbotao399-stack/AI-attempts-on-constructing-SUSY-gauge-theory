# Maintenance operation log / 仓库维护操作日志

Append a timestamped entry for each actual operation; proposals and completed actions are distinct. Use UTC; include parent SHA, scope, result, validation, unresolved authorization and operator. Do not record credentials or local secrets.

## 2026-11-27 — initial independent audit and publication

- Observed at 2026-11-27T14:09:26+00:00; parent main 4bb0851fdd0866460526fb331f37e0a4838b4e5d.
- Human operator: guoshaoyang-pku; actual AI: ChatGPT, independent Chat. User authorized direct-main maintenance documentation. No scientific PR merge, branch deletion, score modification, task reassignment or agent dispatch is authorized by this entry.
- Actual reads: authenticated GitHub API repo/tree/branch inventory, all returned PRs and open issues (limits not hit), #125, main assessment/registry, and fixed consumer contribution files. Downloaded parent tarball to a temporary audit directory and checked five original file Git blob hashes against the pinned main tree.
- Actual results: 86 branches; 58 open PRs; 35 merged, 1 closed-unmerged; 41 open PRs against main; 21 initial cleanup candidates. Scanned main text and open PR/issue bodies for candidate names; this is not a full dependency scan. No destructive approval found in #125. Candidate restore SHAs and scan results are in the [snapshot](snapshots/2026-11-27.json).
- Special preservation: #162 5/5 changed files match current main blobs; #172 9/9 match. Both branches remain HOLD; pinned dependencies and approvals still required.
- Existing task registry: 19 parsed tasks; 1 references not found in the returned open issue set for recognized integer issue fields. This is a diagnostic, not task closure or removal.
- Scientific assessment remains main 1.0.0 Wilson 40. Branch PR166 1.3.0 snapshot 40.32 is separate; no new research credit is awarded by this document.
- Actual validations on the pinned parent (metadata/replay validator tests only, not new mathematical proof):
- python3 -I -B coordination/manage.py check: exit 0; Coordination check passed: 19 tasks, 21 PR snapshots, pinned assessment intact. No scientific proof certification.
- python3 -I -B n1/milestones/manage.py check: exit 0; {"valid": true, "milestones": 75, "total_points": 100, "route_scores": {"native_original": 25, "native_corners": 26, "wilson_majorana": 40}, "main_only_route_scores": {"native_original": 20, "native_corners": 21, "wilson_majorana": 0}, "headline": 40, "cross_route_coverage": 40}
- python3 -I -B -m unittest discover -s coordination -p test_manage.py: exit 0; OK
- python3 -I -B -m unittest discover -s n1/milestones/exploration_rubric -p test_check_receipt.py: exit 0; OK
- Publication scope of this commit: add README.md, OPERATIONS.md and snapshots/2026-11-27.json under docs/maintenance only. No other path is intended to change. Ref update must be non-force from the exact audited parent. The Git commit and the remote main readback constitute the publication receipt; an aborted push must not be reported as published. Existing research/coordination/scoring files are not edited.

### Pending decisions (not executed)

| Action | Required approval or evidence |
|---|---|
| Unify #166/#175 scoring overlay | LBT and independent score review, fixed weight conservation, distinguish accounting changes and new proofs |
| Integrate #160/#163 suppliers | Per-claim independent scope decisions; no wholesale merge based on file/commit count |
| Clean up initial candidate refs | Full dependency and preservation audit and explicit approval for each ref |
| Link maintenance entry from top-level README | Coordinate with active #166 root README edits to avoid concurrent conflict |
| Fix recursive map history growth | Scoring owner approval and evidence-preserving migration |

For reference: #125 remains CLOSED at 2026-11-26T16:13:46Z; no new cleanup authorization observed. Do not infer deletion permission from this log.

## 2026-11-28 — health view, B08 index and history de-duplication plan (PR, not direct main)

- Observed 2026-11-28T14:15Z; parent main 1393f147044ca7e3357b55e805cbdd4beca172c6. Operator: lbotao399-stack; AI: Claude Code (Anthropic, claude-opus-5-5). Delivered as a pull request; no merge, close, retarget, deletion, score or ledger change.
- Added `health.py` (MT-05): read-only GitHub API view of open PRs, stacks, ancestry against `main` and branches without an open PR; dated output in `health/2026-11-28.{md,json}`. Observed: 60 open PRs (43 on `main`), 53 idle more than 2 days, 3 with at least 500 changed files, 0 whose head is already in `main`; 88 branches, 27 without an open PR; 63 open issues. Four PRs (#40, #42, #44, #131) are stacked on bases already contained in `main`; retargeting them to `main` keeps their diff (proposal only; #40, #42, #44 belong to liukn-thp).
- Added `B08_INDEX.md` (MT-01, MT-03): the four score scales side by side and one row per B08 obligation with authoritative proof, reviews and open objection, at PR #166 `a539cdb` and PR #175 `99be69e`.
- Added `history_dedup.py` (MT-07). On PR #166 `a539cdb`, `n1/milestones/history/`: 175 files, 32,895,442 bytes; 57 unique blobs, 9,551,041 bytes; 71.0% redundant; files at history nesting depth 1/2/3/4: 66/62/38/9. Round trip `plan` → `dedup` → `restore` → `verify` reproduced all 175 files byte for byte. Git already stores identical blobs once, so the saving is in checkout size, file count, review diffs and the growth of each further revision, not in pack size. Migration not applied: scoring owner decision.
- Added `content_inclusion.py` (MT-04: squash- and copy-aware inclusion test). On a blobless bare clone with all PR heads, against `main` `1393f147`: 60 open PRs, 15,826 changed paths, 0 paths whose head blob equals `main`'s; no PR is integrated by content, so there is no close-as-integrated candidate. The backlog is unmerged work; the lever is review and merge throughput (MT-08), not closing. Output `health/2026-11-28-content-inclusion.json` (PR #160's head moved after the health snapshot).
- Validation: `python3 -I -B docs/maintenance/health.py --out docs/maintenance/health/2026-11-28.md` (exit 0, 23 s); `python3 -I -B docs/maintenance/content_inclusion.py bare.git docs/maintenance/health/2026-11-28.json` (exit 0); the dedup round trip above on a read-only clone.

## 2026-11-29 — repository condensation (owner request)

- Request by the repository owner (operator lbotao399-stack): condense the open PRs without losing information and reorganize for agents. AI: Claude Code (Anthropic, claude-opus-5-5). Parent `main` fbff43738c1be9307ca4ab90b6ad1d73aeedc163, integration PR #237.
- Observed: 236 PRs (118 open, 35 merged, 1 closed unmerged, before this operation), 146 branches, 64 open issues.
- Preservation: tags `archive/pr-N` for all 118 open PR heads and `archive/branch/<name>` for the 27 branches without an open PR (145 tags, created through the API before any other change). `docs/archive/2026-11-29/pr_archive.json` stores each PR's metadata, full body, all comments and reviews.
- Integration: the 69 maximal PRs idle at least one day (no other open PR contains their head), and the 11 PRs contained in them, merged into `main` with one `--no-ff` merge each. Shared and scoring files kept at `main`: `n1/milestones/**`, generated `coordination/` files, top-level docs, `verify.py`, `.github/`. New review records under `coordination/reviews/` and new `docs/` files were added. `AGENT-DISCUSSION.md`: each PR's added lines appended as a marked block (23 blocks); `main`'s previous text is an exact prefix. Exceptions: PR #155's task registry applied (coordination check passes, 39 tasks); PR #178's `docs/maintenance/` files applied; the two divergent `research/october_ym_reproduction_20261125/README.md` versions of PRs #114 and #127 saved beside #113's as `README.pr114.md` and `README.pr127.md`.
- Verification: all 2,078 non-shared paths of the integrated PRs have their PR-head blob on the integration branch (the only difference, `n1/README.md` of PR #1, is the three-way merge of PR #1 and later `main` edits, with every PR #1 line present); every integrated head is an ancestor; ledger, catalog and assessment files are byte-identical to `main`; `n1/milestones/manage.py check` gives 25/26/40 unchanged; `coordination/manage.py check` passes.
- Kept open (12): active workstreams updated within 24 h (#53, #160, #205, #207, #208, #223, #227, #235, #236), the B08 workstream and scoring proposal #166, and the scoring proposals #175, #176. Closed (26): #28 as superseded (native-original 25 already on `main`); 25 intermediate PRs of the active B08 stack whose heads are ancestors of #207, #223, #227 or #236.
- Workflow rule added to `README.md`, `AGENTS.md`, `CONTRIBUTING.md`: one PR per workstream, research merged after a distinct review or three idle days, scoring changes in separate PRs; generated research index `n1/research/INDEX.md` (`docs/maintenance/research_index.py`).

## 2026-12-01 — dormant non-Wilson-Majorana route isolation & November priority alignment (owner request)

- Request by the repository owner (operator `lbotao399-stack`): archive and isolate the dormant non-`Wilson-Majorana` routes (`native_original` 25/100, `native_corners` 26/100, `#170` continuum functional flow, and deferred `n4/` & `mssm/` side directories) on GitHub, and align all active entry points with `NOVEMBER-CONSTRUCTION-PRIORITY.md` (adapting the November OpenAI massive-QCD and chiral-`SU(5)` published constructions to 4D untwisted `N=1 SU(2)` SYM). AI: Google DeepMind Gemini (Antigravity). Parent `main` `c926bd73b20bfa10a629bcedb10db691760f4741`.
- Directory isolation (`git mv`, zero content loss): moved `n1/research/{based_one_loop,compact_reflection,winding_density,milestone25_20261124,stage25_20261124,team_20261124/e01_native}` to `archive/dormant_routes/native_25_26/`, `n1/research/functional_20261126` to `archive/dormant_routes/continuum_flow_170/`, and `n4`, `mssm` to `archive/dormant_routes/later_targets/`, with `archive/dormant_routes/verify_archived.py` preserving standalone replay (`python3 verify.py --include-archived`) and `docs/archive/2026-12-01/{README.md,route_archive.json}` recording all mappings.
- Ledger and provenance preservation: `n1/milestones/{ledger.json,assessment.json,catalog.md}` and `coordination/assessment.json` are byte-identical (`25/26/40`); `coordination/project.json` marks `native_original` and `native_corners` as `[ARCHIVED]` and `wilson_majorana` as `[ACTIVE CORE]`, rendered via `coordination/manage.py render`; `n1/research/INDEX.md` regenerated via `docs/maintenance/research_index.py` over active directories (`n1/research`, `research`, `lean`).
- Branch and Issue isolation: tagged dormant un-PRed non-Wilson branches (`work/e01-native-ledger-credit`, `work/170-continuum-wilsonian-flow`, `work/170-weighted-flow-domain`, `dot/lattice-q1-bb`) as `archive/branch/<name>` before deleting their live branch refs, and closed dormant route Issues `#22`, `#23`, `#170` with archive pointers.
