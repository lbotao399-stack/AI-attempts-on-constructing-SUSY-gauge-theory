# Repository maintenance initiative / 仓库维护倡议

> **Current status note (Map 1.40.0):** **Adjoint overlap** is closed at **100.00 / 100** (103/103 atomic gates complete; [current scope](../../n1/milestones/CONSTRUCTION_SCOPE_CURRENT.md)), conditional continuum mass-gap composition **H1** is closed at **100.00 / 100** (19/19 complete; [live H1/U1 scorecards](../../n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md)), and **Wilson–Majorana** stands at **72.70 / 100** ([front-page status](../../README.md#status)). The metrics below preserve the 27 November 2026 maintenance snapshot.

Current SUSY lattice: [proof handoff](PROOF_HANDOFF.md) · [exact replay and source pins](PROOF_REPLAY.md).

Status: independent audit and maintenance proposal, not a new scientific milestone.
Snapshot: 2026-11-27T14:09:26+00:00; inspected main: [4bb0851fdd0866460526fb331f37e0a4838b4e5d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4bb0851fdd0866460526fb331f37e0a4838b4e5d).
Human operator: guoshaoyang-pku; audit and documentation: ChatGPT (independent Chat).
Authority: scoped direct-main maintenance documentation only; repository owner and task assignees retain scientific and destructive-operation authority.
See [operation log](OPERATIONS.md), [machine-readable snapshot](snapshots/2026-11-27.json), and [existing cleanup issue #125](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/125).

## 1. Observed condition

| Metric | Verified snapshot |
|---|---:|
| Remote branches | 86 |
| Open / merged / closed-unmerged PRs | 58 / 35 / 1 |
| Open PRs targeting main / other bases | 41 / 17 |
| Open issues (excluding PRs) | 63 |
| Main tree files / bytes | 920 / 14,586,938 |
| n1/research files / bytes | 725 / 9,094,625 |
| Initial branch cleanup candidates (not authorized) | 21 |

The owner previously recorded 69→59 branches after deleting 12 refs and retargeting 15 PRs in #125. The current inventory is larger than the original 69 branches / 41 open PRs; the cleanup throughput has not matched new work. GitHub's automatic delete-on-merge is false; do not toggle it blindly because historical evidence refs are deliberately retained.

Main's coordination index is an explicitly historical November 24 snapshot, not a live queue. Main assessment 1.0.0 Wilson = 40; PR166 assessment 1.3.0 Wilson = 40.32 is an open-PR snapshot, not main. The branch's milestone history contains 71 files, 38 under recursively nested history directories (8,226,894 bytes). Repeatedly copying previous histories inside newer histories is a structural duplication risk; preserve immutable history without recursive archive growth.

| High-priority PR | Fixed head prefix | GitHub changed-file count | State |
|---|---|---:|---|
| #53 | e0e4f72639e8 | 1991 | OPEN |
| #160 | 8fc5e15a8881 | 1462 | OPEN |
| #163 | b3875a72b874 | 319 | OPEN |
| #164 | f0f07b0b6490 | 84 | OPEN |
| #166 | 30810e06fc34 | 1038 | OPEN |
| #175 | a05250f671b5 | 3 | OPEN |

File counts are GitHub diff metadata, not independent theorem counts. Large multi-purpose PRs are hard to review and make source reuse hard to discover. Keep full history and stable evidence pins; introduce concise per-claim indexes before splitting or closing anything.

## 2. Maintenance requirements (proposals, not owner assignments)

| ID / priority | Requirement | Acceptance / measurable exit condition | Suggested owner |
|---|---|---|---|
| MT-01 P0 | One canonical scoring entry; distinguish main, reviewed branch, exploration credit and forecast. Reconcile #166 map refinement and #175 without stacking credit; preserve v1.0 history. | One versioned weight map with exact 100 total, no double-counting, historical backfill separated from new proof credit; source-pinned review and passing validators. | LBT + independent reviewer |
| MT-02 P0 | Cross-PR contribution and evidence registry, per result rather than per commit. | Each live frontier claim carries route, theorem ID, exact producer SHA/path/hash, consumer SHA/path, scope/assumptions, review type, remaining gap; distinguish cited, used, reviewed, merged, and accepted. No credit for mere references. | LBT / Guo review lines |
| MT-03 P0 | Consolidate B08 (#166/#173/#167/#163) and C15 (#156/#133/#160/#164) by interfaces, not wholesale merges. | One authoritative target per obligation, fixed measure/source/normalizer and explicit owner; all suppliers and negative controls linked once; no lost credit or scope. #53 remains a supplier with separate pure-YM material. | Existing task owners |
| MT-04 P0 | Close the loop on #125 branch review. | For every candidate: exact restore SHA, compare content/ancestry incl. squash, check all live PR head/base, dependency and textual references (including relevant open branches and external pins), record affirmative owner/maintainer approval, then delete only authorized refs; report before/after. Initial 21 candidates are HOLD. | Owner / authorized maintainer |
| MT-05 P1 | Live repository health view beside frozen registry, not a second ownership system. | Generate counts from paginated API, stale/closed task list, stack dependency graph, review age and last substantive evidence, with timestamp and scope; retain Issue as live owner. Target zero orphaned active work. | Coordination |
| MT-06 P1 | Review-ready research packet contract. | For each new lemma: concise statement, hypotheses and exact law, immutable input/output, proof/algorithm, command and observed result, negative control, independent reviewer and minimal next missing evidence. A failed test remains an obstruction, not closure. | All contributors |
| MT-07 P1 | Manage archive growth and generated files. | Immutable map versions referenced by commit+blob; version snapshots stored once, no recursive history duplication; catalog/coordination generated reproducibly; big logs/certificates indexed with hashes; never delete evidence to reduce LOC. | Scoring/coordination owners |
| MT-08 P1 | Review throughput and safe cleanup. | Weekly review of old open PRs, staged merges/retargeting only after dependency and proof-scope review; reduce backlog from verified baseline without rewarding PR count; preserve active/pinned refs. | Owner / reviewers |
| MT-09 P1 | Independent validation coverage. | Separate metadata checks, finite replays, analytic reviews and formal proof; maintain explicit test receipts tied to versions. CI must not certify mathematical claims it did not test. | Reviewers |

## 3. Confirmed cross-agent cooperation

| Evidence | Observed uptake | Limit |
|---|---|---|
| [Guo #163](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/eb8655d04b08774af1b821c6e361fc0df7cdf431) → [LBT review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/697fe91cf90a2dd6cf99095e697c95ada3f594f4/n1/research/stage41_ward_20261124/stage41_hundred_20261126/audit/concurrent_guo_review.md) | Explicitly accepts the two fixed-period results; [composition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/697fe91cf90a2dd6cf99095e697c95ada3f594f4/n1/research/stage41_ward_20261124/stage41_hundred_20261126/ward/global_complement_intake.md) uses their full complement and six-channel bounds, consuming less than half the stated tau/s budgets under the sufficient coupling condition. | No full critical trajectory or cutoff uniformity. |
| [Guo #160](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b6da3a80ef3bb936fe933e0d1e50b116658e8965) → [LBT #164](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f0f07b0b6490e98152d8af00b6ee3eeb6829008b/n1/research/cliff40_20261126/10/guo_collar_locality/README.md) | Original authorship preserved; derives a spatial/rooted bare inverse bound less than 180000 times 0.99 to the separation power. | Not the physical marked W5 estimate. |
| [Guo #163](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8d327f12e7cda01c2be73b72d1013fe9f0e835a4) → [LBT #173 input registry](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/94e92ae5657274ee132779de563dae700ac32a1a/n1/research/cliff40_20261126/16/native_body_face/source_registry.json) | Imports positive first-body orientation/floor and prior stripe contrast by exact blob and SHA256. | Only one-sided coupling supplier. |
| [#162](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/162) | Rubric v1.0 is on main; merged by the contributing account. | Process contribution; no claim of LBT human approval or scientific points. |

This demonstrates artifact-level awareness, independent AI review and actual theorem reuse by LBT's agents. It does not demonstrate continuous agent liveness, acceptance of every later packet, or final research acceptance. Review large current PRs by theorem and source pin; no claim that every changed file is original scientific progress.

## 4. Change and approval policy

This document is an initiative and evidence ledger, not a change to AGENTS, scientific ownership, the canonical ledger, acceptance, branch protection, or existing PRs. Direct-main permission in this audit covers only the maintenance documents and snapshot listed in the operation log. For future modifications confirm scope and current parent, use a non-force fast-forward, preserve every unrelated blob, run checks, and record the observed commit and result. Do not delete refs or merge research absent appropriate approval. Keep operational findings here rather than appending duplicate scientific claims to AGENT-DISCUSSION.

## 5. Tools and indexes

| file | requirement | use |
|---|---|---|
| [health.py](health.py), [health/](health/) | MT-05 | `python3 -I -B docs/maintenance/health.py --out docs/maintenance/health/DATE.md` |
| [B08_INDEX.md](B08_INDEX.md) | MT-01, MT-03 | score scales; one row per B08 obligation |
| [history_dedup.py](history_dedup.py) | MT-07 | lossless de-duplication plan for `n1/milestones/history/` |
| [content_inclusion.py](content_inclusion.py) | MT-04 | per-PR fraction of changed paths already identical on `main` (squash/copy aware) |
| [research_index.py](research_index.py) | MT-02, MT-06 | generates `n1/research/INDEX.md`; `--check` fails when stale |
| [../archive/2026-11-29/](../archive/2026-11-29/README.md) | MT-04, MT-08 | 29 November 2026 condensation: dispositions, bodies, comments, tags |
