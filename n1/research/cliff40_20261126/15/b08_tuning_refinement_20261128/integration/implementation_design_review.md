# Distinct internal AI review of the map 1.4.0 implementation design

27 November 2026, America/Los_Angeles; host date 28 November 2026 UTC.  
Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.  
Implementation author: ChatGPT, GPT-6 Astra Pro, `/root`.  
Original input: `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`, PR 166.

**Decision: accepted at static implementation-design scope. Actual application and publication verification remain a separate required review after a real immutable revision commit exists.**

This is an internal AI implementation review, not external human refereeing or mathematical formal verification. I authored the proposed scientific subdivision and therefore do not accept that proposal here. Its separate scientific criterion and old-evidence review is authored by `/root/tuning_analysis`. This review concerns the coordinator's implementation, preservation, accounting classification and execution safeguards. I did not edit the five implementation files. I reported defects and independently checked the author's corrections.

The five frozen implementation hashes are recorded in `implementation_design_review_snapshot.json`: `n1/milestones/manage.py`, `coordination/manage.py`, this packet's `integration/prepare_revision.py`, `n1/milestones/test_tuning_refinement_scoring.py`, and the coordination workflow. The snapshot also records the exact original input blobs and bounded checks performed before application.

## 1. Absolute weights and unchanged original records

The existing schema computes a child's absolute point weight as its integer units divided by its immediate parent's divisor. It does not multiply that result by the parent weight again. Thus the proposed divisor 100 gives

\[
\frac1{100}+\frac1{100}+\frac5{100}+\frac5{100}+\frac8{100}
=\frac15.
\]

The manager's recursive weight and parent-conjunction checks are retained. Divisor 20 would violate the original one-fifth budget and is a negative control. Only leaves contribute credit; no original B08.3 or B08 group receives a second award.

The preparation helper reconstructs the original B08.3 record from the frozen input, checks it against the reviewed proposal's complete retained snapshot, and adds only the declared nesting and common-witness fields. Removing those additions must reproduce the whole original parent record. Its original acceptance, route acceptance, dependency list, scope boundary, route statuses and closure data are therefore preserved. A second reconstruction loop checks every original milestone record, including all original route records and sibling B08 parts. The original evidence list remains an unchanged prefix.

The old scoring revision is retained in the history, and the new update is appended. The implementation imports the first two proofs from the actual input revision and gives no completed status to the actual negative signal, positive signal or tuning remainder. Native statuses and totals are unchanged. The baseline calculation is asserted exactly as 25, 26 and `2021/50`, with 85 atomic gates in the original 100-point total.

## 2. Accounting recognition has a separate anchor

The new revision uses `accepted_revision_commit`, not `accepted_proof_commit`. Accepted map 1.4.0 requires exactly this accounting-revision anchor. Omitting it or supplying both anchor kinds is rejected.

At the unique anchor record, the new mathematical increments must be zero. Its accounting-only increments must match the revision's explicit baseline change. The previous score plus accounting recognition must equal both recorded versions of the no-new-proof baseline:

\[
\frac{202}{5}+\frac1{50}=\frac{2021}{50},
\qquad\text{new mathematical increment}=0.
\]

The first two completed atoms therefore recognize earlier evidence under the new rubric. The anchor itself is excluded from the later-proof update list. This prevents the accounting recognition from appearing a second time as a post-revision proof increment.

The reviewer initially found that removing both anchors allowed an accepted synthetic map-1.4 record to bypass the baseline-versus-current comparison. An independent in-memory negative control falsely declared a new `1/100` proof increment while keeping the actual score unchanged, and the earlier code accepted it. The author corrected that path. The same reviewer control now produces the expected anchor error. No canonical ledger was written by that control.

## 3. Later increments cannot repeat baseline credit

The revision records the complete set of baseline-complete route/atom identifiers. Both the primary ledger validator and the copied coordination-snapshot validator seed their duplicate-detection sets from that list. The primary validator additionally retains the complete historical update scan and the normalization of both old `atom/route` and newer `route:atom` spellings.

Every later update must have zero accounting-only increment. Its proof increment must equal the exact weights of the newly completed atoms, and each referenced atom must be complete and absent from the already credited set. Repeated proof commits, repeated atoms, incomplete atoms and non-atomic parent claims are rejected in the appropriate validation layer. The primary current score must equal the frozen baseline, the historical revision proof increment (zero here), and the sum of permitted later proof updates.

The new regression suite includes an attempted later award of B08.3.1 in both the full ledger and the copied snapshot. It also contains all 32 possible completion subsets of the five leaves, explicitly labeled synthetic bookkeeping fixtures. These fixtures test arithmetic and parent closure; they assert no scientific endpoint or tuning theorem.

## 4. Immutable sources, real commit/tree binding and application guards

The helper pins the original ledger and assessment by Git blob, and the reviewed machine-readable proposal by SHA-256. For old proof and review paths, it requires the new science tree's entries to retain the exact original input blobs. It also compares the local bytes with the declared tree entries. This prevents a changed source from receiving a misleading citation to the old input commit.

The supplied science-tree receipt must identify the same requested full commit as the observed commit object, and that commit object's tree SHA must match the complete fetched tree. A merely well-formed hexadecimal string or an unrelated complete tree is insufficient. The real publication receipt still needs independent verification against the remote objects during the actual-output review.

Application remains opt-in through `--apply`. Before overwriting the live local ledger, the helper requires its blob to equal either the original input or the exact already-generated candidate. A repeated invocation at the same pins is therefore idempotent; an intervening different ledger is rejected instead of being overwritten. The documents and update history are rebuilt from the frozen input, so repetition cannot append the same revision again.

I verified the `input_blobs.json` source entries against the actual original tree. These guards were added after the review identified the initial missing old-source binding and missing commit/tree association. No actual application at a prospective or synthetic publication pin was used to obtain this acceptance.

## 5. Complete historical preservation

The complete original milestone subtree is Git tree `08691f09f9d764616d18457665b66746304329f2`, containing **104 files** including all nested histories. The publication plan preserves that exact tree object under `history/map_1_3_0`. The actual-output review must verify that tree identity; a selected list of copied files is not a substitute.

The local workspace initially contained only 72 of these files in the new frozen directory. The reviewer detected the incomplete materialization by comparing it with the complete remote tree. With the coordinator's authorization, I reused four exact local blobs and retrieved sixteen unique old blobs for the other 28 paths. I then verified all 104 file blobs and sizes and checked that there were no extra or missing paths. The receipt is `history_materialization_receipt.json`. The corresponding 32 missing original historical local paths were restored from the same verified snapshot, with zero changes to any existing file; see `original_history_materialization_receipt.json`.

Two different reproducibility statements are checked:

1. Each archived map 1.0, 1.1, 1.2 and 1.3 reproduces its own four archived products with its own archived manager.
2. The updated manager produces exactly the same bytes as the immediately prior map-1.3 manager when each of those four historical ledgers is supplied.

Both statements pass. The distinction matters: the prior map-1.3 manager already used newer explanatory headings and update metadata when rendering some older ledgers. A regression initially compared that newer rendering directly with every older archived format. The reviewer caught the invalid expectation; the author corrected the test without changing the archived files. The original current map-1.3 products themselves remain byte-identical under the updated manager.

## 6. Checks executed before application

The following bounded checks actually ran on the still-original map-1.3 ledger:

- The milestone validator passes with the original score `202/5`, 75 milestones, 81 atomic gates and total 100.
- The coordination validator passes with its original pinned assessment.
- All 18 coordination regression tests pass.
- All seven existing refined-scoring tests pass.
- The new historical-preservation test passes, covering the four versions and both preservation statements above.
- Independent old/new coordination rendering comparisons preserve both the current historical snapshot and its map-1.0 fixture.
- The independent missing-anchor negative control is rejected after correction.

The old standalone running-domain and absolute-anchor test suites were also attempted. They retain older hard-coded 40.3 and 40.32 current-map fixtures and fail against the already accepted 40.40 ledger. I reproduced their baseline failures with the untouched old manager and old input, confirming that these are pre-existing fixture-scope mismatches. Those files remain unchanged and are not added as current-map CI gates. Their historical products remain reproducible as described above.

The new seven-test map-1.4 suite is inspected, but only its historical test is executed at this stage. The other tests require the real applied map-1.4 candidate and are deliberately deferred. The workflow will execute the coordination tests, the canonical milestone check and that new suite on the submitted candidate. These are bookkeeping/provenance checks, not scientific proof certification.

## 7. Required next acceptance boundary

This review accepts the frozen implementation design and corrected guards. It does not claim that the map-1.4 application, the complete seven-test candidate suite, the exact submitted commit, or its remote workflow has already passed.

After the actual revision commit is published, the next independent review must verify the observed commit/tree binding, execute the guarded preparation against that real pin, compare all retained records and evidence, run the complete new suite and validators, verify the unchanged original historical subtree object, and inspect the final published output. That review must keep the `1/50` accounting recognition separate from new mathematics and leave the remaining actual tuning budget open.
