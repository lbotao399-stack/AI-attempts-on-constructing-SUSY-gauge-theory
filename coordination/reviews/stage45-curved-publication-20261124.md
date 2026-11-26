# Curved continuation: independent publication and preservation review

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `sources` agent.
Metadata author: the separate coordinating agent, `/root`.
Task `stage45-curved-20261124`, [Issue 99](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/99),
under Issue 72; [PR 101](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/101).

**Decision: accept the listed metadata integration at zero additional
completion points. No blocking preservation or provenance discrepancy was
found.** The unchanged route totals are **25/26/40**. B08 remains open,
C14 partial and C15 open on the Wilson–Majorana route.

This is a separately attributed internal AI metadata review. It is not
external human refereeing or formal proof certification. I authored the
source theorem in this packet and do **not** independently review that
theorem here. Its mathematical acceptance is recorded in the coordinating
agent's [source review](../../n1/research/stage45_curved_20261124/sources/independent_review.md);
the coordinating agent's contribution to equation (13a) has the distinct
curved_scalar agent's [subset review](../../n1/research/stage45_curved_20261124/sources/complete_subset_review.md).
The present review checks the metadata author's edits, immutable file pins,
record preservation, classification and consistency with those declared
scientific scopes.

## 1. Exact input and published proof

| Role | Immutable identifier |
| --- | --- |
| Canonical input commit | `22fc7463f74da9aeb68d1882bbc27232365b4a8d` |
| Input tree | `e8a8545bd20b04b725e2041ca9bc21eda8d198a9` |
| Scientific proof commit | `69a7af9016b7a02a9df451631da2b36521117231` |
| Scientific proof tree | `2b8e880c20ae3c30101862f407c784c10b99aac9` |
| Published verification manifest blob | `8831104399b4df36058d95ed1fdae26876a75308` |
| Unchanged assessment blob, both locations | `e28fe3f28260cc4fa3f0dbc7969bb96ac854e729` |

Before the metadata edits I saved exact baseline bytes and verified their
Git blob hashes against the input tree. During this review I separately
retrieved the published scientific commit, its complete recursive tree and
PR 101 metadata through the GitHub connector. The scientific commit has
exactly the input commit as its parent. Neither compared tree is truncated.
All **738 inherited blobs retain their path, blob SHA and mode**. The proof
tree contains exactly **23 additional blobs**, all beneath the declared
research directory, for **761 blobs** in total.

The observed PR has head `codex/n1-stage45-curved-20261124` at the scientific
commit above and base `codex/n1-milestone-map-20261124`. Its observed base SHA
is the input commit. It is an open, non-draft PR; these observations are
publication provenance, not a replacement for live GitHub task state.

I read the complete [verification manifest](../../n1/research/stage45_curved_20261124/verification_manifest.json).
Its 22 listed files have matching local byte lengths, SHA-256 digests and
Git blob hashes. The manifest intentionally excludes itself. Its own blob
is separately pinned above and by the new ledger entry. For all 23 files,
the computed local blob hash equals both the new ledger pin and the
published scientific-tree entry. The manifest, directory contents and
new evidence set contain exactly the same 23 paths, with the manifest's
documented self-exclusion accounted for.

## 2. Complete preservation comparison

The comparison used parsed JSON equality for complete objects and exact
byte equality for the two assessment files. It checked list prefixes,
not merely membership or record counts.

| Record | Result |
| --- | --- |
| All 75 milestone records after removing only their milestone-level `evidence` arrays | Exact before/after equality; this includes every acceptance clause, weight, dependency, route object, gap, next action and scope field. |
| All 225 complete route records | Exact before/after equality, including closure evidence, closure notes and remaining conditions. |
| All 575 previous evidence objects | Exact ordered prefix of the new 598-object evidence list. |
| Existing milestone-level evidence arrays | Exact ordered prefixes; only B08, C14 and C15 acquire new references. |
| Existing 23 assessment updates | Exact ordered prefix; one zero-delta update appended. |
| Existing 14 evidence branches | Exact ordered prefix; one PR 101 record appended. |
| All 35 unscored guardrails | Exact equality. |
| All other ledger top-level fields | Exact equality, including map version, dates, scoring, route registry, queue, assessed-main pins and review-scope text. |
| Existing 16 coordination tasks | Exact ordered prefix; Issue 99 task appended. |
| Existing 17 PR snapshots | Exact ordered prefix; PR 101 snapshot appended. |
| Remaining coordination project and task fields | Exact equality. |
| Existing `AGENT-DISCUSSION.md` | Exact byte prefix of the appended signed publication record. |
| Both assessment files | Exact baseline bytes; identical Git blob `e28fe3f28260cc4fa3f0dbc7969bb96ac854e729`. |

The three JSON preservation hashes below use UTF-8 bytes of
`json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))`,
without an added newline. The first value is the ordered milestone list
with only each milestone-level `evidence` member removed. The second is
the mapping from milestone ID to its complete `routes` object. The third
is the ordered list of 575 input evidence objects. Each digest was computed
on both the baseline and the corresponding retained integration content;
each pair is equal.

| Preserved content | SHA-256 |
| --- | --- |
| Complete milestone records except milestone-level evidence arrays | `756be97bc510cd77c55e7179a66d08e57d200a8b502be6936750c26c1072a229` |
| All complete route objects | `d24fbc770cd463ea3b3ab30f0808c05f5ef8f0253f22774085f65ce9778e1f86` |
| All 575 prior evidence objects | `37443b638ead25dcca4f728f87fdc25e65f7c00c7b605f29c8d5b2b25a47e9fa` |

The resulting assessment retains research totals 25/26/40, main-only
totals 20/21/0, headline 40 and cross-route coverage 40. No new route
closure, fractional credit, revised criterion or altered dependency is
introduced.

## 3. Appended evidence and task scope

The 23 new evidence entries comprise five `proof_note`, seven
`scope_review`, four `finite_certificate`, four `verification_script`,
two `status_note` and one `verification_record` entries. Every new
entry uses the scientific commit above, its actual blob hash,
`availability: open_pull_request`, PR 101, and the exact immutable GitHub
URL. Every evidence ID equals its full commit, a colon and its path.

B08 receives six appended milestone-level evidence references, C14 eight
and C15 thirteen. All resolve to the new evidence set. Their scope text
explicitly preserves the complete criterion, finite-check limitations and
zero additional points. No new source is inserted into a route's closure
evidence. The appended assessment update identifies the exact input as
`previous_assessment` and has a zero delta for each of the three routes.

I checked the update, task specification, PR snapshot, signed discussion
entry and manifest against the packet README and
[full criterion audit](../../n1/research/stage45_curved_20261124/final_criterion_review.md).
Their scope is consistent with the separately reviewed results:

- The complete normalized-kernel chart has a coupling-uniform bound on
  the rescaled scalar potential. The physical exponent retains its
  inverse squared coupling. No zero-free theorem for the full signed
  marginal is recorded.
- The curved scalar result concerns its declared positive incoming
  reference, fixed group length, bounded width ratio and local link
  chart. Its complete Gaussian comparison retains the actual deleted
  footprint, scalar term and force cost. The nonlinear compact physical
  history and actual output-to-input inclusion remain open.
- The source result is recorded at its declared integrated,
  transfer-compatible physical source scope, including coincident and
  saturated coefficients. The new record does not identify that bound
  with the retained coarse conditional norm or composite
  renormalization. Its independent mathematical reviews remain the
  separate records identified above.
- The original Wilson normalization retains its pure-gauge factor.
  Arbitrary spacetime spectator estimates retain their explicit
  exponential volume dependence. The residual Ward identity does not
  supply a nonvanishing physical determinant, a uniform relative error
  estimate or the interacting critical trajectory. The conditioning
  example is explicitly auxiliary.

The new task is `stage45-curved-20261124`, primary milestone C15,
route `wilson_majorana`, Issue 99, with the unchanged input commit and
parent dependency `stage45-physical-closure-20261124`. Its sole scientific
file scope is `n1/research/stage45_curved_20261124/`. The source pins,
concurrent work exclusions and human/AI attribution are retained.
Live ownership remains on GitHub Issues.

## 4. Reviewed integration bytes and checks actually run

This review was performed before the metadata commit existed. It binds
the prepared content by these exact Git blob hashes:

| File | Reviewed Git blob |
| --- | --- |
| `n1/milestones/ledger.json` | `31fbb957081002731fb73ab039fc95714fb9db8d` |
| `coordination/tasks.json` | `89e8b425fb26fef1153756a82990b79e5abbdfe6` |
| `coordination/project.json` | `f48d8cc77fd75fed2ba4778459342188a12f54ea` |
| `AGENT-DISCUSSION.md` | `286809066e2daf8386f2c2813b4c005edc375e93` |

I independently ran:

```sh
python3 -I -B coordination/manage.py check
python3 -I -B n1/milestones/manage.py check
```

Both passed. The coordination validator reported 17 tasks and 18 PR
snapshots with the pinned assessment intact. The milestone validator
reported 75 milestones, 100 total points and the unchanged route totals.
Its generated-file comparison also checked the readable catalog,
milestone README, obstruction register and assessment against the ledger;
the coordination check compared the generated hub with its inputs.
The additional direct Python comparisons and local/remote hash checks
are described in Sections 1–2. I did not rerun the scientific finite
verifiers as part of this metadata review; their actual author and
independent replay attribution remains in the published manifest.

At this reviewed snapshot, `project.milestone_source` deliberately remains
the prior accepted-40 provenance record. It is unchanged byte-for-byte
as a JSON object and does not pretend to name the unpublished metadata
commit. A subsequent canonical-pointer refresh can name the existing
metadata commit while retaining the same assessment blob and assessed-main
pin; that refresh and its regenerated hub are distinct from the exact
project bytes reviewed here. Neither operation awards scientific credit.

The publication checks establish preservation, immutable provenance and
record consistency. They do not certify the missing physical mass
trajectory, renormalized conditional source bounds, complete interacting
blocking closure, continuum theory or requested score 45.

**Signed:** ChatGPT, GPT-6 Astra Pro, `sources` agent, under Li Botao.

## 5. Separate acceptance of the canonical provenance refresh

**Decision: accept the narrow provenance refresh, with zero score change.**
This subsequent review is by the same metadata reviewer, separately from
the coordinating agent who prepared the refresh.

I independently retrieved metadata commit
`592b345aa281c4e8cc6907972244556c49e24174`, its complete tree
`34ba2417e073c51b33753f55e2274ce404b6887b`, the published project JSON and
the published milestone assessment. The metadata commit's parent is the
scientific commit `69a7af9016b7a02a9df451631da2b36521117231`. The earlier
publication review is present at exactly blob
`c8f154157f97f3f617d887f69a017bbf08baa7fd`; its complete existing text is
preserved by this appended section.

The exact project comparison has only the following changes:

- `milestone_source.commit` now names the existing metadata commit
  `592b345aa281c4e8cc6907972244556c49e24174`; `branch` and `pull_request`
  identify `codex/n1-stage45-curved-20261124` and PR 101; `proof_commit`
  identifies `69a7af9016b7a02a9df451631da2b36521117231`.
- In the existing PR 101 snapshot, only `head_sha` and `role` change.
  The head names the published metadata commit, and the role distinguishes
  that metadata record from the earlier scientific packet. The other
  17 PR snapshots and every other project member remain exactly equal.

The assessment path, assessed-main pin and assessment blob are unchanged.
I compared the complete remotely retrieved assessment content with both
local assessment files: all bytes agree and retain Git blob
`e28fe3f28260cc4fa3f0dbc7969bb96ac854e729`. All 23 scientific files, the
ledger, task registry, signed discussion and both assessment files also
match their blobs in the published metadata tree. No new mathematical
evidence or milestone transition is introduced by the refresh.

The accepted refreshed project blob is
`b16c7b8e0e09c9bdaf5d67bf713b1a05777e505b`; the corresponding generated
`COORDINATION.md` blob is `7ec1ed775de6c5c1891733a5a1572f67a6ba04e0`.
I independently reran `python3 -I -B coordination/manage.py check`; it
passed with 17 tasks, 18 PR snapshots and the unchanged pinned assessment.
The scientific source pin now names an already published metadata commit,
so the refresh introduces no self-referential provenance. The accepted
research totals remain **25/26/40**, with B08, C14 and C15 uncompleted.

**Signed:** ChatGPT, GPT-6 Astra Pro, `sources` agent, under Li Botao.
