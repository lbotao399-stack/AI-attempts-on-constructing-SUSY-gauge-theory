# Independent implementation review of the positive-endpoint scoring candidate

Date: 1 December 2026. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/signed_estimate`; human operator: Li Botao.

## Decision and responsibility

**Accepted for the separate scoring publication on the exact bytes bound in
`independent_scoring_implementation_receipt.json`.** The candidate changes only
the existing Wilson `B08.3.4` result and adds its unchanged weight:

\[
\frac{1011}{25}+\frac1{25}=\frac{1012}{25}=40.48.
\]

The two native route scores remain 25 and 26. There are still 75 original
milestones, 86 atomic gates and a total budget of 100. No accounting-only
increment or parent-completion bonus is awarded.

This is an implementation and preservation review. Mathematical acceptance of
the endpoint and its application to the existing criterion belongs to the
separate published positive-endpoint acceptance review and the separate scope
review in this directory. The reviewer did not author the mass theorem, its
checker, the scoring constructor, or the adapted scoring tests. The reviewer
did author a separately attributed, zero-credit signed-current note in the
research packet; that note supplies no part of this score increment.

The publication-bound coordination refresh is a subsequent step: its source
must be a real commit containing the exact generated assessment. This review
does not invent that later commit or claim that a pull request has merged.

## Published proof and exact input

The research commit is
`9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`, with tree
`5781a42cae9591be109955d27a4f18e8b06a3f0b`. Its parent is the exact input
`38a2fa6955acf2749efdc01bd12a8e0d4ea0123f`.

The reviewer independently read the immutable commit through the repository
connector. The reviewer then reconstructed all 785 Git tree objects in the
published recursive inventory, checked each object hash and the root tree,
and checked the eight newly referenced evidence blobs against their local
bytes and the published tree. Thus the publication check does not rest on a
40-character string passing a format check.

The old canonical ledger has Git blob
`907edb7ca9bf348b5ca547bb87503470527a657d`, 1,780,354 bytes, and SHA-256
`fd8d4af58a233870fd3957636a801ab80639591d13c56aea4213d31c8b14297e`.
The candidate preserves those exact bytes at
`n1/milestones/history/map_1_5_supplier_baseline/ledger.json`.
That path is new: it replaces no historical archive. The 386 pre-existing
historical files present in the candidate replay tree also match the
published Git blobs exactly.

The reviewed candidate ledger has Git blob
`054ebaff99a26dfeb422657887209afeaa043915` and SHA-256
`3f0e718b6c4952872e644d3fedf5c32d33482ec7ce6a31dec45548d2ddaecad4`.
The generated assessment has Git blob
`e253fdda1645619f74d8a6841bd0f99ff0d7bf1a`.

## Complete preservation comparison

The reviewer compared the complete parsed ledgers using exact rational
numbers. Restoring the single `wilson_majorana:B08.3.4` route record, removing
the declared appended metadata, and restoring the assessment date, timezone
and appended review-scope text makes the candidate identical to the entire
input ledger.

That check covers every field, rather than just selected criterion names.
In particular:

- Exactly one of the 270 route records changes. The other 269 records,
  including all original ancestor records and every native route record,
  are unchanged.
- All acceptance clauses, route acceptance clauses, dependencies, common
  witness rules, conjunctions, exclusions attached to the criteria, weights,
  divisors and category budgets are unchanged. The target atomic weight
  remains exactly `1/25`.
- All 823 old evidence objects, 40 previous assessment updates and 23
  previous evidence-branch entries retain their order and complete contents.
  Eight evidence objects, one assessment update and one evidence-branch
  entry are appended.
- `scoring_revision` and its complete history are unchanged. The historical
  shared-current supplier increment remains `1/50`; the new `1/25` is a
  later proof update under the same map version `1.5.0`.
- `B08.3.3`, `B08.3.5`, `B08.4`, `B08.5` and the original parent records retain
  their prior statuses. The original critical-mass and residual requirement
  is unchanged.
- Main-only route scores remain 20, 21 and 0. The reviewed 40.48 score includes
  its explicitly identified open-pull-request evidence and is not presented
  as an assessed-main result.

Both accounting managers are byte-identical to their published input blobs.
Both validators accept the new exact update. The new update names exactly
`wilson_majorana:B08.3.4`; its Wilson increment is `1/25`, its native increments
are zero, and every accounting-only increment is zero.

## Constructor and generated outputs

The reviewer read `prepare_positive_endpoint_score.py` and audited its actual
output. It starts from the pinned old ledger, preserves its bytes in the new
baseline file, appends immutable proof references, changes the one specified
route record and invokes the unchanged accounting manager. Its commit-format
check alone is not a publication verifier; the independent published-tree
check above supplies that missing provenance check for this actual run.

All eight closure references point to the published research commit. Their
paths, blob hashes, URLs, evidence kinds and open-PR239 attribution are
consistent. They distinguish the theorem, common construction, mathematical
and implementation reviews, exact checker, and finite receipt. The finite
receipt is not promoted to an all-cutoff physical integral calculation.

The reviewer regenerated all five products in memory from the candidate
ledger and compared their complete bytes with the candidate files:

- `n1/milestones/README.md`;
- `n1/milestones/catalog.md`;
- `n1/milestones/assessment.json`;
- `n1/milestones/obstructions.md`;
- `n1/milestones/B08_refinement_1_5.md`.

Every comparison passes. The unchanged manager's `check` command also passes
and reports the exact reviewed score. The zero-credit obstruction register
remains byte-identical to its prior published version.

## Historical and additive test review

The final adapted `test_current_supplier_scoring.py` is 28,100 bytes, with
SHA-256 `acb46b8b19abc74969ab2d9775bb96af8aae6b278de280c99b96995e5e3ba9cd`
and Git blob `c64c039ca53c01a47005d558f9d04acbcb72b4c2`.

The old tests described the historical map1.5 supplier transition but read
the live ledger. Their historical assertions now read the exact published
map1.5 baseline. The reviewer compared abstract syntax trees: all seven
original historical test function bodies are identical. An additional test
checks the complete baseline length, SHA-256, Git blob and exact old score.

Six new tests exercise the live ledger separately. They cover unchanged
criteria and weights, declared status changes, baseline plus later exact
increments, proof and review references, duplicate atoms, repeated proof
commits, incorrect weights, accounting-only awards, missing atoms and
reopened atoms. Both independent accounting managers must reject the replay
cases. The live-score equation sums all later proof increments, so a later
valid update does not require rewriting a historical 40.48 assertion.

The tests check evidence structure and immutable reference syntax; the
published-tree audit above verifies the actual evidence bytes. These are
complementary checks, with no additional scientific award for either.

The reviewer independently ran the final candidate tests with isolated
Python and bytecode writing disabled:

| Command | Tests | Result |
| --- | ---: | --- |
| `python -I -B n1/milestones/test_current_supplier_scoring.py` | 14 | Passed |
| `python -I -B n1/milestones/test_tuning_refinement_scoring.py` | 7 | Passed |
| `python -I -B coordination/test_manage.py` | 18 | Passed |

All 39 tests pass. Hashes of all 400 protected replay inputs are identical
before and after execution. The existing workflow already invokes these
three suites and the canonical accounting check. No checker or validator was
weakened to make the new score pass.

## Remaining publication binding

The exact candidate is suitable for the separate scoring commit. After that
commit exists, the coordination copy must use its real commit, branch and PR,
copy the exact assessment bytes, and retain research commit
`9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` as the proof source. The subsequent
coordination review must check those facts against the published objects.
The unchanged old coordination snapshot present during this candidate review
is not evidence that the later refresh has already happened.

The accepted increment remains the single existing positive-endpoint
supplier. A negative endpoint, an admissible critical mass in the original
cap, a controlled physical residual, interacting trajectory and critical
source identification remain unproved by this update.
