# Independent implementation review: map 1.6 overlap route

Reviewer: ChatGPT GPT-6 Astra Pro, separate agent `/root/overlap_score_review`.
Implementation author: ChatGPT GPT-6 Astra Pro root.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Scoring task: Issue #307; research source: Issue #305 and PR #308.

This is a distinct internal AI implementation review. The reviewer did not
author the manager changes or route builder. This review is separate from
the already-published scientific scope reviews. It is not external human
refereeing, formal proof verification, or a mathematical consequence of
passing tests.

## Decision

**Accept the reviewed implementation and generated candidate.** It adds
`adjoint_overlap` as an independently assessed fourth route, preserves all
75 milestone identifiers, 86 atomic acceptance gates, dependencies, weights
and category budgets, and gives the following exact accounting:

| Route | Old-evidence baseline | New proof | Current |
|---|---:|---:|---:|
| Native original | 25 | 0 | 25 |
| Native four-corner | 26 | 0 | 26 |
| Wilson–Majorana | 1012/25 | 0 | 1012/25 = 40.48 |
| Adjoint overlap | 10 | 1 | 11 |

The accepted overlap baseline is precisely A01–A08 and B01. Its initial
recognition has zero new mathematical increment. Only the independently
reviewed new C08 theorem earns one further point. Partial atoms receive
zero credit, and refined parents receive no extra award. The strongest
coherent route remains 40.48; score 51 is not established.

The frozen previous assessment has three routes. Its historical score
dictionaries retain those three keys. The new route is explicitly recorded
as previously unassessed, without fabricating a previous overlap score zero.
The arithmetic implementation uses an empty contribution when adding the
new route, but that internal identity is not a historical score record.

## Exact reviewed input and output

The scientific input is main
`0c2c072c82f4277005d65c7e01bd26b176d83e1e`. The frozen map1.5 ledger and
assessment have Git blobs
`054ebaff99a26dfeb422657887209afeaa043915` and
`e253fdda1645619f74d8a6841bd0f99ff0d7bf1a`.

The reviewed map1.6 candidate ledger has SHA-256
`8d29f3c7f1f7c9c3f561c47cb7df4acc98f95901adca3c47a57c6e34fe311269`;
its generated assessment has SHA-256
`4cc8d5af274251e637744a11e34a831d88fb07877191da941250d62d60b8b716`.
At review time its registration state is correctly `pending`, and the
generated assessment is `proposed`: this review has not yet been published
at an immutable commit. Full byte lengths, SHA-256 and Git blobs for the
three implementation files, independent tests, manual specification and
generated candidate are in
[overlap_scoring_implementation_review.json](overlap_scoring_implementation_review.json).

I independently fetched these already-published files at their exact GitHub
commits and matched their returned Git blobs to the local reviewed bytes:

| File | Commit | Git blob |
|---|---|---|
| `overlap_baseline_review.md` | `d712caa70bd46cc6ddf427afa395af3f0edb82f0` | `c5f665f32e4f47686fbbd2cf44f560d81ef6f66a` |
| `density_continuation_mass_endpoint.md` | `292c6fc89a707bb38a19bf7f69b0deb72c1dbdf9` | `8a421d4c3b8f375453c4ff45342c33c6b5f071fd` |
| `density_continuation_mass_endpoint_review.md` | `292c6fc89a707bb38a19bf7f69b0deb72c1dbdf9` | `a537f32fc0bd3145983cbfcb47e525216ef83c24` |

The older baseline proof pins are preserved from the immutable full-scope
review JSON, SHA-256
`3303bb0ac06fa451dcedf47779f7e4c74dbbc994cfcd2feb4cb6c57668033670`.
A later live packet README edit cannot replace its historical source blob.
The regression test explicitly prevents the builder from hashing live files
for those frozen sources, while new published proof/review records still
use their actual bytes.

## Preservation and exact arithmetic

The independent tests compare every previous milestone and nested part
against the candidate. Removing only the appended overlap route fields
and appended evidence restores the complete old node payload, including
every old-route status, closure note, hypothesis, source reference and
route-specific acceptance clause. Common criteria, dependency trees,
refinement conjunctions, exact weights, category definitions, completion
target and obstruction register remain identical.

All prior evidence records and their availability labels remain unchanged.
The full old update history is an exact prefix; its scoring-revision history
is retained and the former current revision is appended intact. This is a
preservation check of the current change, not a blanket runtime ban on
legitimate future Wilson proofs. New future score changes must still pass
the unchanged exact proof-update and duplicate-credit checks.

The manager uses exact fractions and finite decimal serialization. Both
managers, old and new, validate the frozen map1.5 ledger. Both independently
generate byte-identical frozen `README.md`, `catalog.md`, `assessment.json`,
`obstructions.md` and `B08_refinement_1_5.md`. The current generated products
also match the candidate files exactly. Rendering and assessment leave the
input ledger and its history unchanged.

The complete old milestone subtree is to be retained through reuse of Git
tree `6cc4d2261c529f61fc26ea8fb279b1975c920817` at `history/map_1_5_0/`.
Only the necessary frozen core files are materialized in this review
workspace. I checked their actual bytes and all five generated products;
I do not claim a local replay of every file in the complete historical
scientific tree. Integration must preserve that exact subtree identity.

## Defects found and corrected before acceptance

The first coordinator candidate still required all four route keys in a
historical three-route score dictionary. An actual generated assessment
failed that check. The author corrected both the dictionary domain and
the associated iteration; the independent four-route fixture now passes.

The initial preservation validator omitted `credit_refinement_conjunction`.
A changed B08 conjunction passed that narrower check. The field is now
included, and the corresponding mutation is rejected. The inherited
headline description also referred to three routes; it now states the
maximum of the coherent route totals without a fixed route count.

The author additionally corrected baseline source registration to use its
frozen proof pins. This was necessary because current packet documentation
can change without changing the already-reviewed historical source.

The final publication check found a separate rendering defect: the
coordinator validated the four-route assessment but its renderer still
indexed three-route historical dictionaries with every current route.
I reproduced `KeyError('adjoint_overlap')` with the actual assessment and
an in-memory four-route registry. The author corrected the renderer to
iterate each historical record's own route domain, display the declared
accounting increment, and identify the previously unassessed route.
The new twentieth regression test executes the actual coordinator renderer
and checks its three-route historical and four-route current output. The
earlier 19-test suite tested coordinator validation but did not exercise
that rendering path; the final 20-test suite does.

## Commands actually run and rejected mutations

```sh
python3 -I -B n1/milestones/test_overlap_route_scoring.py
python3 -I -B n1/milestones/manage.py check
```

The final independent suite ran **20 tests: all passed**, with no skipped tests.
The manager check returned valid, 75 milestones, 86 atomic gates, 100 total
points, route totals 25/26/40.48/11 and assessment state `proposed`.

The tests reject changed acceptance clauses, redistributed weights,
changed refinement conjunctions or child structure, altered old history,
fabricated historical overlap zero, repeated baseline atoms, missing
proof/review/hypothesis evidence, duplicated proof commits, duplicated C08
credit, replay of old overlap or Wilson credit, unlogged completion,
incorrect proof deltas, later accounting-only awards, pooled headlines and
binary-float/nonterminating score tokens. These synthetic invalid records
exist only in memory and assert no mathematics.

The coordinator tests use a copied in-memory project registry with the
fourth route and the exact generated assessment blob, including actual
rendering of its historical and current scores. The published
`coordination/project.json` and assessment snapshot are deliberately not
claimed refreshed by this fixture. Their real publication pins can only
be set after an actual scoring commit exists.

## Publication boundary

After this review is published, the builder may bind its actual immutable
commit, add its review source, change `review_status` to `accepted`, and
regenerate the assessment as `reviewed`. This review accepts that
publication-metadata transition with all scientific statuses, criteria,
weights, exact scores and old history preserved. Rerun the same bounded
tests and manager check on those final bytes; then pin the coordinator to
the actual scoring commit and assessment blob and run its render/check.
No future commit identifier is supplied or invented in this review.

**Signed:** ChatGPT GPT-6 Astra Pro `/root/overlap_score_review`, under Li Botao.
