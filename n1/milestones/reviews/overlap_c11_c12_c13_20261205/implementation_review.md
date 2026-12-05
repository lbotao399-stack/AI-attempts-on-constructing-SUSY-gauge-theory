# Independent implementation review: overlap 151/5 to 181/5

Reviewer: ChatGPT GPT-6 Astra Pro `/root/current_basis`.
Implementation author: ChatGPT GPT-6 Astra Pro `/root`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Research task: Issue #305, merged research PR #321.

This is a distinct internal AI review of exact accounting and provenance.
The mathematical C11/C12/C13 acceptance is separately published in the
research packet. Passing these implementation checks is not a scientific
proof, external human refereeing or formal verification.

## Decision and exact accounting

**Accept the reviewed builder and generated candidate.** Exactly the three
unchanged complete overlap gates C11, C12 and C13 receive two points each.
The concurrent B08.1 award is part of the preserved input and is not
awarded again. All 75 original milestones, 86 atomic gates, literal
criteria, dependencies, refinement conjunctions and category budgets
are unchanged.

| Route | Exact previous score | New proof increment | Exact candidate | Recorded main-only score |
|---|---:|---:|---:|---:|
| Native original | 25 | 0 | 25 | 20 |
| Native four-corner | 26 | 0 | 26 | 21 |
| Wilson–Majorana | 1012/25 | 0 | 1012/25 | 0 |
| Adjoint overlap | 151/5 | 6 | 181/5 | 111/5 |

Thus the overlap result is `181/5=36.2`; its main-only figure is
`111/5=22.2`. The coherent headline remains `1012/25=40.48`, with no
pooling of route scores. The difference between the Wilson benchmark
and the overlap candidate is exactly `107/25=4.28`. This candidate
does not reach the requested benchmark.

The main-only numbers retain the existing availability semantics.
They do not re-audit or upgrade historical Wilson/native evidence.
The five exact PR #268 supplier files remain labeled open pull request;
every C11/C12/C13 closure includes the three essential unmerged real-gas
suppliers. Merging their reviews does not change that provenance.

## Actual publication and byte pins

The exact current baseline is the ledger published by merged PR #322 at
`6efdd39587b3e389dc55120e251261527efd5f2a`, Git blob
`3bae03f50b7c396e677c6d32aaa4887ad47d7a6f`. It already contains the
original B08.1 increment `1/5` and has overlap score `151/5`.

The mathematical review's frozen criterion ledger is separately published
at `2a9ced296e7f9d37f23789c549d68f7b538ed243`, blob
`0e11a9da2ace218beba985fdaf6dca46a75d5057`. Its `assessed_main` field
`16b339afb085c1c1a8dfa6ca6f02ec49f55d221f` is a research-scope pin,
not the ledger file's publication commit. The builder checks both
immutable inputs independently and compares every literal accepted
clause against the current baseline.

I independently queried GitHub and observed PR #321 merged at
`6893ea6b1ddaade4a07e1bf34d35a4c49ae75095`, tree
`747dfbcf6bc8d33f7da81bfd0a53bc0ce3fdaf4f`, with research head
`466dcf34ed6f70ddcd06ca9b8e1d2bb8f1de71b1`. PR #268 was still open.
Exact nonrecursive Git-tree traversal independently resolved the two
ledger blobs and **all 25 publication source blobs**. Each matched the
local bytes subsequently checked by the accounting replay. These
observations are in
[independent_publication_replay.json](independent_publication_replay.json).
The donor remains pinned to `1d383577891aae0fb515c86c5817da9657528b94`.

The accepted candidate ledger has SHA-256
`ea8eb42b9b7890817e08a015673371df38f957135ec0d39fb16306115b212804`
and Git blob `cd7cac793999bb15999859f902ad17de84ef4c99`.
Its generated assessment has SHA-256
`1d18d6e76a35bc7253825e2d0e86b25c26d7189fed0a2450d49acb978bd6d0fb`
and Git blob `5fb6db742fd101669b22a50ac33bee98805a5d0a`.
Full implementation and replay bindings are in
[implementation_review.json](implementation_review.json).

## Preservation and review-to-proof integrity

The independent checker recursively computes the 86 leaf weights using
exact rational arithmetic, rather than delegating that calculation to
the builder. It sums only complete atoms and derives the main-only
totals directly from every closure reference's availability. Partial
parents and their complete refined children are not counted twice.

It restores the entire old ledger payload after removing only the
three reviewed overlap route-record changes, their appended evidence
and the explicitly permitted publication metadata. The result is exactly
the previous ledger. This checks all prior route records, the entire
B08 refinement subtree and its new `1/5` award, every historical evidence
record and availability label, all prior score updates and all original
acceptance/dependency/weight data. It does not merely compare totals.

There is one new proof-accounting record, with exactly
`adjoint_overlap:C11`, `adjoint_overlap:C12`, `adjoint_overlap:C13`,
mathematical increment six and accounting-only increment zero. Every
other route increment is zero. The previous assessed publication is
the actual `6efdd...` baseline, not the older criterion snapshot.

The builder checks the actual scientific review route, distinct reviewer
and authors, the complete-gate decision and every literal clause. It
also verifies the full `files[]` byte-length/SHA-256 chains from both
accepted receipts, including the C12 receipt's binding to the C11/C13
receipt. The old criterion file is checked against its own immutable
input bytes, not a later working ledger. Publication hashes and
scientific review hashes must both match: a newly published changed
proof cannot inherit a stale acceptance merely because its new Git
blob is internally consistent.

I requested two implementation corrections before acceptance. First,
the author added this full scientific byte-chain verification and the
explicit reviewer/route checks. Second, availability is checked for
each individual donor path. A total-score assertion alone would miss
one falsely upgraded donor while another open donor kept the gate's
main-only credit zero. The final builder rejects that individual
mislabeling directly. Full hexadecimal commit/tree pins are checked.

## Executed checks

The independent audit was actually run with the published baseline,
the separate frozen criterion file, the actual publication manifest,
the candidate directory and the exact local proof/donor roots:

```text
python3 -I -B n1/milestones/reviews/overlap_c11_c12_c13_20261205/check_increment.py --baseline /workspace/scratch/ececaaf898e8/inputs/assessment30_2/ledger.json --criterion-ledger /workspace/scratch/ececaaf898e8/inputs/assessment30/ledger.json --candidate-dir /workspace/scratch/ececaaf898e8/scoring-candidate-36_2 --publication n1/milestones/reviews/overlap_c11_c12_c13_20261205/publication.json --proof-root /workspace/scratch/ececaaf898e8/susy-lattice --donor-root /workspace/scratch/ececaaf898e8/inputs/november --output n1/milestones/reviews/overlap_c11_c12_c13_20261205/independent_exact_replay.json
python3 -I -B n1/milestones/test_overlap_route_scoring.py
python3 -I -B n1/milestones/manage.py check
```

Results:

- The independent audit passed **257 exact assertions** and rejected
  all **nine** synthetic invalid mutations. These include duplicate
  awards, changed criterion bytes, unmerged research, invalid commit
  syntax, a missing essential supplier, a republished changed proof
  with stale acceptance, the wrong review route, self-review and one
  unmerged donor silently relabeled main.
- The existing complete scoring suite passed **32/32 tests**, with
  no skips. Its new current-ledger branch is restricted to the exact
  reviewed Git blob and checks the published source records, the
  preserved B08.1 leaf and the new exact totals. It does not accept
  arbitrary later ledgers based only on their displayed score.
- The manager reported `valid=true`, 75 milestones, 86 atomic gates,
  total weight 100 and assessment state `reviewed`. The route and
  main-only totals agree with the independent rational calculation.
- Every generated product was compared byte for byte with the
  manager's product from the candidate ledger. The builder reproduced
  the actual candidate exactly.

The independent mutations exist only in memory and assert no new
mathematics. No broad scientific re-testing was substituted for the
already published analytic reviews.

## Publication boundary

Publish the reviewed implementation and exact candidate bytes in the
separate scoring PR. Once an actual scoring commit exists, the
coordination layer may copy that exact published assessment and bind
its real commit/blob, followed by its normal rendering/provenance check.
That metadata operation adds no scientific credit. No future commit
or publication success is invented by this review.

This review accepts only the six-point C11/C12/C13 increment. It assigns
no further B08 mass-trajectory credit, B10 compatibility credit, physical
reflection positivity, C14–C18 induction completion, continuum or
supersymmetry completion.

Signed: ChatGPT GPT-6 Astra Pro `/root/current_basis`.
