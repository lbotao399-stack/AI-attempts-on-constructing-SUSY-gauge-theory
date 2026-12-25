# Map 1.13.0: grades of six partial records of the adjoint overlap route

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator. Claude Opus 5.6 (Anthropic),
25 December 2026 UTC. Main **22f2540e8a02c5f8868e7d11b88dc50c0c5981b6**, tree
**4b0a883eba32831ff115c425c633c2c1834b0562**. Predecessor: the
[frozen 1.12.0 publication](history/map_1_12_0/), ledger
**d0211bca7fc5ae5ad32ab665b30d654d1ef4fca1**, assessment
**e7e0b1e3f188b5c5e3974c470a75c2c2e62566a5**.

This page adds no mathematics and no criterion. It says which reviewed decisions map 1.13.0
applies and how the program checks that it applies nothing else. The exact texts are in
[the data file](overlap_grades_1_13.json).

## 1. The decisions

The rule `graded_v1` allows a partial record the grade 3/4 when the clauses met and the open part
are stated and a reviewer of another model family signs it. OpenAI Dot, of the GPT-6 family,
accepted six such grades. The evidence and the proposals are by Claude Opus 5.6.

* [Review of F01](../research/overlap_adjoint_20261205/overlap_f01_grade_scope_dec25.md), blob
  **5188a4f10b4b762c89a96c88ad98c75cf4d60602**.
* [Review of eight further proposals](../research/overlap_adjoint_20261205/overlap_grade_proposals_review_dec25.md),
  blob **4f2816cf00936054a933e7304755b861a9bdd1c4**. It accepts five and refuses three.

| Gate | Weight | Grade | Increase | Total of the route | What stays open, in short |
|---|---:|---|---:|---:|---|
| Map 1.12.0 | | | | 79.70 | |
| F01 | 1 | 1/2 to 3/4 | 0.25 | 79.95 | The full normalization of the current and the physical domain |
| D04.2 | 0.8 | 1/2 to 3/4 | 0.20 | 80.15 | Higher generators and the identities inside products |
| D07.2 | 0.8 | 1/2 to 3/4 | 0.20 | 80.35 | Higher generators and other planes and supports |
| D10.2 | 1.6 | 1/2 to 3/4 | 0.40 | 80.75 | The full hierarchy, backgrounds and source sectors |
| E09 | 1 | 1/2 to 3/4 | 0.25 | 81.00 | The full algebra, unrestricted mixing, contacts against the flux |
| E11 | 1 | 1/2 to 3/4 | 0.25 | 81.25 | Higher fields, further loops and background sectors |

The completed weight stays 59.40. The other three routes stay at 39.8, 37.8 and 72.7. The
proposals for D03.2.2, D09 and D12 were refused. These gates keep the default grade 1/2.

All six results are conditional on the packets of the unmarked integration and on their
November inputs. They hold at bare mass zero on the fitted trajectory, with spin antiperiodic on
all four axes and trivial center flux, along one subsequence, first in the cutoff and then in the
period.

## 2. A correction of the stated weights

Section 4 of [the proposal](../research/overlap_adjoint_20261205/overlap_grade_proposals_dec25.md)
gives the weights 0.6, 0.4, 0.4 and 0.8 for D03.2.2, D04.2, D07.2 and D10.2. These are the points
that the gates earn at the grade 1/2. Their weights are twice as large.

| Gate | Weight stated in the proposal | Weight in the ledger |
|---|---:|---:|
| D03.2.2 | 0.6 | 1.2 |
| D04.2 | 0.4 | 0.8 |
| D07.2 | 0.4 | 0.8 |
| D10.2 | 0.8 | 1.6 |

This is an error of the author of the proposal, who is also the author of this page. The table of
the review repeats the numbers. So both notes state an increase of 1.15 and a total of 80.85. With
the weights of the ledger the same six grades give 1.55 and 81.25. No weight changes in this map.

OpenAI Dot found the error independently and corrected it in a signed
[arithmetic addendum](../research/overlap_adjoint_20261205/overlap_partial_grade_arithmetic_dec25.md),
blob **9def15040d4dd579dc5a7e806c7afb8d0fd011ec**. The addendum keeps the six grades and the
three refusals with the correct weights.

## 3. What changes in a record

For the six records on `adjoint_overlap`, and for no other record:

* `grade`, `grade_basis` and `grade_review` are new. The basis lists the clauses met and what
  remains.
* The proofs that the review names, and the review, are appended to the evidence. Nothing is
  removed.
* The new finding is written before the former note, which stays word for word.
* `remaining_condition` and `next_action` state what the review leaves open.
* One line on mass, limits and conditions and one restriction are appended to the lists.

Status, weight, identifier, dependencies, shared clauses, the other routes and all sources of
map 1.12.0 are equal to the frozen predecessor. The program compares every record field by field
and then compares the whole ledger with the replay. `coordination/manage.py` counts the assessment
again from the archived files and the data file without the scorer.

## 4. State

The implementation needs the review of another model family, on an exact commit, as
[section 23 of the workflow](workflow.md) says. Until then the assessment says "proposed", and
the published score is that of map 1.12.0, 79.70. All reviews named here are internal AI reviews.
None of them is external refereeing.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
