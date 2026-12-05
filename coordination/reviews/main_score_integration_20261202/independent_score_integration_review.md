# Distinct accounting and preservation review of the main integration

Date: 2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/score_audit`.
Integration author: `/root/integration_builder`; coordinator: `/root`.

**Decision: ACCEPT the exact local candidate bound by the accompanying
manifest for bounded integration of the already reviewed assessment.**
This is an internal AI review. It is not external human refereeing or
formal verification, and it awards no new mathematical credit.

## Inputs and reviewed bytes

- Current-main input: `3e6e980e15db69fdbd3c2ebe2d620229217efa3a`.
- Accepted scoring source: PR #262,
  `62730ff0206b84aa915a358827b7b88c0dc86755`.
- Immutable accepted milestone subtree:
  `6cc4d2261c529f61fc26ea8fb279b1975c920817`.
- Assessment source: `6628e24b45b30b59b79c3093d7aa6bb2efc15138`.
- Assessment Git blob: `e253fdda1645619f74d8a6841bd0f99ff0d7bf1a`.
- Ledger Git blob: `054ebaff99a26dfeb422657887209afeaa043915`.

The reviewer retrieved immutable GitHub source trees independently and
compared every candidate milestone file with its original Git blob and byte
length. **All 425 milestone blobs match the accepted source exactly.**
This includes the frozen earlier maps, their full histories, the current
ledger, criteria, generated catalog, manager and tests. No scoring rule
was changed for this integration.

The accompanying `independent_integration_file_manifest.json` binds the
432 locally changed or added files, including 406 changed or added
milestone files and 15 modifications to existing main files. Its SHA-256 is

```text
7fbace801695f2994762213deb22c0dfffb1a647958abf657dc26e82694d9760
```

The review itself and its new receipt are added after that candidate
snapshot. They do not modify a reviewed scientific or accounting file.

## Independent accounting

The reviewer independently traversed the recursive milestone tree and
summed only complete leaf weights using exact rational arithmetic, without
using the manager's reported total as the calculation.

| Quantity | Independently computed |
|---|---:|
| Original milestones | 75 |
| Atomic gates | 86 |
| Total available weight | 100 |
| Native original | 25 |
| Native four-corner | 26 |
| Wilson–Majorana | 1012/25 = 40.48 |

All 75 original main milestone identifiers, categories, titles, weights,
acceptance statements, dependencies and scope notes are unchanged.
All 650 evidence records already in the main input remain byte-equivalent
as parsed records in the imported 831-record ledger. The full completion
target and category budgets are unchanged.

The newly displayed main score consists entirely of previously reviewed
records. Its historical decomposition is

```text
40 + (1/5 + 1/50) + (1/10 + 1/50 + 2/25 + 1/50 + 1/25)
= 40 + 11/50 + 13/50
= 1012/25.
```

The first parenthesis is historical reclassification of existing evidence.
The second is previously accepted new proof work. **This integration
contributes zero new proof and zero additional scientific awards.**

The required incomplete leaves retain their exact statuses:
B08.3.3 open, B08.3.5 open, B08.4 open, B08.5 partial. B08 remains
incomplete. No parent credit, duplicate supplier award or cross-route
addition has been introduced.

## Current-main preservation and implementation

The current task registry is byte-identical. Current main's route titles
and scopes, including both archived native routes and active Wilson core,
are unchanged. The full November research-priority object is unchanged.

The fractional-accounting coordination manager differs from the accepted
source only by current main's priority validation block, its complete
priority-rendering function and the call that inserts it before the dated
assessment section. These additions preserve the prior validation while
allowing the actual accepted fractional score to render.

The root README update accurately states map 1.5.0, 86 atomic gates,
40.48 and 10.52 remaining early-gate points. It explicitly distinguishes
integration of reviewed evidence from newly obtained results and retains
the historical assessed-main pin.

The workflow additions run the imported accounting checks and the
combined November-priority tests. The eight-test fractional suite had a
pre-existing failure on the exact source because two expected captions
predated its renderer. The builder's captured baseline reproduces that
failure. The candidate changes only those two caption strings; both
original amounts and all assertions remain. No scientific or accounting
condition is weakened. The four new priority tests use the live exact
score and atomic count, retain the archive labels, and reject malformed
priority metadata or a wrong assessment pin.

## Commands independently executed

All commands below exited zero in the final candidate:

```sh
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/manage.py check
python3 -I -B n1/milestones/test_current_supplier_scoring.py
python3 -I -B n1/milestones/test_tuning_refinement_scoring.py
python3 -I -B coordination/test_manage.py
python3 -I -B coordination/test_fractional_assessment.py
python3 -I -B coordination/test_priority_fractional_integration.py
```

The five test suites contain respectively 14, 7, 18, 8 and 4 test cases:
**51 passing cases**. The two validators are separate. Tests certify the
finite accounting and metadata properties they execute; they do not prove
physical ultraviolet or continuum estimates.

The reviewer also independently read and replayed the existing complete
positive-endpoint proof. Its two-group checker output matches the exact
8,025-byte published receipt with SHA-256
`e85ef9c3408d1004110f17394c07bc1c2ccc294a19162481b2078ae1e7b76c00`.
The separately tasked `/root/endpoint_review` supplies the detailed
scientific integration review. The heavy endpoint is only the existing
B08.3.4 supplier; the original critical cap and all remaining actual
tuning obligations remain mandatory.

## Publication condition and limits of acceptance

Publish this as a bounded current-main integration, preserving every main
tree entry outside the declared changes. Verify the published milestone
subtree against the immutable accepted subtree SHA above. Adding this
review and publication receipts is allowed; changing already bound code,
criteria, accounting bytes or existing candidate files requires an updated
review of those changes.

The research evidence remains labeled by its actual immutable open-PR
sources. Integrating its ledger does not merge the unrelated scientific
history of #239, reclassify open-PR evidence as main-only evidence, or
complete a new November construction gate. The narrow integration PR may
supersede #262's pending integration while retaining its source, reviews
and publication history.
