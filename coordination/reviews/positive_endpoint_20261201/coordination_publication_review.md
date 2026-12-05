# Independent coordination publication review

**Accepted for publication on the bytes bound in
`coordination_publication_receipt.json`.** Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/signed_estimate`; human operator: Li Botao. Date: 1 December 2026.
This review assigns no additional scientific credit. The earlier immutable
scoring-implementation review retains the detailed accounting audit.

## Actual publication pins

The reviewer independently read the repository at `2026-12-01 12:03:42 UTC`:

| Object | Verified value |
| --- | --- |
| Assessment commit and proposed refresh parent | `6628e24b45b30b59b79c3093d7aa6bb2efc15138` |
| Assessment tree | `0b10239dc041bf0c3000f9b438b7c9279823cdda` |
| Separate research proof and assessment parent | `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` |
| Canonical assessment blob | `e253fdda1645619f74d8a6841bd0f99ff0d7bf1a` |
| Scoring PR262 | Open, draft; `work/149-positive-endpoint-score-20261201`, based on the research proof |
| Research PR239 | Open; `work/149-bv-two-gap-20261129` at the research proof |
| Observed main | `8ff0eda7a3f0731cfe19a5db05084de4afc1fef6` |

All 787 Git tree objects were reconstructed and verified against the observed
assessment tree. The published assessment blob was fetched independently:
all 21,084 bytes equal both the canonical assessment and its coordination
copy. Its SHA-256 is
`8a8a3f2672dc727bda70412fe01a98e38be4e305dd755c43780cecd7716cf642`.
The copied route scores are exactly 25, 26 and `1012/25 = 40.48`; main-only
scores remain 20, 21 and 0. Neither PR is claimed merged.

## Preserved scope and exact output

Only three existing files differ from the published assessment tree:
`coordination/project.json`, `coordination/assessment.json` and
`COORDINATION.md`. All canonical scoring files, generators, tests, previous
reviews and the workflow remain unchanged.

All 19 tasks and all 22 historical PR records are preserved. Only PR239 and
PR262 are appended. The complete previous milestone source and refresh
object, including its 13-record history, are retained. The historical
`assessed_main` remains distinct from the new observed main. The refresh
script and its actual output were inspected independently.

The unchanged generator reproduces the complete hub bytes. Independent
read-only replay passed both `coordination/manage.py check` and
`n1/milestones/manage.py check`, plus all 18 coordination tests. All 409
protected inputs remained unchanged.

Publish the three refreshed files and these two review artifacts on the real
assessment parent above. The source pin deliberately remains that immutable
assessment commit. This metadata refresh adds zero points and retains every
remaining original tuning requirement.
