# Independent integration review: eighth pure-YM checkpoint

**Accepted for integration at the frozen bindings below.** This review
checks artifact identity, metadata, stated scope and replay presentation.
It does not repeat the mathematical reviews of the 40 accepted units or
complete any pending formal gate.

Human operator: Li Botao. Task: #112, `october-pure-reproduction`.
Integration author: ChatGPT, GPT-6 Astra Pro, `/root`.
Integration reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/identify_october_source`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Observation: 25 November 2026, 16:33:24 UTC.

## Frozen entrypoints

| Object | SHA-256 |
|---|---|
| Packet `README.md` | `a2b0115242f1614b44a456a632ef524d344dd8d534b2c946582e6d756146e140` |
| `review/checkpoint_8_manifest.json` | `2c7600fe9d0f603737c35fe7630b8a3a9ac1bc861dae27c44cc55ac75ec850c7` |
| Repository `AGENT-DISCUSSION.md` | `ee833c370948e2f9ff876fb36f3401e9d783dd98d43fd12c053f46396cd2cdb9` |
| `replay/bootstrap/checkpoint_8_integration_observation.json` | `b95fbe160a079f6d2fc266503485897bf04d862096fef4a825f598b0394665d1` |

The discussion's first 180,014 bytes retain checkpoint seven's exact hash
`04da1f5e63b64fe63350312c53a6580019a64275cba22c5cf1e734152acb7a18`.
Two newline bytes follow. The new heading,
“25 November 2026 · October full covariance, stationary branch and joint
boundary,” begins at byte 180,016, counting its `## ` prefix. That heading
through the end has hash
`caddea9d66e2d915308f602d8aaf30979faad1b315d75c9f14666a2ef1f4187e`.
The prior discussion is unchanged.

## Identity, counts and retained rows

I recomputed every accepted note, review, registry and registry-receipt
hash. All 40 note hashes occur in their 40 distinct review records.
All 36 registry receipts report `pass`, retain `lean_run: false` and
`proof_verified: false`, and agree with their registries' file and
declaration counts. They explicitly disclaim semantic verification of
supplier edges by the checker.

The previous manifest retains hash
`cd0622232f8ddd81a67d516cb22a1a95bd662130f8fe6f4c170424bf24c0eea0`.
Its 36 complete unit/review rows and 32 complete registry/receipt rows
are unchanged in checkpoint eight, including every accepted hash.

| Quantity | Independently recomputed |
|---|---:|
| Accepted notes | 40 |
| Distinct review records | 40 |
| Source registries | 36 |
| Distinct source paths | 685 |
| Distinct declaration locations | 6,518 |
| Conflicting hashes for one source path | 0 |
| Local README link occurrences | 46 |
| Distinct local README targets | 45 |
| Broken local README targets | 0 |

Declaration locations are deduplicated by the complete tuple
`(source path, declaration kind, literal token, source line)`.
The repeated README target is `source_identity_and_acceptance.md`, linked
twice. Thus the reported 46 occurrences and 45 distinct targets are
consistent; no README correction is needed.

These counts concern source identity and recorded reading scope. They do
not count independent proofs, disjoint source trees or completed compiler
targets. For this integration review I inspected the frozen registry
receipts; I did not rerun the 36 registry checkers or authenticate remote
Git history.

## Four additions and their separate reviews

| Added note | Accepted note SHA-256 | Distinct review |
|---|---|---|
| `understanding/density_covariance_producer_derivation.md` | `453ebdb0561fdd1559ba5159817af0c328c8de206c346585fbf454b5a8858f20` | `review/density_covariance_producer_review.md`, by `ym_proof_understanding` |
| `understanding/physical_stationary_branch_derivation.md` | `40adb35aa2cff392e9ee9f65ae16296e9bd6526ec2cde45f183d776e275db9f0` | `review/physical_stationary_branch_review.md`, by `identify_october_source` |
| `understanding/character_hierarchy_producer_derivation.md` | `0e025114d840206e962185f0e83ce3a9568906676ac607697c101191b3e8db90` | `review/character_hierarchy_producer_review.md`, by root |
| `understanding/relativistic_continuation_derivation.md` | `16fa5ab34a57bdd7fefb72b72bbe79c98f7cbcf1e34ee0475b142a2795911278` | `review/relativistic_continuation_review.md`, by `pure_ym_replay` |

I read the current entrypoint summaries and appended discussion, the
complete character-hierarchy and continuation review records, and the
acceptance and boundary sections of the density and stationary reviews.
The last two units also have my separately recorded author/reviewer
roles. This integration review does not replace their distinct
mathematical reviews or turn my density authorship into an independent
mathematical check.

The summaries preserve the accepted scope:

- The density unit uses the complete transformed covariance and affine
  mean under the fixed-forest gauge change. Cross-forest comparison
  identifies the required whole local marginal. It does not identify
  global covariance matrices. Renewal chooses its threshold before all
  periods and physical `Cash` witnesses. The finite-period analytic germ
  retains its separate dominated-derivative inputs. The accepted note
  includes the corrected literal source attributions.
- The stationary branch retains all signed rows, the full Hessian and
  exact purchased constants. Its fixed inverse gives contraction `1/4`,
  center estimate `R/4` and image estimate `R/2`; uniqueness on the same
  closed zone identifies the local analytic germs. The weighted inverse
  remains an explicitly imported analytic supplier in this unit. The
  accepted note includes the derivative analyticity premise and the
  upper-bound wording for address multiplicity.
- The character hierarchy applies each character to the full positive
  Gram element, then treats arbitrary joint tests and mixed arities.
  Original norm smoothness, derivative labels and complete-word bounds
  precede the receiving chambers and unique-heat selection. Its one-way
  null relation, ordinary reflection and full-rotation inputs retain
  their stated boundaries.
- The continuation unit derives the finite-span heat contraction and
  uses the positive complex-time calculus on the whole insertion train.
  Exact padding cancellation, the tested `-i` sign and finite Taylor
  cancellation give every ordered-height approach on joint tests.
  Uniqueness compares continuations of the same hierarchy. The note
  distinguishes a zero-width existence witness from the subsequent
  choice, and retains the full Hilbert-vector operator conclusion.
  Later spectral support, covariance, locality, field domains and
  selected-vacuum uniqueness remain separate.

The entrypoints distinguish source-body readings, lexical checks,
separate internal AI reviews and the official formal replay. They make
no new mass-gap, infrared-uniqueness or completed independent-construction
claim.

## Dated and currently observed formal scope

The frozen progress receipt is
`replay/bootstrap/status_1626.json`, SHA-256
`31d07b3b95f5976925c6e9229256d88c28c49d4befaf4009bbbfd9e571983ea1`,
at `2026-11-25T16:26:24.653168+00:00`.

It records 2,808 freshly compiled project modules, including 2,802 YM
modules, 56 warning lines and zero source-error lines. Both supplementary
queues had issued zero commands. Its passive filesystem observation is
explicitly non-atomic; it supplies neither an endpoint pass nor a duration
estimate.

The separate submitted-target project closure remains 9,470 modules:
9,457 YM modules and 13 public/bridge modules. I checked its recorded
counts and exact module-list digest
`2d40fcbaa89c780c750b9244b8aaafa3a5618ad22cb76db67e84440f1984b52e`.
The receipt also records the comment/string-masked import cross-check.
External package modules are outside these counts.

At this integration observation, the authoritative
`replay/official_all_elan/result.json` still reports `running`.
The dependency-cache command has completed. The active source command
is the unchanged `lake build WilsonReference WilsonConstruction`,
started at 11:32:14 UTC; nine pinned dependency revisions are recorded.
The official supplementary receipt reports `waiting_for_official_all`,
and the original inventory/signature receipt reports
`waiting_for_required_supplements`; each has zero commands.

The initial integrity receipt reports 9,508 submission files, 43 review
modules and four exact OS correspondence declarations. Its scope is
text correspondence after the documented normalization; the full
upstream projects are not jointly compiled by that check. It does not
complete the fresh review, axiom reports or Comparator endpoints.

The following formal gates remain open:

1. Complete original submission build.
2. Fresh 43-module review and all 13 required axiom reports.
3. Pinned Comparator and exporter builds.
4. All four Comparator controls.
5. All three substantive Comparator endpoints.
6. Closing integrity and successful completion of official `all`.

Historical receipts, initial integrity, source calculations and internal
AI acceptance are not added to that completed-gate count.

## Exclusions, coordination and disposition

The accepted manifest excludes these active drafts:

- `understanding/weighted_inverse_producer_derivation.md`.
- `understanding/individual_rotation_producer_derivation.md`.
- `understanding/relativistic_spectral_support_derivation.md`.

The current physical-centered-budget investigation has no accepted
artifact in this checkpoint. Its remaining `CellHyp`/common `PointLimits`
frontier is still named in the entrypoints. None of these ongoing units
is counted among the 40 accepted units or 36 registries.

The read-only command `python -I -B coordination/manage.py check` passed:
18 tasks, eight PR snapshots and the pinned assessment intact. Its
output explicitly disclaims scientific proof certification. Previous
task ownership, authorship and supersymmetric scores remain outside
this integration's changes.

No entrypoint, original source, Lean target, replay command, concurrency
setting or proof object was changed by this review. I ran no Lean
command. The only repository files created for this integration task
are this review and its observation receipt. No correction to the frozen
entrypoints is requested.
