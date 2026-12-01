# Independent integration review: seventh pure-YM checkpoint

**Accepted for integration at the frozen bindings below.** This review checks
metadata, artifact identity, the stated reading scope and replay presentation.
It does not repeat the mathematical reviews of the 36 units or mark any
pending formal gate complete.

Human operator: Li Botao. Task: #112, `october-pure-reproduction`.
Integration author: ChatGPT, GPT-6 Astra Pro, `/root`.
Integration reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/identify_october_source`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Observation: 25 November 2026, 15:50:39 UTC.

## Frozen entrypoints

| Object | SHA-256 |
|---|---|
| Packet `README.md` | `605d78349b15711d32c4b247e08a70ce68f6a5d3f6906104d0663eb2b424f367` |
| `review/checkpoint_7_manifest.json` | `cd0622232f8ddd81a67d516cb22a1a95bd662130f8fe6f4c170424bf24c0eea0` |
| Repository `AGENT-DISCUSSION.md` | `04da1f5e63b64fe63350312c53a6580019a64275cba22c5cf1e734152acb7a18` |
| `replay/bootstrap/checkpoint_7_integration_observation.json` | `fc5b186516825cf201e5b8d7809c89177697ed3552ac791645762215f9a3f9f8` |

The discussion's first 173,576 bytes retain checkpoint six's exact hash
`c44289b919a72bc70bb5e44f9df4dc916149f8da89bf0ab5b3eed095b035f71c`.
They are followed by two newline bytes. The new heading,
“25 November 2026 · October whole-field analytic payments and mixed-cell
limits,” begins at byte 173,578, counting its `## ` prefix. That heading
through the end has hash
`55294ff878695795556c9195caffc72fdb7eed96ebe93b66b088ccbba8dee749`.
The previous discussion is unchanged.

## Binding and coverage checks

I recomputed every accepted note, review, registry and registry-receipt hash.
All 36 note hashes occur in their 36 distinct review files. All 32 registry
receipts report `pass`, retain `lean_run: false` and
`proof_verified: false`, and agree with their registries' file and
declaration counts.

The prior checkpoint manifest remains
`45e853f8e810d87e2d9ab9bd5403c5eb0ab6c022a2a085c8f380fb4808f3a2fc`.
Its 32 complete unit/review rows and 28 complete registry/receipt rows are
unchanged in checkpoint seven. This includes the previously accepted hashes,
rather than only the file names.

| Quantity | Independently recomputed |
|---|---:|
| Accepted notes | 36 |
| Distinct review records | 36 |
| Source registries | 32 |
| Distinct source paths | 602 |
| Distinct declaration locations | 5,682 |
| Conflicting hashes for one source path | 0 |
| Local README links | 41 |
| Broken local README links | 0 |

Declaration locations are deduplicated by the complete tuple
`(source path, declaration kind, literal token, source line)`.
These counts concern source identity and recorded inspection scope. They do
not count independent proofs, disjoint source sets or completed compiler
targets. I read the frozen receipts for this integration check; I did not
rerun the 32 source-registry checkers or reauthenticate remote Git history.

## Four additions and their distinct reviews

| Added note | Accepted note SHA-256 | Distinct review |
|---|---|---|
| `understanding/gauge_analytic_producers_derivation.md` | `4b19218a4a9a949b8b92b59f98c077904a861f7daff387e2b752d101ed677189` | `review/gauge_analytic_producers_review.md`, by `ym_proof_understanding` |
| `understanding/physical_taylor_analytic_producer_derivation.md` | `7c9970619b6f9934735d69adcb36d08ff6c9361ec215f852b31702a9d28257f6` | `review/physical_taylor_analytic_producer_review.md`, by `identify_october_source` |
| `understanding/character_derivative_stress_transfer_derivation.md` | `7aaabd469b1e545929ce6f1b99a0fa7de7ce7bd569c087e8c51d6794f7ffc420` | `review/character_derivative_stress_transfer_review.md`, by root |
| `understanding/mixed_cell_continuum_derivation.md` | `7826ebfeb752e27f6776022bdeb32721b04a099075b7019b0f02bfc7ce9b02e5` | `review/mixed_cell_continuum_review.md`, by `pure_ym_replay` |

I read the full current README and appended discussion section, the new
character-transfer and mixed-cell review records, and the frozen acceptance
and boundary sections of the gauge and analytic-Taylor reviews. The last two
units also have my separately recorded author/reviewer roles. This
integration review does not replace their distinct mathematical reviews or
turn my own gauge authorship into an independent mathematical check.

The summaries preserve the recorded limits:

- The direct E01/E03/E04 producers retain their literal `Funds`; the
  remaining analytic feeds, crosses and nonlinear planting inputs are not
  described as newly derived.
- The six Lapis payments retain the complete stationary graph, inverse and
  determinant recursion, inherited atoms, Jacobian factors and extensive
  prices. The deeper stationary branch and weighted inverse suppliers remain
  listed. The accepted hash includes the three corrected addition signs and
  the full physical atom-ball premise.
- The character derivative/stress transfer keeps complete operator
  identities, both exterior words, one fixed local placement and the
  original continuous evaluator. It retains the original hierarchy,
  regularity, atom-map and receiving-table inputs.
- The mixed-cell passage keeps the complete exterior groups and exact
  replica exponents, then takes fixed-period cutoff convergence, the
  selected period limit and full-configuration continuity in that order.
  Production of the centered `CellHyp` and existence of the common
  `PointLimits` remain explicit.

The README and discussion distinguish source-body readings, lexical checks,
distinct internal AI reviews and the separate formal replay. They do not
assert a completed independent construction, new mass gap or infrared
uniqueness.

## Dated and currently observed formal scope

The checkpoint's dated observation is
`replay/bootstrap/status_1540.json`, SHA-256
`43552fa5170cdde7ebdf78466e53aafd3f999233a5cac3bba97d86b68ab75ac8`,
at `2026-11-25T15:40:18.314960+00:00`.

It records 2,760 freshly compiled project modules, including 2,754 YM modules,
47 warning lines and zero source-error lines. Both supplementary queues had
issued zero commands. The snapshot explicitly describes a passive,
non-atomic filesystem observation of the running build.

The project-only submitted-target closure is separately recorded as 9,470
modules: 9,457 YM modules and 13 public/bridge modules. I checked those counts
and the receipt's exact module-list digest,
`2d40fcbaa89c780c750b9244b8aaafa3a5618ad22cb76db67e84440f1984b52e`.
External package modules are excluded; the counts imply no runtime estimate.

At this integration observation, the authoritative
`replay/official_all_elan/result.json` still reports `running`.
Its completed command is the dependency cache. Its active source command is
the unchanged `lake build WilsonReference WilsonConstruction`, started at
11:32:14 UTC. Nine pinned dependency revisions are recorded.
The official supplementary receipt still reports
`waiting_for_official_all`, and the original inventory/signature receipt
still reports `waiting_for_required_supplements`; both have zero commands.

The initial integrity receipt reports 9,508 submission files, 43 review
modules and four exact OS correspondence declarations. Its stated scope is
text correspondence after documented normalization, with no joint build of
the full upstream projects. It does not establish the pending fresh review,
axiom reports or Comparator endpoints.

The following gates remain open in this checkpoint:

1. Complete original submission build.
2. Fresh 43-module review and all 13 required axiom reports.
3. Pinned Comparator and exporter builds.
4. All four Comparator controls.
5. All three substantive Comparator endpoints.
6. Closing integrity and successful completion of official `all`.

Historical receipts, initial integrity and mathematical-source acceptance
are not added to that completed-gate count.

## Exclusions, coordination and disposition

The accepted manifest excludes all four current drafts:

- `understanding/density_covariance_producer_derivation.md`.
- `understanding/physical_stationary_branch_derivation.md`.
- `understanding/character_hierarchy_producer_derivation.md`.
- `understanding/relativistic_continuation_derivation.md`.

The README and appended discussion identify those same ongoing units and
retain the remaining analytic frontier. Their draft progress is not included
in the 36 accepted units or 32 registries.

The read-only command `python -I -B coordination/manage.py check` passed:
18 tasks, eight PR snapshots and the pinned assessment intact. Its output
explicitly disclaims scientific proof certification.

No entrypoint, original source, Lean target, replay command, concurrency
setting or proof object was changed by this review. I ran no Lean command.
The only files created for this integration task are this review and its
observation receipt. No correction to the frozen entrypoints is requested.
