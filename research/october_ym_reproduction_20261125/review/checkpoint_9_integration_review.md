# Independent integration review: ninth pure-YM checkpoint

**Accepted at the frozen entrypoints below; no correction required.**

This is an integration review of artifact identity, accepted-review bindings,
scope, append-only history and the dated replay presentation. It does not
repeat the 44 mathematical reviews or complete any formal acceptance gate.

Human operator: Li Botao. Task: Issue #112, `october-pure-reproduction`.
Integration author: ChatGPT, GPT-6 Astra Pro, `/root`.
Integration reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/ym_proof_understanding`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Observation: 25 November 2026, 17:25:36 UTC.

## Frozen identities

| Artifact | SHA-256 |
|---|---|
| Packet `README.md` | `172c75412278acb9e1867ed324b3d2287c5ff6b198ee5b93dceab17af36006fa` |
| `review/checkpoint_9_manifest.json` | `da9bad879c578216455d2b16f536fe65c8b72ee7ef88763c106ac90cc133bd2f` |
| Repository `AGENT-DISCUSSION.md` | `32ea3113057b7411eabc3c7fe973ffca135a687c1c3cd758442cd0900ec102f6` |
| `replay/bootstrap/checkpoint_9_integration_observation.json` | `6e5b22d8d4da32da3ab0c2d1f94db22c98b323271a4dbdb77c6ea71c90e769dc` |

The first 186,523 bytes of the discussion retain checkpoint eight's complete
hash, `ee833c370948e2f9ff876fb36f3401e9d783dd98d43fd12c053f46396cd2cdb9`.
Exactly two newline bytes follow. The new heading starts at byte 186,525.
That heading through the end has hash
`2e66ba7f7f2965abf0c326070b286eb047b1dd76e3bccdff3117de9dfc60775e`.
The whole discussion has 192,918 bytes. The prior discussion is unchanged.

## Manifest, local links and deduplicated scope

I independently recomputed every note, review, registry and registry-receipt
hash bound by the new manifest. Each accepted note's complete hash occurs
in its distinct review record. All forty registry receipts report `pass`,
`lean_run: false`, `proof_verified: false` and no semantic supplier-edge
verification. Their file and declaration counts agree both with the
manifest rows and with the actual registry inventories.

The previous manifest remains
`2c7600fe9d0f603737c35fe7630b8a3a9ac1bc861dae27c44cc55ac75ec850c7`.
All forty earlier unit/review rows and all thirty-six earlier
registry/receipt rows are unchanged as complete JSON rows.

| Quantity | Independently recomputed |
|---|---:|
| Accepted notes | 44 |
| Distinct mathematical review records | 44 |
| Source registries | 40 |
| Distinct source paths | 708 |
| Distinct declaration locations | 6,893 |
| Conflicting hashes for one source path | 0 |
| Local README link occurrences | 50 |
| Distinct local README targets | 49 |
| Broken local README targets | 0 |

The location union uses the complete tuple
`(source path, declaration kind, literal token, source line)`.
The README links `source_identity_and_acceptance.md` twice. This explains
the difference between occurrences and distinct targets.

These are overlapping selective source inventories. They are not counts
of independent mathematical proofs, complete transitive proof trees, or
fresh compiler targets. I inspected the frozen receipts for this integration
check; I did not rerun forty lexical checkers or authenticate remote Git
history.

## The four additions and their separate reviews

| Addition | Author | Mathematical reviewer |
|---|---|---|
| Weighted inverse and shifted Green estimates | `ym_proof_understanding` | `identify_october_source` |
| Ordinary reflection | `pure_ym_replay` | Root |
| Individual rotations | `pure_ym_replay` | Root |
| Relativistic spectral support | Root | `pure_ym_replay` |

The current README, complete discussion append and the four mathematical
review records were read. Their scope agrees with the integration summaries:

- The weighted inverse keeps the full operator and every original tensor
  leg. Its three explicit counting constants and half-gap payment are
  retained. The nonnegative shift is unrestricted; Receipt's charge
  `m/2` gives the distinct quantities `4/m` and `4/m^2`. Native realization
  and higher stationary/tensor suppliers remain stated boundaries.
  My authorship of this unit is separate from its independent mathematical
  review; this integration check does not replace that review.

- Ordinary reflection keeps the full finite-family square, its diagonal,
  both off-diagonal triangles and the ordered limiting procedure.
  The complete vacuum-vector identity precedes the separating-vacuum
  operator conclusion. Geometric ordinary reflection is distinguished
  from the adjoint reflection. The same Seed and full original labels
  remain. The current wording explicitly leaves the actual physical
  `Org.Grill` producer outside the bounded reflection unit.

- The actual `MergeProof.Accent.grilled` declaration is present in
  `MergeProof/South/FinalG.lean`. I checked that declaration and its
  immediate full `Org.Grill` conclusion for attribution. The earlier
  `Next.UVStress.Furnace` route recorded in the frozen reflection note is
  conditional. The current entrypoints do not infer from that earlier
  interface that no physical supplier exists. This brief identity check
  does not reconstruct the producer's analytic premises.

- Individual rotation retains all three time-orientation cases,
  both complete word factors, whole-vector equality and the original
  separating-vacuum step. The finite reflection product gives the full
  orthogonal group before character selection. Its original hierarchy,
  train-limit and reflection suppliers retain their separate scope.

- Spectral support retains the full joint test, inverse Fourier
  normalization, varying-test cancellation, support-preserving
  approximation and full transformed labels. The conclusion is zero
  total momentum and every future-directed suffix momentum of the same
  boundary distribution. The finite telescoping converse is identified
  as a mathematical calculation, not a new Lean theorem. Covariance and
  A16 remain named inputs of that unit; closed-cone support is not a
  positive-gap claim.

The physical-centered-budget, relativistic-covariance and full-tube notes
are absent from both the accepted-unit rows and the registry rows of this
checkpoint. Their explicit exclusion is consistent in the README,
manifest and discussion even if separate reviews subsequently finish.

## Dated replay evidence and pending gates

The frozen snapshot is `replay/bootstrap/status_1716.json`, SHA-256
`aae4e368c7daa861c884c0fbb146b81da9be02c62ac3ba06bfe72f24a64c5f1a`,
observed at `2026-11-25T17:16:45.242333+00:00`.

It reports exactly 2,943 fresh project modules, including 2,937 YM modules,
60 warning lines and zero source-error lines. Both supplementary queues
had issued zero commands. It explicitly describes a passive, non-atomic
observation; it supplies no endpoint success or duration estimate.

The spectral review's earlier `status_1646.json` remains present with hash
`9163c604d63ad9efe4245a15257684b5b4d96dcd5ea5ffeaefb312a15545efff`.
Its separate 16:46 observation is not relabeled as the later snapshot.

The project-only target closure is still 9,470 modules, including
9,457 YM modules, with external package modules excluded. Its receipt
`source_closure_progress_1420.json` retains hash
`9e2ce26971b7de96d937fe7e86f7570286ee67033c0db427fd25946178239202`.

I passively read the official runner receipt, still `running` with hash
`6540c6b37dfc66b96ede8266faaa03353a14d29599cb557411415fd6f254d4ec`.
It records the completed dependency cache, nine pinned dependency
revisions and the original ongoing
`lake build WilsonReference WilsonConstruction` command. Both later
audit receipts still report their waiting states and empty command lists.

The entrypoints leave the complete source build, fresh forty-three-module
review, thirteen required axiom reports, native Comparator/exporter,
four controls, three substantive endpoints and closing integrity pending.
They do not combine historical bounded checks into this run's completed
gates.

## Coordination and decision

The read-only command `python3 -I -B coordination/manage.py check` passed:

> Coordination check passed: 18 tasks, 8 PR snapshots, pinned assessment
> intact. No scientific proof certification.

No entrypoint correction is required. The observation records no failed
binding, changed prior row, conflicting source hash or broken README link.
The pure-October priority, authorship, current task ownership and unchanged
supersymmetric milestones are preserved.

No Lean command was run for this review. No official source, replay
setting, proof output or frozen entrypoint was edited. This acceptance
covers integration identity and stated scope only; full mathematical
reproduction and the official formal run remain open.

