# Distinct integration and preservation review

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Implementation reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/endpoint_structure`. Aggregate implementation author: `/root`.

## Decision and separation of responsibilities

**The aggregate gate, workflow, input coverage and completed local replay
pass this implementation review.** All five programs reproduced their
frozen receipts byte for byte. The gate verified all 47 input bindings,
including all 30 distinct external source files, and the seven declared
exact calculation groups. The reviewed score remains

\[
\frac{1012}{25}+0=\frac{1012}{25}=40.48.
\]

This is an implementation review of root's integration. Its reviewer
authored the normalization and November mass components and therefore
does not provide their distinct mathematical acceptance here. That
acceptance was supplied by `/root/acceptance_new`, whose final receipt
binds 29 scientific or component-review artifacts and the final
mathematical review. The receipt keeps both physical-supplier flags
false. Neither the original negative numerator nor an admissible
critical or residual mass sequence is established by these checks.

## 1. Immutable research, assessment and instruction inputs

The research input is commit
`921a1441fc3c99e454e96e083ce8881ceb7313ac`, tree
`2b749e06ab4440e226a0f13a24f02ef1b66cdcc1`.
The canonical reviewed assessment is a separate immutable input at
`6628e24b45b30b59b79c3093d7aa6bb2efc15138`, tree
`0b10239dc041bf0c3000f9b438b7c9279823cdda`.
The separately observed scoring PR262 head is
`62730ff0206b84aa915a358827b7b88c0dc86755`.

The following distinction was checked explicitly:

| File | Preserved research-branch Git blob | Canonical assessment Git blob |
|---|---|---|
| `n1/milestones/ledger.json` | `907edb7ca9bf348b5ca547bb87503470527a657d` | `054ebaff99a26dfeb422657887209afeaa043915` |
| `n1/milestones/assessment.json` | `378c320d152b09b8a3c6e5e20277fe6c76e2510b` | `e253fdda1645619f74d8a6841bd0f99ff0d7bf1a` |

The local research ledger, assessment, manager and index generator
still have their exact research-input blobs. The canonical assessment
bytes were verified independently in the separate input root. The
aggregate reads that canonical input and checks map version `1.5.0`,
75 milestones, 86 atomic gates, score `1012/25`, and statuses
`B08.3.3: open`, `B08.3.4: complete`, `B08.3.5: open`.

The instruction input is commit
`c926bd73b20bfa10a629bcedb10db691760f4741`, with `AGENTS.md` blob
`f0c4b8a7dffe2c1e22826485cbed90a13ecad379` and
`NOVEMBER-CONSTRUCTION-PRIORITY.md` blob
`4d6946b3d96de4217519aa692a8e6e475e7cfddc`.
A later independent remote read found main commit
`319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46`, tree
`217b238dc02646ded367dde67f447b8aa513aa17`, whose parent is that
instruction commit. Both instruction blobs are unchanged. Its archive
and entry-point changes are separate main-branch work. This publication
continues the existing stacked research branch and must preserve that
branch's complete baseline; it does not import or reverse main's
archive changes.

## 2. Complete source coverage and workflow

The exact provenance distribution is:

| Input root | Immutable commit | Bound files |
|---|---|---:|
| Original research sources | Per-file immutable origins in the component registries; exact declared paths in the research root | 13 |
| Canonical assessment | `6628e24b45b30b59b79c3093d7aa6bb2efc15138` | 2 |
| Priority instructions | `c926bd73b20bfa10a629bcedb10db691760f4741` | 2 |
| `yang-mills-group/OpenAI-QCD-20261104` | `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` | 19 |
| `yang-mills-group/QCD` | `9b2971888b9d525431bdb398ae2cb3ac33bf28e5` | 2 |
| `yang-mills-group/OpenAI-chiral-20261115` | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | 7 |
| `yang-mills-group/chiral` | `d90e1031fbd7cd06372bf359678e60bb92065533` | 2 |
| Total | | 47 |

Each binding checks byte length, SHA-256 and Git blob identity. The
external registries contain 34 source appearances and 30 distinct
repository/commit/path bindings; duplicate appearances agree exactly.
The external full source bodies remain outside the publication packet.
The workflow obtains them through four immutable external checkouts.

An initial integration omission was found during review: checking only
the rows present in `input_provenance.json` would not detect an omitted
registry source. The author added `check_registry_coverage`. It now
requires the exact deduplicated union of all three external component
registries, the complete original-source union, and the exact assessment
and instruction path sets. Same-packet companion inputs are checked
against their declared bytes and also belong to the frozen packet
inventory. The corrected coverage check passed the independent replay.

The workflow's six independent input checkouts have exactly the
repositories, commits and sparse paths declared in the provenance.
Together with the research checkout this gives seven independent roots.
All checkout actions and the Python setup action use full commit pins;
checkout credentials are not persisted. Workflow permission is
`contents: read`. Python is declared as `3.12` and the algebra dependency
as `sympy==1.14.0`.

The research checkout and the expected-head argument use the same actual
pull-request-head expression. Hosted mode requires each input to be an
independent Git checkout, checks all six fixed input heads, requires the
actual research head, and rechecks those heads after execution. The
workflow also runs the branch's complete research-index check and
`git diff --exit-code`.

## 3. Independent aggregate replay

The reviewer ran the gate from the research snapshot with these input
roots:

```text
--assessment-input-root /workspace/scratch/616d032239bf/score-candidate
--priority-input-root /workspace/scratch/616d032239bf/priority-input
--external-inputs-root /workspace/scratch/616d032239bf/november-source-cache
```

These are authenticated API snapshots, so `--require-checkouts` was not
used. The resulting checkout fields are correctly `null`; this local
run is not represented as a hosted Git-head validation. The hosted
checkout requirements were reviewed in the implementation and workflow.

The pre-review manifest froze 39 packet files. The run passed all
manifest, review, canonical assessment and input checks and reproduced:

| Program | Exact calculation groups | Receipt equality |
|---|---:|---|
| `negative/verify_complete_mass_boundary_normalization.py` | 2 | Exact bytes |
| `source/verify_complete_source_active_kernel.py` | 2 | Exact bytes |
| `residual/verify_complete_signed_haar_contacts.py` | 1 | Exact bytes |
| `november/mass/verify_fixed_reference_mass_calibration.py` | 1 | Exact bytes |
| `november/current/verify_complete_majorana_axial_contacts.py` | 1 | Exact bytes |
| Total | 7 | All five passed |

The gate requires this exact program-to-receipt map and group counts.
It cannot silently accept a shorter program list. Each subprocess runs
with Python's `-I -B` options. Every result reports success and its
standard output equals the preexisting receipt. The gate then rechecks
all frozen files, all input bytes, the unchanged manifest bytes and all
available checkout heads. These final checks passed.

This review file is added after that replay. The final publication
manifest must therefore be regenerated to bind this file as its fortieth
frozen file and replayed by the publication owner. No manifest hash is
embedded in this self-included review. The manifest itself is excluded
from its file inventory, while its bytes are held fixed during every
gate run. No external Lean build, physical Haar integral evaluation or
proof of physical mass tuning is claimed.

## 4. Complete baseline reconstruction and publication boundary

The reviewer independently reconstructed every Git tree from the
untruncated research and canonical-assessment metadata. Each child name,
mode and blob/tree identifier was serialized with Git's directory-aware
ordering, and every resulting subtree hash was compared with its
declared value, including the root.

| Snapshot | Reconstructed tree objects, including root | Leaf entries | Milestone leaf entries |
|---|---:|---:|---:|
| Research input | 793 | 4821 | 424 |
| Canonical assessment input | 787 | 4766 | 425 |

Both reconstructed roots equal the immutable roots in section 1. The
research branch's manager blob remains
`5b326588756e9e55bf84574b1714de67e43c4e61`; its index generator remains
`70243668d5722edf9e7b4619456a37fcbf0571f8`.

The publication boundary is this new packet, its one new workflow, an
append to `AGENT-DISCUSSION.md`, and the regenerated `n1/research/INDEX.md`.
Every other baseline leaf, including all 424 milestone leaves and all
earlier scientific packets, must be preserved with the same path, mode
and object identifier. The final outgoing payload and remote tree are
subject to a separate complete-tree comparison after this review is
frozen; this note does not assert a future remote write or hosted result.

The index is generated with the unchanged research-branch generator and
layout. A later integration into current main must regenerate it against
main's archive layout. This publication does not overwrite that newer
layout with a stale whole-file merge.

## Reviewed implementation bytes

The following bindings were taken after the successful local replay.
They exclude this review and the manifest, preventing a self-referential
hash requirement.

| Path | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| `verify_packet.py` | 13444 | `824310ac65c4cec5948698e832dde55bce46ab3ecdd6973bc252a3775d290e8a` | `0ec7080c24d93ee9a8417e8dc20f834e232a57e9` |
| `input_provenance.json` | 21988 | `670b896c953ff0f2230260f2548aa7a977134fd1ef40c2c02a1c6b0db7f4d799` | `8dc773fdbf2f59cd65a067c34898305c00c791e0` |
| `README.md` | 7813 | `1e6060c668aba9f0a5dc0912a99f072a32a048e3dbb961c1614b0ea7eae2555e` | `3d10f6bc7f00bf80996d7819cb18839af615efb5` |
| `WORK_PACKET.md` | 8925 | `2377b727e25fc969a29b446d64fc6efea0f886e7f0a24679b66f680f8c81c84e` | `d9209abbeafa95fc141dffd9b727d6f1920ea9ba` |
| `reviews/final_acceptance_receipt.json` | 35102 | `95f701b70dcf3085fb59327c95ec07d2a96f53464905143e82e8df9325712e20` | `2aa7a50bf93d2f935b2189140299371758e5fe59` |
| `reviews/final_mathematical_and_acceptance_review.md` | 15032 | `54d1e12130d5979453bae1b848cff14387f9f9d5d28eec83e527e4d7649b4a63` | `b1ef3a2bfd07a23ca2c8a1d32a4d030da2a78d77` |
| `.github/workflows/b08-tuning-continuation-20261201.yml` | 5742 | `73d6f489b7c529ee20d8266adf19d37f0d883681777e9630cbc7d9c119690d5d` | `a660574fb01932019f4e2fe520396839dd1fdca2` |
