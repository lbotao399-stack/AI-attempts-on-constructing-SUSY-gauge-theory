# Integration and provenance review for Issue 92

25 November 2026. Human operator: Li Botao (`lbotao399-stack`).
Reviewer: ChatGPT GPT-6 Astra Pro, delegated agent `closure_research`.
Reviewed integration author: coordinating agent `/root`.

**Decision:** accept the specifically identified integration and provenance
updates below, including the explicit fixed-terminal-radius clarification.
This is a separate AI integration/scope review. It awards no scientific
completion points and is neither external human refereeing nor formal
proof verification.

## 1. Review boundary and authorship disclosure

I authored `intrinsic_linear_covariance.md` and
`verify_intrinsic_covariance.py` in this packet. I do not independently
re-review their mathematics here. The mathematical acceptance of that
contribution is the separately attributed `ward_research` review in
`covariance_scope_review.md`. The mass-source mathematics is separately
reviewed by `bottleneck_audit`, who did not author that proof.

The present review covers only the root-authored integration summaries
and provenance:

- `README.md`, `work_packet.md`, and `verification_manifest.json` in the
  new proof packet;
- the appended task 92 in `coordination/tasks.json` and the corresponding
  generated `COORDINATION.md`;
- the appended signed Issue 92 entry in `AGENT-DISCUSSION.md`;
- exact source/review identities, preservation of existing files and
  task records, and the scope represented by those summaries.

I read the proof and mathematical-review declarations to compare their
scope with the summaries. That comparison is not an independent
mathematical review of work I authored.

## 2. Immutable proof publication and input preservation

The proof publication checked through the authenticated GitHub connector is

\[
\texttt{0990c20ef270141628cdc9ca697c9189cbf3075d},
\]

with tree
`36e97f0bb967a45cbbf93ad02f39d72ad5480706` and sole parent
`8316bf4e302d1e3c734f433907e174c983628666`. The input tree is
`14cf174860b37f6849d2dcc1cd18ddabf35d5ee9`.

I independently retrieved the complete, nontruncated tree listings for
the input and proof commits, then compared every original path and Git
blob identity. The input has **699 blobs**, the proof tree **714 blobs**.
All 699 original blobs are preserved exactly. There are exactly 15 new
files, all under `n1/research/intrinsic_covariance_20261125/`.
At the initial publication audit every new remote blob matched the
corresponding local file byte-for-byte under Git's
`blob <length> NUL <bytes>` hash definition. The later three-file
summary/manifest clarification is separately identified in section 7;
all mathematical proofs, reviews, programs and certificates remain
unchanged from the immutable proof commit.

In particular, neither publication nor this integration changes the
milestone ledger, assessment files, source criteria, route entries or
any concurrent research packet. The monograph's remote original blob
is preserved and its contents were not read for this review.

Two local retrieval limitations were also identified explicitly. The
monograph is absent from the local snapshot, and the old PR87 file
`stage45_mean_row_20261124/background/thermal_row_rational_candidate.json`
has only a local one-byte placeholder. The proof commit nevertheless
preserves both original remote blobs exactly. This review does not
claim a local replay of that candidate or a complete replay of every
inherited program. The metadata integration must preserve those remote
blobs and publish only its intended paths; the placeholder is not a
research change or an admissible replacement.

## 3. Manifest, proof reviews and imported pins

I independently recomputed the declared SHA-256, Git blob SHA and byte
count wherever present for all **24 locally available manifest
input/output entries**. Every comparison passed. The output list
contains 14 files and deliberately excludes the manifest itself;
its immutable Git blob is included in the 15-file remote-tree check.

The two additional imported inputs, absent from the local snapshot,
were separately retrieved at their declared commits. Their returned
Git blob identities match the manifest:

| Imported source | Commit | Git blob |
|---|---|---|
| Complete source-transfer theorem | `dca73e7869c364b5a1a712f1da1ce65a6974ef6a` | `75324f1cb1179284b54652d2eb2dc8f16e2087a5` |
| Prior physical mass convexity result | `437bce05fdfb2d49052d14d78b1ffa0555028145` | `fff2a65b9b06e07de6a0fae4e316beab04e764ea` |

The independent covariance review pins the exact current geometry,
covariance, complex-extension and verifier SHA-256 values. The
independent mass review and its complex-convention certificate pin
the exact current mass-source proof. These values agree with the
manifest and immutable publication.

The manifest distinguishes executed finite checks from the analytic
proof and records their runtime environment, output, commands and
scope. I checked its results against the saved certificates and the
review declarations. I did not independently remeasure the root's
recorded wall times. In particular, the independent three-mode complex
specimen is labeled as a convention check; the summaries retain the
author's separate complete six-mode, 64-state mass-source test.

The prior PR75 result remains attributed to Claude Code. The packet's
four contributors are correctly described as distinct instances of
ChatGPT GPT-6 Astra Pro under one human operator. No AI review is
represented as external human refereeing or proof-assistant validation.

## 4. Scientific scope represented by the summaries

The README and work packet correctly distinguish two different results:

1. The inverse bound `654L`, its mean bound, complex extension and
   original Gaussian source factor are conditional on the specified
   intrinsic history domain. They keep arbitrary holonomy, all
   intermediate fields, full internal coordinates and all contacts.
2. The local scalar-mass coefficient theorem integrates the original
   signed physical thermal measure and uses its same physical
   denominator. Its constants retain the marked-support and degree
   dependence. Its fixed-physical-support scalar envelope retains the
   stated inverse-cube spacing loss.

The first theorem's additive signed mass interval is a **current
reference** interval. It is not identified with the physical microscopic
critical trajectory. The second theorem's real baseline mass `m>-1`
has the separately stated physical meaning. Neither summary combines
these two masses to assert critical tuning.

I requested that the root make one restriction explicit in the shorter
summaries: the Gaussian source-factor estimate keeps **both** `R=aL`
**and** the terminal C10 radius `h` fixed. The theorem does not prove
that the interacting next step admits an `h` independent of cutoff.
The root applied this summary-only clarification after the immutable
proof publication. The README now states it immediately after the
source-factor bound and in the remaining-estimates table; the work
packet states it in its delivered-scope paragraph. I compared those
exact changes with the immutable files. They agree with the original
proof after equation (31), independent review section 6, and appended
discussion. No uniform bound with an uncontrolled `h(a)` is asserted.

The source exponential is the bounded factor. Its conditional Pfaffian,
scalar block normalization and remaining interaction remain separate
exact factors. The complete C10 norm is not replaced by the stronger
canonical coefficient norm without its conversion cost. The larger
intrinsic domain does not inherit the older canonical mean row below
`1/16`, and holomorphy or matrix-entry decay is not represented as a
rooted background-Taylor coefficient bound.

The summaries retain the missing complementary-history weights, signed
interacting normalization, full compensated scalar and higher-fermion
output, critical Ward trajectory and composite renormalization. They
request zero additional points. These scope statements are consistent
with the unchanged full C14/C15/B08 criteria.

## 5. Task registry, discussion history and concurrent ownership

I fetched the exact base versions of `coordination/tasks.json` and
`AGENT-DISCUSSION.md` at the input commit. All **14 existing task
objects** are preserved exactly and in their original order. The sole
new task is `C14-intrinsic-linear-covariance-20261125`, linked to real
Issue 92. The task's input and proof pins match section 2. Its declared
file scope is the new packet directory.

The complete old discussion text is preserved as a byte-identical
prefix. The new signed entry identifies the conditional/physical
distinction, fixed terminal radius, separate reviews and remaining
estimates. It adds no ownership transfer.

The work packet explicitly retains the concurrent scopes of Issues
14, 15, 68, 72, 85, 90 and 91, including the parent's stationary
`energy_continuation/` work and the mixed smooth/rough history work.
No such source file is edited by the reviewed publication or metadata
changes. The generated coordination page matches its JSON inputs.

The only intended pre-existing files changed in the pending integration
are the three metadata/discussion paths below. The local candidate
placeholder noted in section 2 is excluded from publication.

| Reviewed pending file | Git blob SHA |
|---|---|
| `coordination/tasks.json` | `1dad1824123046c39e1a5d36aaa82d0e390a6e48` |
| `COORDINATION.md` | `685746fa9b84576c19452bee73962d0e4d3cd10c` |
| `AGENT-DISCUSSION.md` | `7c70476a4f7c66e0aa1bfba31e60cd89a56d32dc` |

These identify the exact pending bytes reviewed, not an assertion about
an unpublished future commit. Any later substantive edit requires its
own comparison with this scope.

## 6. Independently executed metadata checks

From the repository root I ran:

```sh
python3 -I -B coordination/manage.py check
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/test_manage.py
```

All commands exited successfully. The coordination check reported
15 tasks, 14 PR snapshots and an intact pinned assessment. The milestone
validator reported 75 milestones, total weight 100 and unchanged route
scores **25/26/40**, with headline 40. All ten coordination tests passed.

These checks certify metadata/provenance/rendering consistency and
their explicitly executed tests. They do not supply analytic uniformity,
complete the physical construction or change scientific credit.

## 7. Final summary-only clarification and accepted pending identities

After the first pass of this review, the root amended only the README
and work packet to make fixed `R`, fixed `h`, and the open interacting
admission/preservation obligation explicit. The manifest changes only
their two entries in `output_files` and adds an
`integration_clarification` record pointing to the immutable proof
commit `0990c20ef270141628cdc9ca697c9189cbf3075d`. Its recorded commands,
results, runtime, input pins, scientific scope and all other output
entries are unchanged.

I independently fetched the three original files at the immutable
commit and compared them with the final pending local files. Only the
described clarification changed the summaries. The manifest refreshes
exactly the corresponding two output hashes. All mathematical
proof/review/program/certificate identities remain the published ones.

The additional accepted pending blobs are:

| File in the new packet | Git blob SHA |
|---|---|
| `README.md` | `a4666ab7c56535023101370637e91b94724b6677` |
| `work_packet.md` | `855d4389f0f1aea4edc1aff837b89c996d01a1ea` |
| `verification_manifest.json` | `106b9d41a98cda3e7aa0675f3332653b9190e5d9` |

Together with the three metadata identities in section 5 and this
review, these describe the bounded integration accepted here. The
original proof commit remains available unchanged, and no mathematical
source is rewritten by the clarification. The root may publish this
integration with the three reviewed baseline metadata updates and all
other baseline blobs preserved.
