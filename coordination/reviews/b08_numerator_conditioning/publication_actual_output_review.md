# Independent actual-output publication audit

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/conditioning_research`. This is an internal AI publication-integrity
review, not external human refereeing or formal verification.

**Verdict: accept the actual immutable science and evidence outputs for
the stated evidence-only publication. No concrete preservation or
scientific-scope defect remains in the outputs inspected.** The reviewer
made no remote writes and did not edit the authors' files or publication
scripts.

## 1. Actual commit and tree objects

The reviewer independently fetched the Git commit objects and complete
recursive remote trees, rather than treating a local publication plan as
an observed output. Every tree response was untruncated.

| Stage | Actual commit | Actual tree | Parent |
|---|---|---|---|
| Input | `30810e06fc34b9fec1fdde22d1fe6f96723cf292` | `f20dee24f83be74055074874c648d41c072621b6` | prior accepted provenance |
| Science | `f8a66b7bac4860f046683220c4a23f2fb3bf5db2` | `05f9e69261c0415dd00fca32d8e256860668513a` | `30810e06fc34b9fec1fdde22d1fe6f96723cf292` |
| Evidence | `7fd92afcab8636190846287b24fc88d8d291c4bd` | `4543fecc29fe304a64ec862ea65dc26be3b8c5f9` | `f8a66b7bac4860f046683220c4a23f2fb3bf5db2` |

The science tree has 1,946 blobs: all 1,896 input blobs remain
byte-identical, with exactly 50 new files under
`n1/research/cliff40_20261126/15/b08_numerator_conditioning/`.
Every new remote blob matches its frozen local packet file.

The evidence tree also has 1,946 blobs. Exactly the following five blobs
change from the science tree; all other 1,941 blobs remain identical,
including the complete 50-file scientific packet.

| Changed path | Actual Git blob |
|---|---|
| `README.md` | `f04efaace8fb0c578b29697fef9cb991a055ed32` |
| `n1/README.md` | `2c7926c0f0f9ae4d9b030c0b13c38812e85a2b46` |
| `n1/milestones/README.md` | `a3e68fbadc454e1dcb964d8a54e8d18ed1b67c58` |
| `n1/milestones/catalog.md` | `d28f0b53f609fb8c55e5a8645f6cc3a3888601b6` |
| `n1/milestones/ledger.json` | `0e5d519b107fc38cfa2737c1d87789f9413c4c0f` |

There are no added or removed paths in the evidence stage. Each changed
remote blob was matched to the local file used in this review.

## 2. Complete ledger preservation

I independently reconstructed the input ledger from the actual new
ledger by reversing only the declared append operations and restoring
the saved previous PR166 evidence row. The reconstructed object equals
the complete input ledger exactly.

The checked changes are:

- All 717 original global evidence objects remain unchanged and in their
  original order. Exactly 16 new bounded references are appended, giving
  733 unique evidence objects.
- Every new reference points to an actual blob in the verified science
  commit, with the correct hash, repository path, original proof scope,
  and PR166 provenance.
- All 84 ledger records, including nested credit parts, retain their
  original complete route objects: 252 route records are unchanged.
- Every record's existing evidence list is preserved. The new
  attachments match the frozen evidence manifest exactly.
- The only additional original-B08 prose is one appended input note.
  The previous assessment-update history and every other PR evidence
  branch remain unchanged.
- The new update declares zero rational route deltas, zero
  accounting-only deltas, and no completed route atoms.

Exact reconstruction also verifies preservation of every criterion,
weight, dependency, route status, map field, and other original ledger
field. In particular B08.2.2.2 and B08.3–B08.5 have no status change.
The C14 attachments are bounded source evidence, not a C14 closure.

## 3. Exact accepted assessment and entrypoint history

Both the canonical and coordination assessment files retain Git blob

`efe7d86769937538b82d1cd830a215503d104969`.

Their bytes are identical. They still specify map 1.3.0, reviewed state,
75 original milestones, 81 atomic gates, total weight 100, Wilson
1008/25 = 40.32, and native scores 25 and 26. General theta remains
unassessed. No new score is created by the evidence append.

For each of the root and N=1 entrypoints, removing only the newly inserted
continuation section reconstructs the entire previous file exactly.
The historical 40.32 material and every other previous passage remain.
The new section correctly describes highest mass coefficients rather
than physical endpoint signs, keeps the original determinant and source
normalizations, and states that 40.35 is not established.

The packet README and separately reviewed scope report retain the actual
critical-domain gap and the physical supersymmetry-parameter conversion.
In particular the bounded-lattice-test theta statement is not promoted
to a vanishing complete Ward norm at fixed physical parameter.

## 4. Actual validation executed for this audit

After matching its files to the actual remote evidence blobs, I ran

```sh
python3 -I -B n1/milestones/manage.py check
```

The command exited zero and reported valid metadata, 75 milestones,
81 atomic gates, total weight 100, reviewed state, and route scores
25, 26, and 40.32. The exact command and complete output are retained
in the adjacent snapshot.

No additional mathematical replay was needed for this publication
audit. The 113 scientific finite checks and distinct analytic reviews
remain those already frozen in the science packet. Their validation
scope is unchanged.

## 5. Publication boundary

The three preparation scripts and packet README were separately reviewed
in `publication_preparation_review.md`. They use actual verified parent
objects, preserve the exact assessment, retain prior coordination
history and task ownership, and prepare a separate provenance phase.

This audit binds the actual science and evidence commit objects listed
above. The subsequent provenance commit and branch fast-forward are
coordinator operations; this report does not claim that a future commit
or a branch update has already occurred. No scientific amendment or
additional approval is required by the findings of this audit.
