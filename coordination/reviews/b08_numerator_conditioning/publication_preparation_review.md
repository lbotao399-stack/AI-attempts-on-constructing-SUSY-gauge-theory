# Independent publication preparation review

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/conditioning_research`. Input:
`30810e06fc34b9fec1fdde22d1fe6f96723cf292`, PR 166.
This is an internal AI implementation and scope review, not external
human refereeing or formal verification. The reviewer made no remote
writes and did not edit the author or publication scripts.

**Preparation verdict: the three reviewed scripts implement an
evidence-only publication with the intended preservation guards. No
scientific-status or score change is authorized or performed by them.**
Actual evidence/provenance commit verification is a separate final check;
this preparation report does not substitute a planned commit for an
observed output.

## 1. Ledger append and preservation

`append_reviewed_evidence.py` requires the verified science commit to have
exact input parent 30810e06fc34b9fec1fdde22d1fe6f96723cf292, verifies the
published manifest and every cited proof blob, and checks the starting
ledger has map 1.3.0 and 717 evidence objects. Its 16 manifest entries
have bounded scopes consistent with the frozen proofs. In particular,
the C14 attachments supply complete-source evidence without asserting
closure of C14 or its original required global statement.

The script preserves every existing evidence object as a prefix and
checks every original route record. More strongly, it reconstructs the
complete input ledger after removing only the declared append operations,
restoring the prior PR166 evidence row, and removing the single new B08
input note. Equality with the complete saved input protects all criteria,
weights, dependencies, route status records, and other metadata. The new
assessment-update record explicitly has zero rational deltas and no
completed route atoms. The assessment file itself is not edited.

The two entrypoint updates insert a bounded-continuation section before
the historical 40.32 section, retaining the earlier text. Their exact
numerator degrees/constants, calibration description, source comparison
cost, and no-40.35 statement agree with the proofs and scope decision.

## 2. Bounded publication plans

`prepare_publication.py` checks the exact assessment blob
`efe7d86769937538b82d1cd830a215503d104969`, reviewed state, map 1.3.0,
and rational Wilson score 1008/25 before every phase. It uses an actual
verified parent commit/tree, includes only changed blobs, and emits no
deletions. The science phase admits only new files in the declared
research directory. The evidence phase permits milestone/entrypoint
files; the provenance phase permits coordination/history files. Content
hash reuse is based on actual parent-tree blobs.

These path guards are intentionally wider than the final expected
changed-file set. The final actual-output review must therefore inspect
the complete tree difference, independently compare the ledger, and
verify that only intended rendered/provenance files changed. The plan
alone does not establish that a branch has moved or that publication
succeeded.

## 3. Coordination and provenance

`prepare_coordination.py` requires the actual input-to-science-to-evidence
parent chain, verifies current project/task blobs, and requires canonical
and coordination assessment bytes to be identical with the accepted
assessment hash. It updates the existing PR166 entry and milestone
source to actual already-created science/evidence commits. It explicitly
labels the evidence pin as preceding the later provenance commit, avoiding
a claim to know its own future commit hash.

The previous refresh and PR166 record are retained inside the new refresh;
all other PR records are compared for exact equality. The task file is
not written. Prior discussion remains and the new discussion is appended.
The new publication receipt and discussion correctly distinguish the
bounded-lattice-parameter theta conclusion from the unproved complete
fixed-physical-parameter Ward limit. Coordination rendering and validation
remain necessary before committing the provenance phase.

## 4. Packet README and scientific scope

The reviewed packet README correctly gives the original normalized
quotient, both independent integrations, the exact numerator and response
coefficients, the factorial calibration improvement, and the explicit
reflected-mass normalization cost. It preserves the original fields,
source coefficients, kernel saturation, clovers, spinors and thermal
signs. It explains both the narrow uniform mass tube and its incompatibility
with the stated visible odd-weight hypothesis on the prescribed running
family.

The README explicitly retains xi_cell = a^(-1/2) xi_phys, so the linear
source coefficient has no positive spacing gain. It does not claim a
vanishing complete Ward norm at fixed physical supersymmetry parameter.
The 113 declared checks equal 36 + 20 + 57, with finite-verifier and
internal-AI-review limits stated. The reported coordinating replay is
supported by its manifest and unchanged-author-file receipt. No new
complete gate, native transfer, general-theta score, or interacting
trajectory is asserted.

## 5. Independent observations during preparation

I checked Python syntax for all three scripts without executing their
mutations. I independently fetched the actual science commit and both
complete recursive remote trees. Commit
`f8a66b7bac4860f046683220c4a23f2fb3bf5db2` has the specified input parent
and tree `05f9e69261c0415dd00fca32d8e256860668513a`. The recursive responses
were untruncated: all 1,896 prior blobs remain byte-identical, and exactly
50 new files appear under the declared science prefix, for 1,946 blobs.
Every new remote blob matches the corresponding frozen local packet byte
content. The original assessment remains unchanged in this science tree.

Final actual-output review will separately bind the evidence commit and
its five intended changes, the 717-to-733 evidence append, all preserved
route/criterion data, and the coordination preparation. These checks
concern publication integrity, not a new scientific completion claim.

## Reviewed preparation bytes

| File | SHA-256 |
|---|---|
| `append_reviewed_evidence.py` | `e5c8d9dc4fd8877efda5103e16f8b6160873d3824ee607bc0e38f98f37b1c420` |
| `prepare_publication.py` | `eae7040fd032ba5285479a626904608a2e715637af8c0fe9dc0055839efa079c` |
| `prepare_coordination.py` | `66505dedfebf86a6cbeddb57316773d655ee0e3ccbf627e668f204d5dec8d64f` |
| `b08-next40p35/README.md` | `f9c966fc73fabfc2dce99598075dd2d7507cb3743a1fe405a5d0ad5d353e13b2` |
