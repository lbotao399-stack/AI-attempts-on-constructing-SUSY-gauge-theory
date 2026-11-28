# Immutable science-commit preservation review

**Accepted.** This distinct internal AI review binds the reviewed local packet to the immutable GitHub science commit. It awards no scientific credit and does not report branch movement or hosted validation.

## Observed immutable binding

- Repository: `lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory`.
- Independently fetched Git commit: `e06af0b4708af246e463acf8083d2d8bc79492e5`.
- Its tree: `50893195b9ced06c48a4d81765ef8744c682870f`.
- Its sole parent: `015c166ec2a7d4a21ef26e006ceed4727db381cb`.
- Input tree: `565cc585c266bc62f23b5adbe92d8d154b983987`.

The immutable commit object was fetched independently from [the GitHub Git commit endpoint](https://api.github.com/repos/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/git/commits/e06af0b4708af246e463acf8083d2d8bc79492e5). The complete candidate inventory was checked against that observed tree by reconstructing all 412 output Git tree objects. The input inventory was independently reconstructed as 403 Git tree objects. Thus the complete inventory, including unmaterialized input files, is bound to the observed immutable tree.

The first candidate binding contained only the commit identifier in `commit_object`. A review-local copy was supplemented with the independently fetched complete commit object before the frozen verifier was run. Neither the reviewed packet nor the verifier was changed.

## Complete preservation result

| Check | Exact result |
|---|---:|
| Input blobs | 2645 |
| Unchanged input blobs | 2644 |
| Changed input blobs | 1 |
| Deleted input blobs | 0 |
| New packet blobs | 41 |
| Output blobs | 2686 |
| Added or changed blob paths | 42 |
| Materialized input blobs checked locally | 915 |
| Input blobs checked through complete remote tree binding | 2645 |

All 41 new blobs lie within `n1/research/cliff40_20261126/15/b08_relative_transport_20261128/`; every new remote blob equals its reviewed local bytes. The only changed input blob is `AGENT-DISCUSSION.md`:

- Input: 345184 bytes, blob `63dbe7d78a393717db2c3f1100c5d73d9ebf9a75`.
- Output: 348608 bytes, blob `82d629e61df5348e1a189e8884925bc03a586fe5`.
- Exactly 3424 bytes were appended; the original 345184-byte prefix is unchanged.

The ledger, both assessment files, scoring definitions and criterion implementation remain byte-identical. The packet manifest's 21 core files and 11 imported source copies, representing 10 distinct input blobs, pass their exact hash and source-tree checks. The copied prepublication review artifacts are included among the 41 verified additions.

## Reporting and scope

The prior reporting review remains accepted at the submitted bytes. The packet reports 17 distinct scientific check groups, 760 author internal assertions, and 25 bookkeeping tests without counting replays or source hashes as additional scientific groups. The full physical integral at N=36 was not executed.

The actual-signal scale, admissible critical tuning, and the displayed K0=1 simultaneous limit remain open. The massive-current estimate relative to its reference scale does not establish an estimate relative to the actual common current signal. No new B08.3 leaf closes, no score or criterion changes, and the score remains exactly 2021/50 = 40.42 with zero additional award.

The frozen `verify_preservation.py` returned `passed_complete_remote_preservation`; its machine-readable result is `remote_preservation.json`. The accompanying `remote_preservation_receipt.json` pins the immutable commit, exact inventories and review artifacts. Hosted checks and branch movement must be recorded only after they are observed.

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/relative_tuning_45`. This is an internal AI preservation and reporting review, not an external human review or a formal proof-system certificate.
