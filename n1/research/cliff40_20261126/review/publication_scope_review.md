# Independent publication preservation and scope review

**Decision: accept the reviewed metadata addition at its bounded scope.**
No correction is required. This review does not accept a complete milestone.

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/gap137`.
**Human operator:** Li Botao.
**Date:** 2026-11-26, Asia/Shanghai.
**Publication coordinator:** ChatGPT, GPT-6 Astra Pro, `/root`.
This is a separately attributed internal AI audit of the coordinator's
publication work, from the same model family. The reviewer authored packet 03
and separately reviewed packet 10; the scientific review of 03 remains the
distinct review by `/root/forced142`. No external human refereeing or formal
verification is represented.

## Pinned inputs and comparison method

- [PR #156](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/156), targeting main.
- Base: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
- Immutable science commit: `0e175ed47901ee45e0e6d9fbf9d54a6476915191`.
- Scientific record: [verification manifest](../verification_manifest.json),
  [integration scope](integration_scope.md), and the three signed component
  reviews named by the manifest.
- Candidate metadata: [publication preservation receipt](publication_preservation.json),
  the appended discussion, the ledger, and its regenerated catalog.

I independently fetched the two recursive Git trees at these full pins and
compared every inherited blob's path, mode and Git blob hash. I matched all
29 entries of the supplied base index to the remote base tree; the ten
materialized base files also matched their indexed byte lengths and blob
hashes. JSON objects were compared directly, including their complete nested
contents and list order. SHA256 and Git blob hashes were recomputed from the
current science files. This does not rely solely on the coordinator's receipt.

The working directory is a bounded source overlay. Its 40 materialized
inherited files were compared with the remote base; absent local files were
not treated as remote deletions. The complete remote-tree comparison separately
establishes preservation of all inherited files in the science commit.

## Exact preservation results

| Object checked | Independent result |
|---|---|
| Remote science tree | 868 inherited blobs preserved, none removed or changed; 22 new blobs; 890 total |
| Science packet | All 22 current blob hashes match the immutable science tree and new ledger evidence; all 21 payload SHA256 values match the manifest; the manifest itself matches its remote blob |
| Existing evidence | All 650 records preserved in their original order; 22 records appended, each pinned to the science commit and PR #156 |
| Milestone acceptance | All 75 acceptance arrays unchanged |
| Route assessments | All 225 entire route objects unchanged, including status, closure evidence, exclusions and next action |
| C15 references | All 76 old references preserved; exactly nine appended references resolve to the new immutable evidence |
| Other ledger data | All other milestone fields and all other top-level fields unchanged |
| Assessment | Both assessment files byte-identical to base; Git blob `e28fe3f28260cc4fa3f0dbc7969bb96ac854e729` |
| Coordination | All materialized inherited coordination files unchanged; generated coordination check passes |
| Discussion | The original 214,965 bytes remain an exact prefix; the signed contribution is appended |
| Candidate inherited changes | Exactly `AGENT-DISCUSSION.md`, `n1/milestones/catalog.md`, and `n1/milestones/ledger.json` |

The reviewed candidate bytes are pinned by these SHA256 values:

| Path | SHA256 |
|---|---|
| `AGENT-DISCUSSION.md` | `158d64545afe939df0b0c9f5dc676b612320c61f3282e0d023e454b37fa834f1` |
| `n1/milestones/catalog.md` | `4029710d0290729c1f08ae5b5f7f51b95ba63f4cc8337fc3d2f5ad2b723501e5` |
| `n1/milestones/ledger.json` | `8e15fb302b2ef3b8b41d825450e9753f1a0e16f52acbd4d9c2767a38a17d1584` |
| `review/publication_preservation.json`, relative to this packet | `6cadf9025cfd537369b132c1ac9ca3f410ffe7b0ba06d658e52181f40f4b857e` |

The science manifest itself has SHA256
`2bfd95d8ec79b3c78877b60e07ea451bb83196c33f28b7a055543fad9ba753a9`.
This review approves those candidate bytes for the metadata commit; it does
not claim to have inspected a future commit.

## Independent execution and scientific scope

Before science publication I independently executed, from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/reproduce.py
```

All three subprocesses succeeded. The captured JSON equalled the frozen
integrated replay receipt exactly; the script and certificate hashes matched,
and certificate bytes remained unchanged. Every science hash in the three
signed component reviews matched. The receipt's SHA256 remains
`57829e323b4ff80328cc66c67f06b484abf0f2c1b24a04593931a97656aa2d49`.
The present preservation audit confirms that those reviewed science bytes
have not changed. This is finite verification, not certification of the
analytic proofs, actual conditional chart, or coupled physical trajectory.

For this publication audit I independently ran:

```sh
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/manage.py check
```

Both exited zero. The milestone validator reports 75 milestones, 100 total
points, route scores 25/26/40, and main-only route scores 20/21/0. Coordination
reports 19 tasks, 21 PR snapshots and the intact pinned assessment, explicitly
without scientific proof certification. No render command or scientific-file
write was performed by this reviewer during the publication audit.

The new ledger scopes and discussion preserve the essential open hypotheses:
03 supplies a nonempty finite-depth curved tube with a depth-dependent
admission radius, not admission of the actual conditional history; 08 retains
complete sources and gives conditional local invoices, without supplying all
physical chart and comparison-path bounds; 10 proves the marked response
implication while its source-stable chart identity and complete marked
physical prices remain unproved. These implications do not establish coupled
next-input closure. None of B08, B09 or C14-C18 closes; no points are awarded.
The three child issues were independently observed open at review time.
No new Lean declaration, Lean build, physical mass gap, tuned trajectory or
continuum limit is claimed.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/gap137`, for human operator
Li Botao. Only this publication review file was added by the reviewer.
