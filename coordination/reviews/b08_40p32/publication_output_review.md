# Independent audit of the actual 40.32 evidence and publication preparation

Date: 27 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/score_review`.
Accepted evidence commit: `4d438d26146963082941caa14ed1f51dfdb09a10`.
Accepted evidence tree: `d4c282a57559ffb66100a61ec293ce7a7fe3e4f3`.
Science parent: `5e00d7b396f2292603f10d290053175e56e2f2a2`.

**Decision: accept the actual evidence application, exact score 1008/25 = 40.32, corrected entrypoints, and prepared coordination publication at the recorded bytes.** I found no unresolved scoring, scope, preservation or provenance-preparation defect. The future remote provenance commit and live branch update must still be compared with these reviewed bytes; they are not pre-certified by this report.

This is an independently delegated internal AI audit, separate from the proposal/implementation author. It is not external human refereeing or formal proof verification. My earlier `score_review.md` and snapshot contain the scope, preservation, old-evidence comparison, exact accounting tests and isolated finalization replay. This supplement checks actual published objects and the prepared coordination files. I do not independently rederive the charged-transfer analytic theorem; its separately attributed analytic reviews retain that role.

## 1. Actual remote output

I independently fetched the corrected GitHub commit and its complete recursive tree. The commit's sole parent is the actual science commit above and its tree is the stated evidence tree. The tree is not truncated. Comparing it to the independently fetched complete science tree gives 1884 blobs in both trees, exactly seven changed blobs, no new or deleted blobs, and 1877 unchanged blobs. File modes are preserved. The whole scientific packet, source copies, proof notes, analytic reviews, finite programs/certificates, manager code, and preserved map histories remain unchanged.

Every changed local file matches its actual remote Git blob. The five milestone outputs are the same files independently reproduced byte for byte by the isolated finalization replay. The two README changes accurately summarize that accepted output.

| Changed path | Actual Git blob |
|---|---|
| `README.md` | `09414c67af0f6f9ff23ad28c18f953a2a23053e7` |
| `n1/README.md` | `eee2fda0acb16a0432d69db5caac8ca7ffd99ca8` |
| `n1/milestones/B08_refinement_1_3.md` | `8a7bf9d5e893eb5ee23648cd69c10d1bc56d7bda` |
| `n1/milestones/README.md` | `e7f2da6c03b537b2e23a9fa4348253e941e88e63` |
| `n1/milestones/assessment.json` | `efe7d86769937538b82d1cd830a215503d104969` |
| `n1/milestones/catalog.md` | `877612fb81190905c567d5a33abb76e0a7ae4cb9` |
| `n1/milestones/ledger.json` | `44e0fc4e45c1ee5d27b36cae47b51fa1ef88dc61` |

The earlier candidate `faa8b593b9399bfc6a1d96312e1cec079e546144` is superseded. I noticed that its two summary sentences called the highest-coefficient object simply the Ward determinant. The corrected entrypoints now say **“the original unnormalized Ward determinant polynomial has a strictly positive highest mass coefficient.”** This matches the proof: the normalized determinant is a quotient. No proof, criterion, score or other milestone file changed for that precision correction.

## 2. Scientific and accounting scope

The actual ledger completes only Wilson B08.2.2.1, the one-fiftieth absolute physical calibration leaf. It preserves every original milestone/route criterion and the separately reviewed acceptance contract. The old-evidence baseline remains 403/10 under map 1.3.0; the subdivision itself adds zero. The new score is 403/10 + 1/50 = 1008/25. Native scores remain 25 and 26.

The 17 new evidence records cite the actual science commit and retain all 700 earlier records. The unresolved actual-domain leaf remains partial, both conditioning parents remain partial, and original B08 remains open. General theta has no assigned construction score from this application. A determinant-selected candidate interval is not represented as containing a tuned mass or supplying sufficient trajectory conditioning.

I inspected the complete diffs of root README and n1 README against the frozen inputs. The headings identify map 1.3.0 and the new leaf, label earlier 40.3 statements as historical, link the preserved assessment, and retain all actual-domain, tuning, physical-residual and trajectory gaps. The root score table agrees with the canonical assessment. The uncredited total 267/25 is 11 minus 8/25, consistent with the three credited B08 leaves. The theta-interface estimates receive no separate theta-zero credit, and their coefficientwise scope is explicit.

The reference theorem's analytic acceptance remains separate from these accounting checks. Passing a finite test or storing a Git object does not prove its arbitrary-volume analytic assertions.

## 3. Prepared coordination publication

I checked the actual prepared coordination project and assessment bytes, task registry, generated hub, discussion append, publication record and receipt.

- `coordination/assessment.json` is byte-identical to the actual canonical assessment, Git blob `efe7d86769937538b82d1cd830a215503d104969`.
- `milestone_source.commit` points to the actual corrected evidence commit; its proof pin points to the actual science commit. The PR 166 snapshot uses the actual evidence head, explicitly preceding the later provenance commit.
- Replacing only the declared milestone source, PR index update and assessment refresh with their prior values restores the complete original project object.
- The task registry bytes and all other PR records remain unchanged. The complete prior refresh and previous PR 166 record are retained as history.
- The entire original discussion file remains a byte-identical prefix. The appended signed result keeps the theorem, theta source bounds, accounting, review attribution and missing estimates at their stated scope.
- The coordination checker implementation is unchanged. Its independently run check passed: 19 tasks, 22 PR snapshots and intact pinned assessment. It does not certify the scientific proof.

Command actually run:

```sh
python3 -I -B coordination/manage.py check
```

The companion snapshot records SHA256 and Git-blob hashes for these prepared files. The later remote provenance commit must match them and preserve the accepted evidence/science objects. The expected-head branch update and PR metadata are operations for the coordinator, not actions performed or prematurely certified by this review.

## 4. Final limits

The exact accounting tests and isolated finalization replay were not repeated after the wording correction: the five relevant output bytes are unchanged. This audit awards no additional point and claims no physical mass gap, tuned root, critical-domain rate sufficiency, complete renormalized source norm or continuum supersymmetry construction. The accepted new content is precisely the quantitative absolute calibration leaf.
