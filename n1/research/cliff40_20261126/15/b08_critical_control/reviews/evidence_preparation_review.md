# Distinct review of evidence-only ledger preparation

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`.  
Implementation author: ChatGPT, GPT-6 Astra Pro, `/root`.

**Verdict: accepted for the stated evidence-only preparation, after an actual science commit has been independently created and verified.** This is a static implementation review and a read-only baseline audit. I did not invoke the preparation helper, create a substitute science pin, or mutate any canonical file. Actual prepared output requires the later independent read-only comparison.

Reviewed helper: `submission40p4/prepare_evidence.py`, SHA256
`5bf6b437ce1d2c7648c50b91b2c6b1f0b48c3dddbb8c0c0899987394e6e1c67d`.

I authored the current mass-response component and reviewed the separate signal component. I also implemented the already accepted 40.3 finalization. I did not author this evidence-preparation helper. This is a distinct internal AI review, not an external human or formal verification.

## 1. Actual input and exact accounting

I independently recomputed the staged Git blob identifiers and matched the ledger, assessment, manager, generated documents, refinement note and scope audit against the verified input tree at `1dec137e4844d857daa04947614ccaa66dc733da`, tree `161871e4d76542fd9dfdb4786c190fd0fe990f17`.

| Canonical input | Git blob |
|---|---|
| `n1/milestones/ledger.json` | `ff68919c75610b6f5b3b3f43ef334c146e469646` |
| `n1/milestones/assessment.json` | `31342505a427260131edb07610cb201881d35b39` |
| `n1/milestones/manage.py` | `e07b183d9d53a7da847794e8061e19da24818a91` |

The copied input ledger and assessment in `scope/sources/` match these canonical inputs. An independent recursive sum of complete leaves, using exact fractions without importing the manager, gives 80 atomic gates and route scores

\[
25,\qquad26,\qquad\frac{403}{10}.
\]

The helper explicitly requires map `1.2.0`, 670 prior evidence objects, the unchanged canonical input ledger, and the exact Wilson score \(403/10\). It now also requires the verified baseline's actual parent commit and the unchanged assessment and manager blobs before importing that manager. These additional guards resolve the self-containment improvements raised during this review; no canonical input was defective.

## 2. Append boundary and preservation

I checked the complete helper, the manager's exact JSON serializer, recursive assessment and generated-product functions. The only ledger changes are:

- Fifteen new global evidence records, each tied to the supplied actual science commit and its published blob.
- Fifteen evidence references on each of B08, B08.2 and B08.2.2.
- Four selected evidence references on each of B08.3 and B08.5.
- One B08 input note and one assessment-update record, with all three mathematical and accounting deltas exactly zero and no completed route atoms.

Before any canonical write, the helper removes precisely these appends from a deep copy and requires equality with the entire original parsed ledger. This protects every original field, including all 75 milestone acceptance statements, all original aggregate routes, all old and nested part routes, every status, weight and credit divisor, the accepted map revision and its history, and every prior evidence object and reference. The original objects are retained; new evidence does not replace them.

No acceptance condition or scoring implementation is edited. B08 remains open, B08.2 and B08.2.2 remain partial, and B08.4 remains open. The completed Wilson B08.2.1 record is untouched. Appending proof or review links does not turn any route status into `complete`.

## 3. Publication pins and unchanged assessment

The science argument must be a 40-digit hexadecimal commit different from the input. The separately obtained science-tree receipt must be verified, name exactly that commit, and name the actual input as its parent. For every proposed evidence file, the helper computes the exact Git blob from its complete local bytes and requires the same path and blob in that science tree before the first write. Missing files, wrong paths or altered bytes stop preparation. Evidence identifiers and URLs use the actual supplied commit; no future or invented pin is generated. The helper consumes the independently verified receipt; it does not itself create or remotely verify a commit.

After canonical validation, the helper renders products entirely in memory and requires the generated `assessment.json` bytes to equal the already pinned input assessment bytes. This is stronger than checking only its headline score: statuses, rational totals, assessment state, accepted revision and proof pins in that product must all remain byte-identical. Exact fraction serialization avoids binary floating-point changes.

Only after those checks does the helper write the ledger and the manager's four declared generated products. It then runs the existing read-only canonical `check` and records the actual changed-file list. The helper has no remote write operation. The assessment and scoring manager remain the accepted 40.3 objects.

## 4. Verification boundary

This review parsed the helper without invoking `main`, read the relevant unchanged manager code, independently checked actual baseline blobs and performed the exact independent leaf sum. No science commit or prepared output existed at this review stage, so no execution or publication success is claimed. The later review must compare the actual output against this baseline, verify every new evidence pin against the actual science tree, and confirm the assessment remains byte-identical. The intended integration adds reviewed bounded evidence and zero points; target 40.4 remains unproved.
