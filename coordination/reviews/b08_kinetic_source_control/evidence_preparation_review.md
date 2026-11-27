# Independent evidence-preparation and exact-preservation audit

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_source`.
Input: `3c2b94788222790c91d29f72d5ddf5cd53e147ea`, PR166.
Actual science: `7861bf9c3efaf31afcb26b9bf53aa888809d4e59`.
Science tree: `5176f28b94584b6eed13cf5bc328e2c42f666968`.

**Decision: accept the five-file evidence preparation. All prior ledger
content is preserved apart from the precisely declared evidence additions
and evidence-pin update. The accepted score remains `1008/25 = 40.32`;
40.33 is not established.**

The reviewer authored the signed-source proof and suggested an auxiliary
heat-bound improvement. This is an independent accounting/publication
audit, not independent mathematical acceptance of those contributions;
the separately attributed analytic reviews remain the acceptance inputs.

## Actual inputs and exact plan

I read the complete `append_reviewed_evidence.py`, current work ledger,
entry points, evidence plan, append receipt and frozen eight-reference
manifest. I checked the actual scientific-tree receipt against the input
receipt and the previously reviewed scientific plan: all 1,955 inherited
blobs and all 30 declared new blobs match, giving 1,985 blobs at the stated
science commit. This comparison uses the coordinator's verified remote
receipt; it does not substitute a prospective hash for an actual commit.

The evidence plan uses that actual science commit/tree as its parent and
changes precisely five existing files:

- `README.md`
- `n1/README.md`
- `n1/milestones/README.md`
- `n1/milestones/catalog.md`
- `n1/milestones/ledger.json`

Every planned content string equals the prepared file bytes and has the
declared Git blob identifier. No other copied metadata file differs from
the pinned input, and the plan creates or deletes no file. It preserves
all thirty scientific blobs and would retain 1,980 parent blobs unchanged.
The actual remote evidence output requires its subsequent output audit.

## Complete ledger reversal

The original ledger was read from the preceding publication workspace,
and its Git blob was verified against the exact input-tree inventory.
The prepared ledger retains all **733** prior evidence objects and appends
exactly **eight**, for a total of **741**. Each new record has the actual
science commit, exact immutable file URL, path, Git blob and open-PR166
availability. The explicit kind mapping is:

| Frozen manifest kind | Canonical ledger kind |
|---|---|
| `proof` | `proof_note` |
| `review` | `scope_review` |
| `certificate` | `exact_certificate` |

These are the three proofs, four review records and one certificate
manifest. They create eight evidence objects, not eight completed gates.
Their attachments retain the exact manifest scope strings: eight attach
to B08, eight to B08.5, six to C14 and four to E07. No other milestone or
credit part receives a new attachment.

I independently reversed only the declared operations: remove the eight
new global evidence objects, remove the exact per-record appended
references, remove the new B08 input note, remove the single assessment
update, and restore PR166's preceding evidence pin. The resulting entire
ledger object equals the complete original ledger object. This checks all
criteria, weights, dependencies, categories, route records, historical
updates and prior evidence, rather than only a selected-field digest.

All **252** original route records across the **84** aggregate/part
records compare equal. The new assessment update declares no completed
route atom and exact zero rational point changes for all three routes,
including its accounting-only deltas. The map, original acceptance and
scoring revision remain unchanged.

## Entry points and generated assessment

For each of the two manually updated entry points, removing its new
continuation block and changing the previous-section heading back to
its former current-section heading recovers the input bytes exactly.
The new block explicitly says that requested 40.33 is unestablished,
retains every scientific scope boundary and does not alter the previous
research history.

The canonical assessment and its coordination copy remain byte-identical
to the input and to each other, with Git blob

```text
efe7d86769937538b82d1cd830a215503d104969
```

I independently ran the read-only canonical check:

```text
python3 -I -B n1/milestones/manage.py check
```

It exited zero and returned a valid reviewed assessment with 75
milestones, 81 atomic gates, total 100, native scores 25 and 26, and
Wilson score 40.32. The underlying exact rational headline is 1008/25.
This verifies the generated milestone entry points and catalog against
the prepared ledger; it does not validate the scientific proofs.

## Recorded boundary

`evidence_preparation_snapshot.json` records the helper, plan, receipt,
input ledger, current ledger and tree-receipt hashes, the eleven grouped
accounting checks and the actual canonical-check result. These accounting
checks are not added to the 146 declared scientific checks.

This review accepts the prepared evidence content. The actual remote
evidence tree, final provenance, branch update and hosted workflow still
require verification against their own actual outputs.
