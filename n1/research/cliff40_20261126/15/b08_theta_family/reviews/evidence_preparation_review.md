# Static review of the theta-continuation evidence helper

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/theta_response`.  
Helper author: `/root/theta_lattice`.

**Decision: accept for the declared evidence-only preparation after an
actual science commit and its independently verified tree receipt exist.**
This is a static implementation review. The helper was not executed by
this reviewer, and no future output, publication, coordination update or
new mathematical credit is certified here.

The reviewed helper is `submission40p35/prepare_evidence.py`, 17055 bytes,
SHA256 `a7fd5ead5034546d6fc42d6006252d4a8808e7864145d21472957f01f56817e0`.
I read the complete helper, the exact input manager's validation,
assessment and rendering paths, and the staged canonical inputs. I parsed
the helper with Python's `ast.parse` without importing or executing it.

## 1. Input and publication guards

The helper fixes the actual input commit, tree and file count:

\[
 \begin{aligned}
 \text{input}&=\texttt{441e3e58991506885146b25f1708432528c0c093},\\
 \text{tree}&=\texttt{e662dc5aba0c85ba995213b81be9b49ce498dc6e},\\
 \text{inherited blobs}&=1731.
 \end{aligned}
\]

Its actual-science receipt must name a distinct full commit, the exact
input parent, a tree SHA, and a complete file map. Every inherited blob
must be preserved. Added paths must all lie in the new bounded directory
`n1/research/cliff40_20261126/15/b08_theta_family/`, which must be absent
from the baseline. These checks prevent the evidence helper from treating
an unrelated or destructive science update as its input.

The evidence manifest must name this same parent and directory. It admits
only declared row fields, normalized relative paths, distinct file paths,
supported evidence kinds, and the bounded original B08 attachment set.
Every entry must attach to original B08. The manifest must contain both
proof and scope-review records. Every actual local evidence file must match
the blob at its exact path in the verified published science tree; optional
byte and SHA256 manifest pins are checked as well.

This helper consumes verified publication receipts rather than performing
its own GitHub retrieval. The coordinating agent must produce those receipts
from actual retrieved commits and complete trees. A receipt alone is not
a substitute for that retrieval, and an actual-output review remains
necessary after preparation and publication.

## 2. The old assessment and every route are preserved

Before importing the manager, the helper compares six canonical input
files with the actual input tree: ledger, assessment, manager, overview,
catalog and obstruction register. I independently checked all six staged
files against the same input map during this static review; all matched.

The helper requires map1.2.0 and all685 old evidence objects. It validates
the entire original ledger, reproduces its assessment bytes, and requires
the exact three route totals25,26,403/10, with75 milestones and80 atomic
gates. Scores are loaded and handled with exact fractions. It does not
modify the manager or insert a binary floating-point score.

The allowed mutations are the following append operations:

- One new global evidence object for each manifest row, pinned to its
  actual immutable science commit and blob.
- Corresponding references only in the declared original B08 evidence
  arrays.
- One B08 input note and one assessment-history entry explicitly stating
  zero new completion, mathematical and accounting credit.

Removing exactly these declared suffixes must recover the entire original
ledger by deep equality. Thus every acceptance, weight, divisor, route
status, closure record, old evidence object and old revision survives.
The new notes explicitly retain the historical theta-zero score and mark
the enlarged theta family unassessed. They do not treat the old score as
a theorem for all angles.

## 3. Rendered output and failure boundary

The unchanged manager validates the candidate in memory. Its newly
rendered assessment and obstruction register must be byte-identical to
the input before the first staged write. The manager's output set is
restricted to guarded files. In the actual pinned implementation, its
products are exactly the overview, catalog, assessment and obstruction
register; the helper separately serializes the candidate ledger.

The helper then writes the staged files, executes the exact unchanged
manager with `-I -B ... check`, and rechecks the actual assessment bytes.
An exception during this write-and-check block restores the original
staged outputs. It finally requires that any changed canonical files are
only ledger, overview and catalog. There is no branch update, pull-request
mutation, message send, coordination edit or score alteration in this
helper.

Its receipt pins the helper, manifest, input and science receipts, every
new evidence blob and the unchanged assessment, alongside the actual
manager-check output. The count of appended evidence remains determined
by the later concrete manifest; this review does not invent that count.

## 4. Required later verification

The later review must inspect the actual manifest and prepared output,
re-fetch the actual science/evidence commit parents and trees, verify each
new immutable evidence pin, undo the recorded appends, and compare the
entire old ledger and exact assessment. Entry-point prose and coordination
changes outside this helper require their own comparison. The static
review does not certify an unexecuted preparation or a not-yet-created
commit.

No additional finite test was added merely to mirror the implementation.
The helper's guards and the required later actual-output audit address
the relevant preservation boundary. This is a distinct internal AI review;
it is not external human review, formal verification, or mathematical
acceptance of the new theta results.
