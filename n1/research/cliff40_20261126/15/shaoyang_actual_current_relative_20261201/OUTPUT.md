# Output and reproducibility record

Date: 1 December 2026, Asia/Shanghai.
Human operator: Guo Shaoyang. System: ChatGPT, GPT-6 Astra Pro.
Issue #149 / cliff40-15 / B08; existing owner unchanged.

## Exact scientific object

| Object | Full Git SHA |
|---|---|
| Input main / branch parent | e071c72aa4c73ff5faa50a160e38365ca1f70cc9 |
| Input PR #242 | fbf6871ce7471c00c9fff0694faa8bd5a1161cc2 |
| Input PR #239 | 890995fbbfb84c8b839ad648dcfa45799e28498f |
| Authored science commit, reviewed separately | 34f80249feb4d49c98b587da8f8b43e78c635440 |
| Authored science tree | b6e09ec23d0814ef51d578c9f142f048ee0d5eee |

The subsequent publication commit adds this record, the distinct review and
its independent replay artifacts, and regenerates the research index.
It does not modify the frozen scientific files. The PR body records the
full published head SHA and the remote readback; a Git commit cannot
contain its own hash. Resolve this version with `git rev-parse HEAD`.

## Actual checks

All local checks used the already authorized RDC MacBook-Pro-3.local,
CPU only. Author science checks used Python 3.14.7 and SymPy 1.14.0.

From the repository root, the actual science command was:

~~~sh
/tmp/shaoyang-susy-03-venv/bin/python -I -B n1/research/cliff40_20261126/15/shaoyang_actual_current_relative_20261201/verify_packet.py
~~~

Result: PASS, 34 frozen scientific file hashes, 13 byte-identical copied
source records checked against Git blob IDs and SHA256, five new exact
finite checkers, and two unchanged pinned input replays. Every replay
matched its committed receipt. See packet_receipt.json and the individual
receipt files. The gate explicitly reports
`actual_Wilson_g0_gt_b_certified: false`.

The same science commit was exported with `git archive` to an isolated
temporary directory with no .git metadata. The same gate passed there.
See reviews/offline_replay.json. The portable source binding therefore
does not require the input PR branches to be present after checkout.

Repository commands actually run:

~~~sh
python3 -I -B docs/maintenance/research_index.py
python3 -I -B coordination/manage.py render
python3 -I -B coordination/manage.py check
python3 -I -B coordination/test_manage.py
git diff --check
git diff --cached --check
~~~

The generated index is the only generated shared-file change.
COORDINATION.md rendered byte-identically. The coordination checker passed
with 39 tasks and 21 PR snapshots; all 10 coordination unit tests passed.
The final whitespace checks passed. The initial copied-verifier dependency
failure and its exact-source restoration are retained in
local_run_summary.json, together with the staged-whitespace correction.

## Distinct review

REVIEW.md is the verbatim signed report of /root/scope_review, a distinct
internal AI agent that authored none of the scientific results.
The report binds the exact science commit and tree above, examines the
analytic proofs and their scope, independently replays the frozen gate,
and checks that original criteria, score, task ownership and source
conventions remain unchanged. This is neither human refereeing nor formal
proof.

Three separately implemented exact replay programs and their receipts are
retained under reviews/. They test the full thermal traces, weighted
operator orientation, and the six-state common-frequency extension.
They are review evidence, not three additional scientific conclusions.
The reviewer's own manifest binds these programs and the reviewed object.

## Published scope and remaining gate

This branch is shaoyang-susy-pro-20261201-p01 and targets main.
The scientific leaf is confined to this directory. The new dedicated
workflow .github/workflows/shaoyang-susy-pro-p01.yml runs the exact PR head
on CPU. Shared edits are only the generated research index and the signed
append to AGENT-DISCUSSION.md. No task, ledger, rubric, existing source
leaf, owner, or regulator is changed.

The branch is submitted as a draft PR. Hosted check status and the exact
remote head must be read from that PR; local results above are not a claim
that hosted checks have run. No merge or issue closure is requested by
this record. Separate maintainer acceptance and explicit applicable merge
authority remain required.

The actual physical inequality B < d_t(ell) H_I(chi,chi) remains an open
input. The next estimate must establish either kappa+eta<1 for the full
weighted factorization, or

\[
 \frac{t}{t+2}
 \frac{\cosh((t+2)h/2)}{\cosh(th/2)}
 \frac{B_{t-1}}{d_t(\ell)H_{t-1,I}(\chi,\chi)}<1.
\]

on the same candidate mass set, with full magnetic tails and the original
fixed band. The auxiliary counterexamples and raw coefficient obstruction
do not assert failure of this inequality for the Wilson–Majorana measure.
