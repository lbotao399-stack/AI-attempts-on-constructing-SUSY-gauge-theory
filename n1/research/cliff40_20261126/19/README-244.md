# Cliff40 19: an all-order physical composite-source ball

Task #153 (`cliff40-19`, Wilson–Majorana C14); parent #121. Human
operator: Guo Shaoyang (guoshaoyang-pku). Author: OpenAI ChatGPT Codex.
Branch: `shaoyang-susy-20261201-06`; base and every imported local source:
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`. Live #153 and #121 were
unassigned when inspected; no assignment or ownership claim is made.

**Bounded analytic result.** For physical, slice-local even composite
polynomials in the original Wilson–Majorana fields, the full commuting
source exponential has an absolutely summable coefficient family on an
explicit ball, uniformly in lattice volume and temporal length, throughout
`|m| <= 1/2592`. The actual source-dependent partition is nonzero on the
smaller ball and its reciprocal, mixed normalized physical words and all
source derivatives have explicit bounds. All coincident insertions are
multiplied before the exact contact map. This extends the imported
fixed-word transfer estimate to a complete source analytic algebra and
its normalized quotient; it does not supply a new transfer construction.

See [proof.md](proof.md), [review.md](review.md), and the exact executable
[verify.py](verify.py). Run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/19/verify.py
```

The replay checks the full twelve-generator polynomial of a degenerate
one-site thermal Wilson fixture, and a separate one-mode contact negative
control. It does not approximate gauge integration or prove the analytic
theorem. Actual output and source hashes are in `receipt.json`.

**Limits.** This is an actual unconditioned physical-source family, with
all compact gauge links integrated in the theorem, not an all-history
C14 proof. The budget is expressed in original lattice coefficients.
Its physical-resolution scaling can diverge as spacing tends to zero.
Temporal clovers, blocked mean rows depending on multiple time slices,
and arbitrary joint gauge spectators are not automatically admitted.
No absolute-to-signed partition ratio is introduced, and none is bounded
for those excluded source classes. No claim of a critical trajectory,
cutoff-uniform relative integrability, or a failure of that full hierarchy
is made. Lean: no declarations or build; not formally verified.

No scientific ledger, registry, regulator, source normalization, or human
ownership is changed. Distinct internal AI scope review is separate from
external human refereeing; the draft remains open for human review.
