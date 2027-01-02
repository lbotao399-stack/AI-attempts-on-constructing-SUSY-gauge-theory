# The largest variation over spectral partitions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/df6be7737cba2e3960c87b2fcff663ad446f8cfb) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7d9e66d2d173a1c37b5e33447a6bf3e4e07b22e7) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Fix the actual finite adjoint overlap and its original massless source rows. Allow every finite Borel partition of the Gram spectrum in [the assignment variation](../CellMeasure/README.md).

## Which partition realizes the largest value

[Refinement](Refinement.lean) reconstructs each coarse projected word by summing the fine words over exactly its fibre of assignments. The triangle inequality puts the coarse variation below the fine variation. This comparison only needs refinement on the spectrum at the given field.

[Maximum](Maximum.lean) enumerates the rational numbers and records membership in the first $m$ closed lower half-lines. At every fixed field there are only finitely many distinct eigenvalues, so these partitions eventually separate all of them. The stage can depend on the field. Repeated eigenvalues stay together.

The variation on this sequence stabilizes at a Borel function which dominates the variation of every finite partition. Every separating partition attains this value. Thus the maximum can be taken before the gauge integral.

## Integration and a uniform limit

[Limit](Limit.lean) assumes measurable source rows and a common integrable majorant for the enumerated variations. Dominated convergence on each gauge event identifies the integral of the maximum with the supremum of the integrals. This supremum is unchanged by including every finite Borel partition.

For the [projected physical rows](../SpectralWindows/README.md) the majorant follows from the row bounds. The integral of the maximum divided by the original massless partition obeys the same bound with the pairing count. The conditional path estimate keeps its exponential gain. At fixed word degree, with the same common test and threshold bounds, the full normalized variation tends to zero when one low equation threshold shrinks to zero.

Each absolute value is still outside one full word at fixed ordered spectral labels. This result leaves the unrestricted low gluino and the full interacting source estimates open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SharpVariation
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,063 upstream and 3 local modules use 128 library imports. Replay counted 20,787 constants, 8,377 named roots including 31 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `604dd33a3eab5c1311b63f5ccfdd0ca19ff917307b7014d95bd3a4ae9c45972c`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
