# Borel variation of ordered spectral assignments

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4469badfefaa8bf96a81f084bde11e5607505596) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8b93fdbc3b3999392fa93cd5cf2b6fc2ac556269) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Work on the original link law with gauge density and the massless Majorana word. Each position carries one label from a finite Borel partition of the Gram spectrum, as in [PairedCells](../PairedCells/README.md).

## From projections to the original integral

[Borel](Borel.lean) approximates a half-line indicator by continuous ramps. At each fixed field the values stabilize on the whole finite spectrum, including the endpoint. Complementation and disjoint countable unions give all Borel sets. No measurable choice of eigenvectors is required.

[Integrated](Integrated.lean) uses the resulting Borel projectors on measurable source rows. For each ordered assignment, take the gauge density times the full projected word. The variation is the sum of the absolute values of these terms. Under any integrable pointwise majorant of the variation, each term is integrable and the sum of the term integrals on every gauge event equals the original integral there.

## Physical estimate

[Weighted](Weighted.lean) uses the change of basis and Parseval estimate before gauge integration. Let $0<a\le 1$ be the spacing on an even lattice of side at least two. In an actual finite source request with bounded measurable rows, suppose at most $k$ positions carry smeared gluinos tested against $f_i$ with $a^2\|f_i\|_2\le B_i$. At other positions use equation rows with $a\sqrt a\|f_i\|_2\le B_i$. The integrated variation is bounded by

$$
\left(\text{capped integral at floor }\sqrt a\text{ on }k\text{ slots}\right)
\left(\text{pairing count at the word degree}\right)
\prod_{i\in\mathrm{source\ positions}} B_i .
$$

The [capped integral](../CappedModes/README.md) includes the gauge density. The estimate is independent of the number of labels. Under the stated conditional path law, restriction to an event forcing height at least $t$ gains $\exp(-t)$. Bounded complex multipliers of modulus at most one may depend jointly on the field and assignment, measurably for each assignment.

Absolute values are taken after summing contributions inside one projected word. Uniform normalized control of the capped integral and the full interacting source estimates remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/CellMeasure
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,056 upstream and 3 local modules use 128 library imports. Replay counted 20,570 constants, 8,318 named roots including 33 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `eeb42abf7687cd941290249756e48865ea602699835868cd48affa8bdf13fb7e`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
