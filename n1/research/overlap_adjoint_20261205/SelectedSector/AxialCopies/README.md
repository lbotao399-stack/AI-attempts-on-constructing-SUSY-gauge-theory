# Centered copies, a local weak gauge and the selected Gram bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/41564930c83b29037116d22f0157da55a119a814) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0370e8b1743d656ae3a1bcebc45c4934091e6059) · [Internal AI review](REVIEW.md).

[November §§7, 8.7 and 10.1–10.4](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Rooted predictor](../PatchGap/README.md) · [Admission](Admit.lean) · [Moving window](Native.lean).

## Centered copy

For odd block length $l$, [Center](Center.lean), [Cell](Cell.lean) and [Boundary](Boundary.lean) identify the parent cell of each fine site and its positive step, including a period crossing. The copied link equals the identity inside the cell and the corresponding positive coarse link across its boundary. The [fine square](Copy.lean) gives the coarse face at a double crossing and the identity otherwise. A gauge pulled back from the coarse cells acts on the copy through the same construction.

## Bounds on the original links

For a live coordinate, take the local coarse radius $B$, period $m$ and read range $R$ with $2B+1<m$, $9B\le 10r$ and $R\le Bl$, where $r$ is the exclusion radius. Include every coarse face above chord threshold $\delta$ among the flagged seeds. [Sliding](Slide.lean) a positive step through the ordered axial path, [lifting the ball](Ball.lean) and [clearing its faces](Clear.lean) give the [weak test](Weak.lean)

$$
\left\|\mathrm{fundamental}\bigl((\mathrm{gauge}\ \mathrm{frame}\ \mathrm{copied})_e\bigr)-1\right\|
\le 16 B\delta
$$

in the matrix row norm at every read $e$. The same gauge works for all three colors. Each [tree route](Tree.lean) of depth at most $4l$ gives an inactive outward route and reverse return, with total walk length at most $8l+1$ including the tested link.

[Terms](Terms.lean), [support](Support.lean) and [tiles](Tiles.lean) give the selected comparison at arbitrary frozen offsets. The [delay](Threshold.lean) uses $\delta\le kt$ and the fixed finite set of templates. [Parents](Parents.lean) bounds each selected curvature coordinate by its projection cost times $2\delta$, including the retained targets. For the oriented noise the factor is $2(\mathrm{conversion}+\mathrm{meanCeiling}\,\mathrm{price})16 B\delta$ before subtraction.

The completed Gram estimate uses the stated geometry, read and route conditions, flags, weights and scale budgets. The curvature and noise bounds use the additional square and bond hypotheses. The moving theorem still requires the row and column prices, derivatives of an extension with the prescribed central array, frozen derivatives and direction bounds. The sampling rule and integrated history remain open here. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) verifies original Git blobs before applying the two specified Lean 4.32 compatibility edits to `FlatPatchGap` and `AxialWitnessGenerator`. It checks a separate digest over the compiled versions. Use an absent directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/AxialCopies
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and empty-stage trust-zero replay agreed on 776 frozen and 49 local modules, 8,053 constants and 3,462 named roots including 210 local. Both skipped 40 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `9ad30e550214e7ef3d0d2f8acb5f62ecd5075ef8613388225bf24e9f03fb8302`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
