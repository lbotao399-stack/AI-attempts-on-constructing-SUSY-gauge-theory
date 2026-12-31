# Tree-slice chord comparison and equality of the physical affine rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/75a387ee93116ac8fcc969cd269a7d297c0098d8) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/aeb6def96a0dccd3c5b7e9d38eb4383cfda696e7) · [Internal AI review](REVIEW.md).

[November §§7 and 10, (10.6), (10.10), (10.16)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Frozen logarithm](../FrozenLog/README.md) · [Physical identity](Physical.lean).

## Positive tree slice

Take a fine field $A$ equal to one on the given tree, the positive coarse sample $V$ and its predictor outcomes $Q$. The two endpoint [frame tests](Frames.lean) and the [connector competitor](Competitor.lean) give the [minimizing selection](Decision.lean) on an open [neighborhood](Germ.lean) under both strict margins. Where a test fails the rule retains its permitted choices. The [weak bound](Band.lean) extends to large curvature by the [diameter two](Everywhere.lean) and to zero curvature by a [one-sided limit](Flat.lean).

Let $F,C$ be the frame and connector length bounds, $l$ the block length, $m$ the coarse period and $R$ the box radius. For $8l+1+2F+C\le R$ and $2R+1<lm$, use the [box](Box.lean) at the root of the cell of the positive link $e$. The [local sum](Comparison.lean) with the fixed template and test [price](Crossing.lean) gives

$$
\mathrm{chord}\!\left(A_e\,\mathrm{copied}(V)_e^{-1}\right)
\le
\mathrm{price}\!
\sum_{\substack{p\in\mathrm{box}\\\mathrm{fine\ plaquettes}}}
\mathrm{curvature}(A,p)
+
\begin{cases}
\mathrm{chord}(V_b Q_b^{-1}) & e\text{ crosses coarse bond } b,\\
0 & e\text{ stays inside}.
\end{cases}
$$

## Sector and affine arrays

[Split](Split.lean) expands each small factor plus its complement. The resulting [fine and block weights](Sectors.lean) are nonnegative and sum to one. The [closed support](Boundary.lean) also applies when a [sector derivative](Differentiated.lean) is nonzero. The derivative here moves the coarse sample while fixing the original fine field and predictor outcomes.

[Original](Original.lean) bounds every active and selected potential read. Under the seed inclusions, box, margin, threshold and delay conditions, [Chart](Chart.lean) proves reconstruction and the strict logarithm plateau. [Oriented](Oriented.lean), [Roster](Roster.lean) and [Identity](Identity.lean) then identify the complete selected affine arrays as germs, including tagged predictor derivatives and true logarithms on one side and the smooth offsets and minimizing representatives on the other.

This comparison concerns one tree slice and the specified rule. The joint sampling law, fallback likelihoods, all-field covariance, quantitative row prices and interacting history are outside this proof. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) verifies original Git blobs before applying the two specified Lean 4.32 compatibility edits to `FlatPatchGap` and `AxialWitnessGenerator`. It checks a separate digest over the compiled versions. Use an absent directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/TreeSlice
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and separate trust-zero replay reusing the verified parent build agreed on 855 frozen and 37 local modules, 8,499 constants and 3,744 named roots including 131 local. Both skipped 41 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `217c42eb304a36db98f636a9fdcb4b16e7bb4e100991bef278722eb0e89a11ce`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
