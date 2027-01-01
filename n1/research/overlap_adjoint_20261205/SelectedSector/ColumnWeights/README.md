# Direction weights on the selected precision and held source

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 1 January 2027 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c95420b74185eb278b1481d96bebcbe738f1b304) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7673d3aecd0ee7ed77bb185b3b7f8992bacb6cc8) · [Internal AI review](REVIEW.md).

[November §10.4](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Lifted rows](../SourceWeights/README.md) · [Contract](Compression.lean) · [Sector theorem](Physical.lean).

## Lemma 10.5 in fixed left coordinates

For a positive fine-link coordinate $i$, use the cell of its initial site and the [projected distance](Positions.lean) $d_L$. At coarse origin $o$ the direction weight is $\tau(i)=(1+d_L(i,o))^P$. The [count](Counting.lean) retains the channel, row type, direction and real color multiplicities. [Anchoring](Anchors.lean) uses the initial vertex of each signed traversal. It preserves the physical read set and numerical entries.

For the retained weighted affine rows $L,f$ and active projection $P$ in the source formula, the matrix and source are

$$
A=PL^*LP+I-P,\qquad j=PL^*f .
$$

The [held term](Hold.lean) includes the frozen linear input. For each row, [Crossing](Crossing.lean) differentiates the product of the two coefficients before moving the weight to the chosen column. [Force](Force.lean) applies the same step to the coefficient times the offset. A move from row anchor $y$ to coordinate $i$, through order $N$, costs at most

$$
(1+d_L(y,i))^{PN}
\le \mathrm{moment}(\rho/2,PN)\exp\big((\rho/2)d_L(y,i)\big).
$$

Here $\rho$ is the exponential rate entering [Reserve](Reserve.lean). Half remains for the Schur sums. The force has the factor $t$ already at order zero. The identity completion is constant. [Precision.normalized](Compression.lean) gives both orientations at one initial coordinate. Its [compression](Compression.lean) restricts only the coordinate indices. All original crossing rows remain.

[Secured](Secured.lean) uses the positive channel floor and the original active mask. [Physical](Physical.lean) uses either nonvanishing sector trigger. One pullback supplies a positive smooth representative agreeing on a neighborhood with the tagged retained formulas and the true frozen logarithms. The central undifferentiated Schur bound is recorded separately from the derivative majorant.

The statement is conditional on the finite lifted kernels and prices, admitted scale margins, templates, geometry, paths, channel factors, chart and policy hypotheses. Uniformity across a family requires common bounds on those inputs. This stage concerns scalar entries in fixed left coordinates. It leaves the infinite kernel construction, ordered link derivative conversion, common history and integrated RG estimates open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the two named Lean compatibility edits in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ColumnWeights
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked the staged compilations with `--audit-stage` and ran the separate kernel driver with trust zero. The 972 upstream and 31 local modules use 100 library imports. Replay counted 9,233 constants, 4,189 named roots including 97 local, and 42 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `48cc5d95c387edcf2aa5385ca34a50092afc96f8eeb578fe7c42f80a28fbe87d`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
