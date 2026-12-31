# Weighted derivatives of the local entries of (10.15)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/aeb6def96a0dccd3c5b7e9d38eb4383cfda696e7) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/07fa23336124aad8bb1ba3c28a584aa3fb102bcb) · [Internal AI review](REVIEW.md).

[November §10, (10.15)–(10.17)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Tree slice](../TreeSlice/README.md) · [Joint estimate](Joint.lean) · [Physical germ](Physical.lean).

## Local calculation

In the [fixed left chart](Motion.lean) on the coarse links, the velocity maps $L_e$ obey $\|L_e\|\le W\tau(e)$ with $\tau(e)=(1+d_L(e,o))^P$ for origin $o$ and exponent $P$. At a positive fine link the base is its projected initial site. The [signed word](Word.lean) keeps the ordered product and its one-link tangent together, including multiple visits. The [gauge](Gauge.lean) is fixed and the tangent is rotated with the link.

The normalized [averages](Average.lean) use nonnegative weights of total mass one. [Disk](Disk.lean) gives a strictly positive minimum for the squared norm on the prescribed closed set. [Regular](Regular.lean) extends normalization smoothly from that set. [Actual](Actual.lean) and [Tangent](Tangent.lean) recover the physical right-trivialized tangent in both orientations.

## Bounds

Fix a derivative order $N$, path lengths and a finite set of templates. In [Bounds](Bounds.lean) take the center $y$ of the stored plaquette or positive bond. For the local curvature and bond source, the price at derivative order $j$ is

$$
t B\,[D\tau(y)]^j,\qquad 0\le j\le N .
$$

For a curvature or predictor response the order-zero price is $A$ and the positive-order price is $t A[D\tau(y)]^j$. [Weighted](Weighted.lean) derives all four estimates, including every retained target. The explicit constants use the scale and geometry hypotheses of [Joint](Joint.lean), independently of the period.

On either sector trigger, the complete retained affine arrays with true logarithms and tagged policies agree as germs with the smooth representatives. This identity allows moving transport and subtraction data. Their quantitative estimates, analyticity of the extension, the full precision estimate and the interacting history are outside this proof. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) verifies original Git blobs before applying the two specified Lean 4.32 compatibility edits to `FlatPatchGap` and `AxialWitnessGenerator`. It checks a separate digest over the compiled versions. Use an absent directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/LocalRows
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and separate trust-zero replay reusing the verified parent build agreed on 892 frozen and 40 local modules, 8,733 constants and 3,908 named roots including 164 local. Both skipped 42 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `c94b97eadebbece3f31d2cda265ed5e50ae86f23bb65657ce576ae4d1d87e833`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
