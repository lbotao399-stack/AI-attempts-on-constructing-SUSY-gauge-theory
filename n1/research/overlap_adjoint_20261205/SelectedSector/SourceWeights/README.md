# Lifted path derivatives, the retained selector and both primed subtractions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/07fa23336124aad8bb1ba3c28a584aa3fb102bcb) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f2a4f1a7d9ef6cdb9bb8241d2895971442f5baf9) · [Internal AI review](REVIEW.md).

[November §§7.3, 10.2–10.4, (10.7), (10.15)–(10.17)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Local entries](../LocalRows/README.md) · [Inputs](Kernels.lean) · [Bounds](Estimates.lean) · [Physical germ](Physical.lean).

## Ordered lifts

The input in [Row](Row.lean) and [Costs](Kernels.lean) is a list of signed scalar coefficients with the actual lifted paths, endpoints and charged lengths. The absolute flat sum for each row at exponent $3\rho>0$ is at most $Z$. [Lift](Lift.lean) tests the charged length of each occurrence before multiplying factors. Repeated visits and winding labels survive separately even when their torus images agree.

For derivative order at most $N$, the coarse direction bound is $W\tau(y)$ at site $y$ with $\tau(y)=(1+d_L(y,o))^P$. [Travel](Travel.lean) adds velocities of unitary letters, including inverse visits. [Adjoint](Adjoint.lean) takes the real adjoint matrix after the product. The polynomial in the lifted length and the extra price for relocating the direction weight each use one exponential at rate $\rho$. For row base $y$ and target $b$, [Reserve](Reserve.lean) and [Row](Row.lean) give

$$
\sum_{\substack{j\\\mathrm{targets}}}
\mathrm{weight}(y,b_j)\exp(\rho d_L(y,b_j))
\le \mathrm{charge}(N,P,\rho)\,Z .
$$

[Color](Color.lean) retains the three real components. [Corner](Corner.lean) supplies the actual initial corner of the oriented traversal. [Transport](Transport.lean) controls the two signed sums against curvature and its derivative with the recorded target mask.

## Coarse input and pullback

Let $\delta$ be the primed flag threshold and $\sigma$ the selector length. [Safe](Safe.lean) and [Selector](Selector.lean) use

$$
d\ge \left\lceil \sigma\log(2/\delta)\right\rceil_+
\quad\Longrightarrow\quad
r(V_q)\le 2\le\delta\exp(d/\sigma).
$$

A surviving coarse path reaches at most the integer quotient of the fine cutoff by the block length. The [live witness](Reach.lean) and [numerical margin](Neighborhood.lean) exclude bad flags at all required targets and nearby selector tests. Clamp and selector both pass at equality. The transported and direct components are combined by their actual signed truncated maps in [Pull](Pull.lean). [Fixed](Fixed.lean) identifies the unmasked formulas with the fixed-record extension on retained rows. At the center this is the actual selected vector.

[Common](Common.lean) chooses one family of local gauges before the directions and orders. In [Physical](Physical.lean), either sector trigger supplies the germ with the true logarithms and tagged policies. The source prices retain $t$ including at order zero. Linear terms retain $t$ from order one and exponential decay in the distance to the positive input column.

The finite lists, full price, length charges, geometry and scale margins are hypotheses. The selector uses the supplied separation with the stated two-site allowance. The proof concerns fixed left-coordinate derivatives. Construction of the infinite flat kernels, all-field covariance, the summed precision estimate and the interacting induction remain open here. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) verifies original Git blobs before applying the two specified Lean 4.32 compatibility edits to `FlatPatchGap` and `AxialWitnessGenerator`. It checks a separate digest over the compiled versions. Use an absent directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SourceWeights
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and separate trust-zero replay reusing the verified parent build agreed on 932 frozen and 40 local modules, 9,082 constants and 4,092 named roots including 184 local. Both skipped 42 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `cd61c2053b1857e3ba5100b8a3c0d1577be17515f5f494e506e2831695826f36`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
