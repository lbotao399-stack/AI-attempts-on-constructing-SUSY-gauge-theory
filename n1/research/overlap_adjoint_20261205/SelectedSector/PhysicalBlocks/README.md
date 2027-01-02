# Euclidean color blocks and a common window radius

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 1 January 2027 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f2e1cd943f36c2012009b81cae6422c9089474c6) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/76dd2e73f53bc0a6496c085daaeb8537dfa04c44) · [Internal AI review](REVIEW.md).

[November §10.4](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Selected theorem](Selected.lean) · [Conclusion](Physical.lean) · [Weighted estimates](../WeightedWindows/README.md).

## One central estimate

[Uniform](Uniform.lean) applies the fixed left-coordinate theorem twice on the same tagged germ. At order and weight zero a finite sum of the direction norms bounds every direction. This auxiliary sum drops out of the spectral constants. At the requested order and weight, [Center](Center.lean) transfers the spectral upper bound and central absolute sums by equality at zero. It keeps the derivative bounds from the second application. Thus the radius test for (10.18)–(10.23) depends on the fixed physical inputs, independently of order, weight, origin and direction family. The requested sector radius must itself satisfy that test. The derivative constants and exponential rates can depend on order and weight.

## Physical norms and formulas

For a real color block $B$, [Norm](Norm.lean) and [Block](Block.lean) bound the Euclidean operator norm and its Fréchet derivatives by the entrywise sums. At each initial link, [Collect](Collect.lean) sums over three initial colors. Each summand already includes all terminal colors. For a scalar bound $P$ per orientation and derivative rate $D$, [Matrix](Matrix.lean) gives, for $1\le j\le N$,

$$
\tau(i)^{-j}\sum_{\substack{i'\ \mathrm{links}}}
 e^{\rho d_L(i,i')}
 \left(\|\partial^j A_{ii'}\|+\|\partial^j A_{i'i}\|\right)
 \le 3D^j t(P+P).
$$

The value bound is $3(P+P)$. [Vector](Vector.lean) keeps the factor $t$ even at order zero for the source. [Domain](Domain.lean) restricts all three colors of each link simultaneously. Every crossing Gram row remains. [All](All.lean) controls the shifted inverse, assembled columns, defect, symmetric covariance, difference, residual, transposed mean and force residual. Equality of germs transfers these estimates to the original fixed-decision rows and true frozen logarithms in [Selected](Selected.lean).

The hypotheses still include the physical channel, geometry, policy, chart and lifted path bounds and scale margins. Ordered successive derivatives, simultaneous physical suppliers and the integrated interacting hierarchy remain open here. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the two named Lean compatibility edits in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PhysicalBlocks
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked the staged compilations with `--audit-stage` and ran the separate kernel driver with trust zero. The 1,022 upstream and 14 local modules use 100 library imports. Replay counted 9,411 constants, 4,303 named roots including 44 local, and 42 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `6f540f24a4f8dd8573a7868e294ba223fc2cacbfff536759f4f7162ffeff8788`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
