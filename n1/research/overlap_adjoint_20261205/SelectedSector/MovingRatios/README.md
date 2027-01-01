# The physical moving Mayer product on one protected marginal

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/89171042eddd288843914fb7e4dd527a287097c3) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/cef91c0f63b07697c2059d12978648e5996b3cbe) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Actual](Actual.lean) binds the original supported sector or its nonzero ordered derivative. In the [common band](Stage.lean) let $\sigma$ be half the window decay rate and take $0<\delta\le\Re(\beta g^2)$. The physical principal covariance $C$ satisfies $C\le kI$ with the ceiling from [RatioWords](../RatioWords/Marginal.lean).

A vanishing finite jet alone gives no vanishing neighborhood. [Slack](Slack.lean) adds a positive summable majorant to the coefficient envelope $p$, giving $x>p$ for all labels. It changes no coefficient or exponent. For any prescribed halo and nonnegative cover exponent $\alpha$, let $X_q$ be the halo of the complete ordered reads of $q$. With $d_r$ the minimum connected cover number, [Band](Band.lean) gives

$$
\sum_{q:\,y\in X_q} e^{\alpha d_r(X_q)} x_q \le e^{-\sigma r/800}.
$$

For every injection of a finite label set, [Realize](Realize.lean) retains each intermediate and [Endpoints](Endpoints.lean) counts a repeated endpoint twice. Write $d_{qi}$ for its multiplicity. With $K=k/\delta$, [Reserve](Reserve.lean) and [Data](Data.lean) supply

$$
\frac{C}{\Re(\beta g^2)}\le KI,\qquad
\sum_i d_{qi}\le2,\qquad
16\sum_q d_{qi}x_q\le\frac1{2K}.
$$

[Joint](Joint.lean) combines this with a single smooth representative for the [density quotient times the moving Mayer product](Germ.lean) on all protected coordinates. At derivative order $n\le N$, $N\ge1$, its jet norm is bounded by

$$
D^n\left(1+\sum_i z_i^2\right)^n
\prod_q x_q\exp\left(2x_q\left(1+\sum_i d_{qi} z_i^2\right)\right),
$$

where $D$ is [totalRate](Rate.lean). The nearby bounds allow any strictly positive exponential reserve. The event threshold is independent of the motion scale. The event on the prescribed set, protector domain and compatible coordinate roster are inputs. Differentiation of the integral, other factors, complete support and the gauge recursion remain separate. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MovingRatios
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,349 upstream and 11 local modules use 101 library imports. Replay counted 11,198 constants, 5,324 named roots including 32 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `4f1a81644d077730814b4ea16d9e9a75813799d7ca4058d09221a31e13a5b3fc`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
