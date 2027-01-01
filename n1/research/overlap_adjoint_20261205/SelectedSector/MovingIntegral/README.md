# Ordered derivatives of the signed selected integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ad22b60656143e488212640ee788898ab9890902) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2bf6e67b37daac8a87313735e3bd517bfa00207b) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Actual](Actual.lean) and [Stage](Stage.lean) use the original Gram, affine source and sector data from [MovingRatios](../MovingRatios/Actual.lean). Fix a finite selection, a measurable protected set $S$ and the reference configuration $V$. With $C$ its principal covariance, set $p=p_{C^{-1},\beta g^2}$. Write $F_i(z,Z)$ for the insertion times the held density quotient and the complete selected Mayer product evaluated at the transported argument. The finite output label is $i$.

[Exchange](Exchange.lean) uses one integrable majorant on a common neighborhood. [Chain](Chain.lean) proves the inner derivative identities at neighboring points before taking the outer derivative. For every raw ordered word $h$ of length $0\le n\le N$, with $N\ge1$, [Literal](Literal.lean) proves nested regularity and

$$
\partial_h\left.\int_S p(z) F_i(z,Z)\,dz\right|_{Z=V}
=\int_S p(z)\partial_h F_i(z,V)\,dz .
$$

[Estimate](Estimate.lean) includes integrability near $V$ and absolute integrability of the jets. It bounds both $\sum_i\int_S|p\partial_h F_i|$ and the sum of the norms of the signed derivatives by [Limit](Physical.lean), which uses [integralPrice](../GroupedPaths/SelectedGaussian.lean) with the effective parameter $\beta g^2$, row mass two, tail tilt $1/(4K)$, moment order $n$ and prefactor $(D_1+D)^n B$. Here $K$ bounds the real covariance, $D$ is the moving product rate, $D_1$ the insertion rate and $B$ bounds the sum of insertion prices. There is no extra output count. The event is required on $S$ for each prescribed distinct block.

[Hard](Hard.lean) takes $D_1=0$ for bounded decisions on all held links and free positions, measurable at the center. Other insertions require the specified smooth representative and price. The proof treats the returned fixed chart. Extending to the full moving integral, identifying all protectors and seed prices, summing the interacting hierarchy and completing (12.9) remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MovingIntegral
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,360 upstream and 9 local modules use 101 library imports. Replay counted 11,243 constants, 5,353 named roots including 29 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `d9657d25db67490add21167c46e2848d30c76ca5e8cbfeded6324af151c8db27`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
