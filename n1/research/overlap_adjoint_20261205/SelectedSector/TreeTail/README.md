# Shared Wilson tails for link and plaquette excesses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/362ddd820f31d4c5fdf20fbc5b54014d205478fa) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/97b1becf3c59f3bdc6819301d627c78e7a1adcae) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Combine (10.5) and (10.6), pp. 112–114, for one literal transition. Use the [WilsonMoment](../WilsonMoment/README.md) hypotheses, odd $L$, and arbitrary tree orders. Use the [joint box](../JointBox/README.md) at each indicated root, the coefficient of its predictor bound and the [lifted link coefficient](../LiteralTree/README.md). The inputs to the test are just the original field $U$ and the coarse sample $V$.

For a selected set $S$ of positive sorted plaquettes and any additional bond set $B$, use $B\cup\partial S$ with distinct stored keys. For each fine link subtract the lifted curvature term in (10.6) from its link chord, take the positive part, then square. Use the actual tree representative. Let $w_b$ be the maximum over all fine crossings of bond $b$ and zero. For $q\in S$ subtract the lifted curvature term in (10.5) from $r(V_q)$, take the positive part, then square to obtain $f_q$. [Continuous](Continuous.lean), [Peak](Peak.lean) and [Test](Test.lean) prove joint continuity. Write $n_b=r(V_bQ_b^{-1})$ for the noise at one supported tag pair. Then

$$
0\le w_b\le n_b^2,\qquad
f_q\le 4\sum_{b\in\partial q\ \mathrm{occurrences}}n_b^2.
$$

Each positive bond occurs six times over all positive plaquettes. [Residue](Residue.lean) charges the positive remainder to $n_b^2-w_b$. [Union](Union.lean) and [Literal](Literal.lean) give

$$
\begin{aligned}
\max\left\{\sum_{b\in B\cup\partial S\ \mathrm{keys}} w_b,\quad
  \frac1{24}\sum_{q\in S\ \mathrm{plaquettes}} f_q\right\}
&\le \sum_{b\in B\cup\partial S\ \mathrm{keys}}w_b+
\frac1{24}\sum_{q\in S\ \mathrm{plaquettes}}
\left(f_q-4\sum_{b\in\partial q\ \mathrm{occurrences}}w_b\right)_+\\
&\le\sum_{b\in B\cup\partial S\ \mathrm{keys}} n_b^2 .
\end{aligned}
$$

Here the positive part takes the maximum with zero. Write $T(U,V)$ for the middle expression, $t=\beta\kappa>0$ and $Z$ for the one-bond Wilson normalizer. [Average](Average.lean) integrates every supported tag pair against the original joint law. For $a\ge0$,

$$
\int e^{aT(U,V)}P(U,V)\,dV\le
\left(\frac{Z(t-2a)}{Z(t)}\right)^{|B\cup\partial S|},
\qquad
\int_{T(U,V)\ge x}P(U,V)\,dV
\le (\sqrt8)^{|B\cup\partial S|} e^{-tx/4}.
$$

The second inequality uses [Event](Event.lean) with $a=t/4$. By [Witness](Witness.lean), $j$ distinct keys in $B\cup\partial S$ each having a crossing with excess at least $u\ge0$ force $T\ge j u^2$. The witnessing fine link can depend on the sample.

These are excesses above the actual fine curvature costs. Bounding those costs, controlling the interacting source ratio and obtaining the full regular norm of (12.9) remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/TreeTail
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,962 upstream and 12 local modules use 128 library imports. Replay counted 17,814 constants, 7,605 named roots including 37 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `c904ced791ab5b903a178495b9746d63b70de76a86e785a92447623323c2da3f`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
