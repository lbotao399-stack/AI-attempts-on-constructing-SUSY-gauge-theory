# Running maxima under literal blocking and the massless finite law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f00ff867247caf7cb50899f33072050ecc163d23) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9b66cfed3ed60b692d54fa07f84c52d8666a828b) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Take any nonempty finite path built by iterating the proved constructors from literal transitions. Retain every intermediate field. The abstract law alone does not identify its maximum with actual prefixes. At each transition use the hypotheses of [TreeTail](../TreeTail/README.md), including odd block length and positive $\beta\kappa$. Subtract the logarithm of the one-step exponential bound. For $T$ the joint excess of that transition the gain is

$$
\frac{\beta\kappa}{4}T(U,V)-
\log\left((\sqrt 8)^{|B\cup\partial S|}\right).
$$

[Literal](Literal.lean) proves the one-step estimate. [Predictable](Predictable.lean) chooses between tests with the same transition on any measurable event in the input. [Extend](Extend.lean) appends a literal step using a measurable read of the recorded history. Thus the tested sets can be chosen by finite branches from past observations.

Use $p$ for the product density, $a$ for the sum of gains and $h$ for the largest sum over nonempty prefixes. The integrals below use the product reference measure on complete histories with fixed initial field. For real threshold $t$, [Law](Law.lean) keeps the terminal gain on a miss and pays exactly the threshold on a hit. The key concatenation identity is

$$
\operatorname{cap}(t,u+r,\max(v,u+s))=
\begin{cases}
t & t\le v,\\
u+\operatorname{cap}(t-u,r,s) & v<t ,
\end{cases}
$$

where $(u,v)$ and $(r,s)$ are the terminal gains and maxima of the two pieces. [Mass](Mass.lean), [Compose](Compose.lean) and [Tail](Tail.lean) give at every finite depth

$$
\int p=1,\qquad
\int p\exp(\operatorname{cap}(t,a,h))\le 1,\qquad
\int_{h\ge t}p\le e^{-t}.
$$

At even microscopic side $n\ge2$, positive spacing and nonnegative microscopic coupling, [Vacuum](Vacuum.lean) gives the same last bound after averaging with the normalized massless vacuum. [Source](Source.lean) preserves the full numerator for every finite request with bounded Borel rows. For its undivided massless word $W$ including the gauge density, original partition $Z_0$, and any measurable event $F$ forcing $h\ge t$,

$$
\left|\frac{\int_F pW}{Z_0}\right|
\le e^{-t}\frac{\int |W|}{Z_0}.
$$

There is no factor counting scales. The subtracted curvature costs and the absolute source ratio still require control. The all-scale interacting hierarchy and (12.9) remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PathMaximum
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,974 upstream and 14 local modules use 128 library imports. Replay counted 17,977 constants, 7,641 named roots including 36 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `d4578ef81d773595e2551865d69f2575708891de146e53c85d4f2fbdd47f4349`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
