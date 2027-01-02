# The literal tree comparison and the single crossing noise in (10.6)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/227ef4a9a10f92d58e51747173a553573acd8912) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b555b2cbb394d760cf475926f9c68f2da95cac7a) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For (10.6), pp. 113–114, take the literal T0 predictor with the [joint box](../JointBox/README.md) of side $P=p+2L$, where $p=2(J+3)L+1$. Suppose $L,J>0$, $0<\delta_Q\le1$, $1/2-20\delta_F^2>0$ and $Cn\ge0$. Take any cell orders for the tree, independent of the predictor orders, any coarse field $V$ and either of the following support conditions.

* The complete joint tag weight is nonzero.
* A product of the original relative likelihoods is nonzero. If the fine link crosses a cell boundary, the selected keys include the site keys of both coarse endpoints.

Use the [tree representative](../TreePaths/README.md) of $U$ for odd $L$. On a field already equal to one on the tree no parity hypothesis is needed for the lifted estimate. The predictor $Q$ uses the original field and the same site and bond tags throughout.

For a stored positive fine link $e$ take the box based at the physical root of its starting cell. Write $F$ for the sum of the plaquette chords in this lifted box, with repetitions. [Sweep](Sweep.lean) and [Paths](Paths.lean) charge a lifted tree path at most once per lifted link. [TwoRoots](TwoRoots.lean) bounds the two paths plus the fine link by $3PF$ in the common comparison gauge. At a crossing, [Root](Root.lean) uses the unit value of each selected frame at its patch root. Thus [Rotate](Rotate.lean) charges both root errors at most $2p(Cn+4P)F$. [Bridge](Bridge.lean) adds the predictor comparison from (10.4). With $\bar V$ the cell copy and $U$ on the tree slice, [Support](Support.lean) gives

$$
r(U_e\bar V_e^{-1})
\le \left[3P+\left(1+\frac{2}{L^4\delta_Q}\right)(2p(Cn+4P)+LP)\right]F+
\begin{cases}
r(V_bQ_b^{-1}) & e\text{ crosses the coarse bond } b,\\
0 & e\text{ stays inside}.
\end{cases}
$$

[Gauge](Gauge.lean) and [Reduced](Reduced.lean) give the same bound for arbitrary input with odd $L$, replacing only $U_e$ on the left by its tree representative. The gauge equals one at each coarse root. [Projection](Projection.lean) and [Physical](Physical.lean) allow $F$ to be replaced by $(2J+9)^4$ times the sum over distinct projected sorted plaquettes, at most $6P^4$ labels. For $P$ at most the fine period, the multiplier can be one.

The estimate is pointwise in the field, tree orders and supported tags. The inequalities alone give neither full interacting large-field estimates nor the uniform physical source hierarchy of (12.9). No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/LiteralTree
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,944 upstream and 18 local modules use 128 library imports. Replay counted 17,685 constants, 7,568 named roots including 46 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `458eed865b9382ebe1e4b13a416bdc4550850bdaaa2b1fe3eff394352b6175df`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
