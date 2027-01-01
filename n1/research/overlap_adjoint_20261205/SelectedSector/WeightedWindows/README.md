# Principal windows with spatially varying derivative weights

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 1 January 2027 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7673d3aecd0ee7ed77bb185b3b7f8992bacb6cc8) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0b101c2efee52dc7511fb793489e25739d931f66) · [Internal AI review](REVIEW.md).

[November §10.4](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Input](../ColumnWeights/README.md) · [All estimates](Estimates.lean) · [Tagged rows](Selected.lean).

## Lemma 10.6 in fixed left coordinates

For the selected precision $A$ and any principal set $O$, write $M$ for the spectral upper bound. At shift $v\ge0$, [Shift](Shift.lean) and [Principal](Principal.lean) invert the matrix scaled by $M/(M+v)$, then undo the scaling. The inverse value carries one factor $M/(M+v)$. Every strictly positive derivative carries $t(M/(M+v))^2$.

For the scaled matrix, denoted by $M(w)$ in [Inverse](Inverse.lean), the center $u$ gives

$$
M(w)^{-1}=M(u)^{-1}
+M(u)^{-1}\big[(M(u)-M(w))M(w)^{-1}\big].
$$

The bracket begins with a difference vanishing at $u$. [Difference](Difference.lean) consequently needs only order $k$ on the moving inverse to prove order $k+1$. Each transfer to the left endpoint uses the preceding edge exactly once. The scalar majorant $Z$ from [Travel](Travel.lean) bounds $\tau(j)^k/\tau(i)^k$ on the edge $(i,j)$ through the prescribed order. For an entry bound $A_{ij}$, [Budget](Budget.lean) replaces it by $Z_{ij}A_{ij}$ while decreasing the Schur rate. The unweighted sum over a finite domain in the smoothness proof never enters the quantitative estimates.

[Physical](Physical.lean) uses periodic midpoint windows of radius $r/20$ and the projected exterior margin $r/25$. [Defect](Defect.lean) uses the exact vanishing inside each column window. The exterior cost in [Locality](Locality.lean) includes $\exp(-3\sigma r/25)$ with $\sigma=\min(\rho,\mathrm{exponent}(\rho,\mu,M,P))/16$ for input Schur rate $\rho$, gap $\mu$ and price $P$. The two endpoint estimates hold for the same column, without a symmetry assumption on the assembled matrix.

With $\widetilde R_0$ the assembled columns, [Compare](Compare.lean) and [Mean](Mean.lean) give the separate errors from

$$
C=\tfrac12(\widetilde R_0+\widetilde R_0^*),
\qquad \bar a=-\widetilde R_0^*j,
\qquad A\bar a+j=-A(\widetilde R_0^*-A^{-1})j.
$$

[Floor](Floor.lean) uses the order-zero price for positivity, also on every principal restriction. The radius test in [Selected](Selected.lean) uses the supplied central upper bound, which can depend on derivative order and polynomial weight. Application at a specified sector radius requires that test at the same radius.

The theorem gives scalar component estimates on one smooth representative of the tagged germ under the [input hypotheses](../ColumnWeights/Physical.lean). It does not construct the uniform lifted kernel prices or the full physical history. Color-block norms, ordered link derivatives, complete dependency supports, ratio chains, integrated regular and forced RG estimates and U1 closure are outside this proof. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the two named Lean compatibility edits in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WeightedWindows
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked the staged compilations with `--audit-stage` and ran the separate kernel driver with trust zero. The 1,003 upstream and 19 local modules use 100 library imports. Replay counted 9,335 constants, 4,259 named roots including 70 local, and 42 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `704d1d6e11eacbb3ca4a6649c815ffeb64c2e294def7dd16f726df267e8db582`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
