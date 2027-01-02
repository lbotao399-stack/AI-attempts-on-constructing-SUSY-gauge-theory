# Ordered link derivatives of the selected Gaussian data

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 1 January 2027 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/28924cbb9e556d4a110ea99e78d7371cb89da1c0) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4009c718e7e2fc4294f20fec67e05f37087ab3f2) · [Internal AI review](REVIEW.md).

[November §10.4](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Physical theorem](Actual.lean) · [Bounds](Results.lean) · [Fixed coordinates](../PhysicalBlocks/README.md).

## Successive derivatives

[Flow](Flow.lean) applies the outermost derivative first in the list. With $h_1,\ldots,h_j$ the listed generators and $s_1,\ldots,s_j$ independent real parameters, the field at a link $e$ is

$$
\exp(t s_j h_j(e))\cdots\exp(t s_1 h_1(e))V(e).
$$

Each exponential uses the original [link map](../HeldChart/Direction.lean). [Parameters](Parameters.lean) checks the order without commuting any factors. [Chain](Chain.lean) proves the outer derivative exists and the inner derivatives exist along a neighborhood of its scalar parameter. [Evaluate](Evaluate.lean) then applies the full mixed derivative to unit coordinate vectors. Repeated directions are allowed. [Support](Support.lean) uses the zero germ to obtain the closed sector inequalities from any nonzero successive derivative. The list used to detect support can differ from every list used to estimate the rows.

## Endpoint weights

The inputs have component sup norm at most $W\tau_P(o,e)$, with $\tau_P(o,e)=(1+d_L(o,e))^P$. The flow supplies $t$. Applying this theorem to a distinct direction scale $t_0$ requires $t_0\le Wt$ and division of the raw directions by $t>0$.

Fix a projected initial endpoint $x$. [Chart](Chart.lean) substitutes the scaled logarithm of the ordered product into the complete chart with weight $\tau_{PN}(x,e)$. It recovers the actual ordered field on a common neighborhood of zero. For $j\le N$, [Pullback](Pullback.lean) uses

$$
\frac{\tau_P(o,e)^j}{\tau_{PN}(x,e)}
\le \tau_P(o,x)^j\frac{\tau_P(x,e)^j}{\tau_P(x,e)^N}
\le \tau_P(o,x)^j .
$$

[Motion](Motion.lean) adds the angular velocities before taking the logarithm. The factor $t^{-1}$ cancels its single factor $t$. [Compose](Compose.lean) applies the composition bound to the centered matrix entry at positive order. The force retains $t$ at every order. [Assemble](Assemble.lean) uses the same positive representative for all endpoint bounds by equality of germs. The endpoint changes affect the estimates only. The tagged matrix and source remain fixed.

[Interval](Interval.lean) gives (10.17) on the full color blocks and all principal link sets with every crossing row. [Windows](Windows.lean) gives (10.18)–(10.23) for the physical midpoint roster. The shifted inverse gains two factors of $M/(M+u)$ at positive order. The covariance uses the symmetric average. The mean uses the negative transpose of the original assembled columns. The radius test is independent of order and direction data at fixed physical inputs.

The physical channel, geometry, selector, policy, lifted kernel, sampling, mask and scale hypotheses remain in [Actual](Actual.lean). Hard decisions are held fixed. This argument does not generate those inputs over the common history or integrate the interacting hierarchy. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the two named Lean compatibility edits in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/OrderedLinks
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked the staged compilations with `--audit-stage` and ran the separate kernel driver with trust zero. The 1,036 upstream and 21 local modules use 100 library imports. Replay counted 9,553 constants, 4,376 named roots including 73 local, and 45 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `e544c42e92aa7d8c5d5eaf5b0c5f09775165515124d77f2d257913ac3d95bfa3`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

The separate empty-stage rebuild through [WeightedWindows](../WeightedWindows/README.md) matched the staged inventories and report fingerprint for 1,022 modules, 9,335 constants and 4,259 named roots. The two subsequent extensions were checked by staged replay.
