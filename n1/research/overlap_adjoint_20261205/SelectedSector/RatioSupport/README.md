# A prescribed site in the ordered ratio expansion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5be11748fc20bfb0348d7af8943115b55046232e) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e8ec7dee83f8a2a825b97123174282147ca12742) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Fix the scalar inputs of [Actual](Actual.lean), a nonnegative cover exponent $\alpha$ and a natural halo multiplier $H$. Write $\sigma$ for the positive [window decay](Band.lean) at order zero, distinct from the kernel parameter. Use the same comparison band as [RatioWords](../RatioWords/README.md). For $c>0$, $D$ fixed, sufficiently small $g_0>0$ and integer $r$ take

$$
\tfrac12(\log((g_0^2)^{-1}))^2\le r,\qquad c g_0\le g,\qquad |\beta g^2|\le D .
$$

## Estimate

For each injected coordinate family, let $S_\gamma$ be the [union](Labels.lean) of projected periodic balls of radius $Hr$ around every coordinate in the full ordered list for the ratio label $\gamma$. Write $d_r$ for the [minimum connected covering number](../OccupiedCover/Minimum.lean). There is a [common envelope](Scales.lean) $p_\gamma$ before positional summation. At every prescribed output site $y$, [Estimate](Bounds.lean) gives

$$
\sum_{\substack{\gamma\\y\in S_\gamma}}
e^{\alpha d_r(S_\gamma)}\sqrt{|\mathrm{coeff}_\gamma|}
\le
\sum_{\substack{\gamma\\y\in S_\gamma}}
e^{\alpha d_r(S_\gamma)}p_\gamma
\le e^{-\sigma r/200}.
$$

Both sums are summable. The original exponent has absolute value at most
$p_\gamma^2(1+\sum_{i\in\mathrm{end}(\gamma)} |Z_i|^2)$ with repeated endpoints counted. The dependence on positions in the quadratic envelope is solely through the ordered jumps, including the terminal Gram factor.

For a list of $n$ coordinates let $J$ denote the sum of its projected jump distances. The [bridge](Bridge.lean) and [tiling](Cover.lean) estimates give

$$
r d_r(S_\gamma)\le n((2H+1)^4+1)r+J.
$$

With $\tau=\sigma/(400(H+1))$, the cost of tracing any hit back to the initial coordinate is at most $\tau(Hr+J)$ in the exponent. [Budget](Cover.lean) charges both jump costs to $\sigma J/4$ for large $r$. [Marked](Marked.lean) sums the remaining chain and [Period](Period.lean) pays the initial coordinate with all $4\cdot3\cdot l^4$ fine-link and color choices per coarse cell. [Physical](Physical.lean) chooses the threshold independently of the period when the scalar inputs are held fixed.

## Scope

A nonzero ordered sector derivative can detect the closed sector. The estimate itself is at order zero. The hypotheses include physical admission, source and geometry costs, policy tests and the tagged mask. Containment of all primitive physical dependencies in the chosen union still needs proof, as do differentiated estimates and summation of the generated connected gas on one interacting history. No U1 grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RatioSupport
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,189 upstream and 21 local modules use 101 library imports. Replay counted 10,430 constants, 4,856 named roots including 63 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `f4211ce4f002082aedf76b25d83e16247eb649c8d5481a55a9ff31fa648cd469`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
