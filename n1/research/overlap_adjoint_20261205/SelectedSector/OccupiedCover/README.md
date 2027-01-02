# Connected occupied support and the prescribed-site integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · overlap-adjoint-20261205, adjoint overlap C17, C18, U1.U03 and U1.U04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/10774669588c70d73a77626b7bca82d01efab0d9) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1e8beea0ea31eb72f60605d31f6b91b29901f125) · [Distinct same-family AI review](REVIEW.md).

## Projection

Use [November Part I](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), p. 44 and (11.7), and [Occupied components §4](../../overlap_occupied_components_dec24.md). On the four-dimensional torus, $d_a$ is the [minimum](Minimum.lean) number of maximum-norm balls of radius $a$ covering the input support whose union is [nearest-neighbor connected](Steps.lean). Take positive integer blocking width $L$, arbitrary block origin, $0<a\le 2b$, and total output halo $Hb$ with integer $H\ge0$.

[Compression](Compress.lean) and [tiling](Tiles.lean) give the [projected estimate](Halo.lean) with $T=(21+2H)^4$,
$$
L d_b\le T(L+d_a).
$$
Here $d_b$ covers the projected support enlarged by the full halo. A test of radius $Hb$ at either endpoint of a read link uses [total halo](LinkMargins.lean) $(H+1)b$ and $T=(23+2H)^4$ instead.

For $d$ slots attached at sites of the input support, let $D$ be the sum of the retained long lengths. Adding the [actual chains](LengthRoster.lean) before projection gives [ComponentBound](ComponentBound.lean),
$$
La d_b\le T\big[(L+d_a+2d)a+2D\big].
$$
For $La\ge b$ this yields $d_b\le T(1+d_a/L+2d/L+2D/b)$. Every additional test, covariance dependency, tag, repair read and lifted hull must be located in the assigned support.

## A prescribed site

Let $t$ count the old covering balls and the attached chain balls. For $\delta\ge0$ and $2\delta T\le L$,
$$
\delta d_b\le\delta T+t/2.
$$
An output hit fixes the [fine anchor](DistancePrice.lean) within distance $L\left[T(2b+1)+1\right] (t+1)$ of the chosen block corner. At each fine anchor the [regular and forced bounds](Budget.lean) give $\eta=\eta_r+\eta_f$ on the same field, provided the assigned root lies in its support and the cost per slot is at most one. [Summing](HitSum.lean) the shells with the factor $e^{\delta d_b}(1+t)^j$ costs
$$
e^{\delta T}\big(2L[T(2b+1)+1]+1\big)^4\eta
\sum_{\substack{t\ge0\\\mathrm{cover\ counts}}}(1+t)^{j+4}e^{-t/2}
$$
for each fixed integer $j\ge0$. The fourth power counts anchors. The bound is independent of the period. The [unrooted summability argument](FullPrice.lean) uses finite volume.

[Physical](Physical.lean) uses the [retained-path](../RetainedPaths/README.md) assumptions with unit cover exponent, $h\ge r^3$, `widthCost` at most $r^3$, and $\alpha a\ge\max(8,1+\lceil2\log(r^2)\rceil)$. Set $r^2=L$ to identify the analytic and integer blocking scales. At every site and moment, [Measure](Measure.lean) retains the [quarter exponent](Spare.lean), the same selected chart, owner product and Gaussian integral price, and recovers the signed sum at each exterior output. [Separate field suprema](UniformHit.lean) require individual coefficient majorants with their own anchor bound.

The original regular and forced lists, their locality and differentiated bounds, eligibility and connected returns remain to be constructed. No grade is requested.

## Reproduction

Use Lean 4.32.0 at `8c9756b28d64dab099da31a4c09229a9e6a2ef35` with Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` built in the project's `.lake/packages/mathlib`. Supply a new private stage.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/OccupiedCover
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and a separate rebuild in an empty stage both checked 298 pinned upstream modules and 36 local modules at trust zero with fatal warnings. The individual and joint reports agree on 1,543 names including 130 local names, SHA-256 `75f007d69db91786610c37474c3196262172b91060c9677228b396fdeadd52b5`. The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. The kernel replay over the library base accepted 4,424 constants with all 1,543 names present, skipping 30 generated partial recursors.
