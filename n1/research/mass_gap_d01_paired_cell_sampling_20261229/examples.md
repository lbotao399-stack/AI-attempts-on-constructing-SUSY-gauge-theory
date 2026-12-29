# What the sampling tests admit and miss

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

## 1. Exact small models

The following are models of the finite sampling problem.
They establish distinctions between the tests. They
do not specify the law of the gauge links.

* Take arbitrarily many quaternion lines on separate sites
  spaced by more than $128h$, one per site. Decrease $h$
  as needed. Every ball in [Setting (2)](setting.md)
  sees at most one and its first eigenvalue is one at
  a site. The test holds. A rule requiring escape of
  every vector from a ball fails on each of the lines.
  The exterior top of any one of them is a two-slot
  alternating tensor. Its norm on distinct sites is zero,
  whereas the paired sampling of [Packets](packets.md)
  gets the full norm. The same statement holds on the
  exterior product of many such tops, at the corresponding
  order.
* Put two orthogonal quaternion lines in different colors
  at one site. Their joint four-slot exterior top has
  nonzero norm, zero on the lists allowing just one
  designated line per cell. Both of the single-line
  tests fail. The positive side of a square with both
  double labels has **two** complete sources at this site.
  Bounding both via a nearest-earlier weight alone
  would lose $a^{-2}$ on that side. If the site is
  in $H_1$, [Collision (1)](collision.md) instead has
  a gain on that sum. If even three such orthogonal
  lines are supported there, [Several (1)](several.md)
  still passes when the site is in $H_1\setminus H_2$
  and there are no other directions in the ball.

## 2. Absolute and exterior tests are different

Keep sites separated by more than $128h$. Take
one unit line supported at a center. Use an orthogonal
color for the next unit line throughout, with squared
mass $\alpha$ at that center and $1-\alpha$ elsewhere.
All the following mass matrices on a ball are diagonal.

* Take $\alpha=\delta/2$ and concentrate the remaining
  mass at a second site. The local second eigenvalue is
  always at most $\delta$. Yet on a union of balls
  covering the two sites the right side of
  [Variants (1)](variants.md) is zero. The central
  restriction has quaternion rank two.
* Take $\alpha=63/64$ and distribute the rest equally on
  $2M+4$ further sites. The absolute test fails. For any
  allowed union containing the center at least half of
  the second line's tail remains. Remove the central
  first line on balls containing the center and the only
  local direction on each other occupied ball. Then
  Variants (1) holds with $\Gamma=16$. This bound uses
  the whole span, since the tail is orthogonal to the
  first line also after restriction.

Both tests allow $\mathbb H g$ to be the one concentrated
direction on a marked draw. Omitting it from the test
on $V$ can omit the second direction in the first
counterexample.

## 3. A microscopic sufficient input for the energy labels

For instance, use all faces meeting the graph ball
of radius $8b_N$ about $x$ for $\mathcal B_x$ in
[Collision](collision.md). For $j=1,2$ consider
the following sufficient test. A graph ball of radius
$R\le b_N/100$ centered at $z$ is within this
neighborhood in the sense that all faces meeting
$B_{5R}(z)$ are in $\mathcal B_x$ for every $x$
in the smaller ball. Suppose the low vector inputs
of [Cores §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/64110ee22339ae444bc34b7de48da78f66128b60/n1/research/mass_gap_d01_localized_overlap_energy_20261229/cores.md)
hold there with their common smallness bounds.
For $j=1$ use one chirality. For $j=2$ use both,
with their common center and radius. Conditional
on that deterministic energy estimate, the lower
limit is $j\,64\pi^2/81> S_j$ on the actual strong
faces in the larger ball. Thus the smaller ball
is contained in $H_j$ eventually. One can also add
the resulting estimates on disjoint face sets
within a common $\mathcal B_x$. Counting two
vectors of the same sign on overlapping faces
does **not** justify adding their energies.

This last observation uses
[the separate energy analysis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1592)
only as an optional supplier. Neither the fixed-site
estimate nor the conditional sampling theorems
require that lower bound. They use measured plaquette
energies directly. In particular these arguments leave
open concentration at intermediate physical radii,
multiple directions with insufficient energy,
and possible concentration of a linear combination
involving the uncut mark column. Knowing that each
individual height is spread need not imply the
stated bound on the entire span.
