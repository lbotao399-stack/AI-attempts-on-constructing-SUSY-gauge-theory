# Counting separated ends on cycles of grid paths and signed rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **7a3d0c13f28a10676cedc8ef61ead951d0fb5512**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Paths §1](overlap_folded_means_dec24.md)
  **9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db**.
* [Lift §1](overlap_antiperiodic_tags_dec25.md)
  **fdafd97543cebdd16c0a437fedc72612c0d62d51**.
* [Rays §2](overlap_radial_target_dec23.md)
  **fe62ebd99083b63c2e4155ee54bd737d0ebcec7b**.
* [Table §§1–2](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Ends §§1–3](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Transport §§1–2](overlap_breaking_rays_contacts_dec28.md)
  **f49dbe7b9e69e638c3c9f44890d7ba02c853df76**.
* [Schedule §1](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.

## 1. Terminal sites and turns

Let $a=a_N$ be the spacing, $y=x_N$ the running inverse coupling
and $M_0=\lceil a^{-1/4}\rceil$ the number of equal steps of a
fermion ray. Keep a fixed number of variable paths. Their *own*
terminal sites determine their paths, after choosing types, widths,
anchors and any fixed alternatives. Use the common compact lift
of Lift §1 at a sufficiently large fixed selected period. In
particular no two points of these paths separated by a period
translate can approach within $10\lceil y^6\rceil$ bonds using
that translate. All distances between these paths can therefore
be tested in the common lift for this accuracy.

Use nested trees at any allowed widths, including the one-site case,
the four and six runs at fixed positive widths and the rounded
fixed-anchor rays of Rays §2. A turn in this calculation can be any
run end, including either end of the whole path. Extra subdivision
at a ternary place, a step of a ray or a run of length zero only
enlarges the list.

With a terminal site fixed, there are at most $C(1+y)^C M_0$
turns. For an arrow $i\to j$ require the terminal site $z_i$ of
path $i$ to be within $10\lceil y^6\rceil$ fine units of some turn
of path $j$. The indices are different. A fixed target is also
allowed, with at most $C(1+y)^C M_0$ prescribed ends. After fixing
the target there are at most $C(1+y)^C a^{-1/4}$ choices for the
source site. These are the arrows of Ends §1. For a cycle of $s$
different paths, $s\ge2$, we have

$$
 \begin{array}{ll}
  \text{all cycles of the given labels}
    & C(1+y)^C a^{-4-(s-1)/4},\\[2pt]
  \text{cycles of physical diameter at least }\lambda
    & C_\lambda(1+y)^C a^{-s/4}
 \end{array}                                                       \tag{1}
$$

as upper bounds on the counts, for each fixed $\lambda>0$.
The diameter refers to the terminal sites, in the maximum metric.
The first line drops one arrow and chooses its source freely.
The second line uses the actual dependence of each turn on the
terminal site. An independent choice of the corner for every site
at a shrinking width would give an incorrect count.

## 2. A ray must move backwards in at least one coordinate

Follow a cycle in arrow order. The displacement for one step goes
from within $10\lceil y^6\rceil$ bonds of a turn to the terminal
site of that target. For a grid this displacement is nonnegative
in every coordinate up to the indicated error, since all runs from
the lower corner are positive. If the diameter is at least $\lambda$,
some coordinate has range at least $\lambda$ in physical units.
The sum of the decreases in that coordinate in going around the
cycle is at least $\lambda$. For sufficiently small $a$ at least
one arrow therefore uses a ray turn with decrease at least
$\lambda/s$. In this assertion the decrease includes the error
in the arrow. The actual turn is at distance at least
$\lambda/(2s)$ from its terminal site.

Fix every turn index for this cycle, including the step and coordinate
of a ray run. Along a ray from the fixed anchor $Y$ to terminal site
$z$ in fine units, each coordinate of that turn is

$$
        (1-\theta)Y_j+\theta z_j+e_j,\qquad |e_j|\le 2 ,
$$

where $\theta$ is either $k/M_0$ or $(k+1)/M_0$ on step $k+1$,
$0\le k<M_0$. The bound allows the time-plane offset by taking the
origin at a fine site. The parameters on the four coordinates
differ by at most $1/M_0$. The diameter of the fixed lift gives
a bound $D$ on all physical anchor-to-site distances. For the ray
just found, **every** coordinate thus has
$\theta\le1-\lambda/(4sD)$ eventually. If no such turn index occurs,
the fixed choices give no cycle in the second line of (1).

## 3. Rounding on the other arrows

Fix one coordinate in fine units. For the nested tree of side
$h$ in bonds the entry of a run end is the coordinate of the
terminal site rounded down on a grid of step $p$ equal to one
of the ternary places, $1\le p\le h$. Indeed after a digit is
read all smaller digits on that axis are still zero. The lower
corner is the rounding at step $h$. Use the given common grid
origin, with the floor rule also for negative coordinates.
Each entry is on this grid and differs from the terminal coordinate
by at most $p$.

For a four-run path a coordinate is the lower corner or the
terminal coordinate. For six runs the only additional possibility
is the lower corner plus the positive part of the offset minus
$P=\lceil\beta_{\rm bare}^{14}\rceil$. This differs from the
terminal coordinate by at most $P$. Here $\beta_{\rm bare}$ is
the bare inverse coupling and $P$ is polynomially bounded in $y$.
Use step $h$ for a corner, step one for a terminal coordinate,
and an additive polynomial error for this extra possibility.
The list of turn indices specifies which of these rules is used.
Rounding a coordinate does not use any other component of the
terminal site.

Write $p_*$ for the largest rounding step in this coordinate over
all arrows, using one if none occurs, and $B=C(1+y)^C$ for the
combined polynomial error including the witnessing distance.
With the turn choices fixed, each arrow now says that its source
coordinate is its target coordinate times a fixed slope in $[0,1]$,
plus a fixed intercept, up to $B+p_*$. On grid arrows the slope
in this estimate is one. On ray arrows the affine expression in
§2 applies. Composing around the cycle gives, for each starting
coordinate $x$,

$$
       |(1-\theta_*)x-b|\le s(B+p_*),
       \qquad 0\le\theta_*\le 1-\lambda/(4sD) ,                   \tag{2}
$$

where $\theta_*$ is the product of the slopes and $b$ is fixed.
This gives an interval of length $C_\lambda(B+p_*)$ for each $x$.

If $p_*\le B$ choose one starting coordinate in this interval.
Otherwise start at the **source** of a rounding arrow of step
$p_*$. Its coordinate must be within $B$ of the grid of step
$p_*$. Only $C_\lambda$ grid points can meet the enlarged interval
in (2). Either way there are polynomially many starting choices.
Follow arrows backwards. With the target coordinate known, a
specified run end gives only polynomially many source coordinates,
even at a digit discontinuity. The product of the four coordinate
bounds remains polynomial. Finally the fixed turn indices can be
chosen in at most $C(1+y)^C M_0^s$ ways, proving (1).

For several cycles use these counts on each, and sum all vertices
outside cycles from the leaves towards their targets. The constants
can depend on the fixed list. Nothing in (1) assumes independence
of transports or changes the signed integration used for the
witness test.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
