# Separated charged pairs with the retained scalar terms included

Use [the physical prescription](../../mass_gap_d01_vanishing_sea_mass_20261229/selection.md)
and the [fixed-period argument §3](../../mass_gap_u1_u07_fixed_height_20261229/README.md)
under their stated hypotheses, including the [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
§§7–16, 48 and 118–127. This is a conditional supply of the hypotheses of
[VisibleTransfer](VisibleTransfer.lean). The cancellation and its margin are proved in Lean.
The short-distance, retained-start and mass-comparison estimates enter as written inputs.

## 1. A finite matrix of separated words

Fix a sufficiently large selected period $d$ first. Fix the observation stage $\sigma$ and
a desired number $j\ge1$ of missed directions. Choose an even number $k$ of weight-three
bilinears so that the number $n$ of centered slots satisfies
$$
                    n=2k\ge12(d/a_\sigma)^4+j .
$$
Use a unit charged spin pair of [Matching §2](../overlap_current_comparison_matching_dec26.md)
and its reflected bilinear, with the color pairing and field order there. Write $e_4$ for
the fourth coordinate vector. In the dimensionless unit ball choose $3k/2$ distinct centers
strictly inside, three choices for each of $k/2$ pairs. At each center place the reflected
and positive tests at displacements $-\varepsilon e_4/2$ and $+\varepsilon e_4/2$.
The reflected spin action includes reversal of the two slots. Use the same spin pair
at all centers. For the left and right placement lists $u,v$ choose one center per pair
independently on each side. Order the bilinears by pairs, reflected first.

For $u=v$, the terms with all contractions internal to their own pair give, by Matching (3),
$$
             z=\left(\frac{3}{\pi^4\varepsilon^6}\right)^{k/2}>0 .
$$
This product has no inter-pair sign since the blocks are even. For $u\ne v$ at least
one pair has no short line at all. For $u=v$ any contraction between distinct pairs
leaves at least two pairs with fewer than two short lines each. Thus outside the
displayed product at most $k-2$ of the $k$ lines are short.

In detail, take $\varepsilon<1$ smaller than half the minimum center distance.
By [Short (4)](../overlap_short_distance_dec25.md) a fixed constant $C\ge1$
bounds each long line and $\varepsilon^3$ times each short line in the spin and color
expansion, including the fixed spin factors. There are at most
$3^k(2k-1)!!$ terms in the reflected component basis, where the double factorial
counts pairings of the $2k$ positions. Indeed each bilinear chooses one of three
colors, and one may contract the reflected spin rows before taking this bound.
The absolute error in any point entry relative to $z$ is at most
$$
 3^k(2k-1)!!\,C^k\left(\frac{\pi^4}{3}\right)^{k/2}\varepsilon^6 .
$$
Take $\varepsilon$ small enough to make this at most $1/(12\cdot3^k)$.
Use translates of an integral-one nonnegative smooth profile at each point,
with disjoint closed supports inside the unit ball. By continuity off the diagonals
choose its support radius small enough to change every entry by at most $z/(12\cdot3^k)$.
There are $3^k$ entries. All derivative norms are now fixed.

## 2. The same matrix at the delayed start

Use the scale $q$ of Short (2)–(5) on each profile $f$, namely
$f^{(q)}(x)=f((x-z_q)/a_q)$ for one common origin $z_q$.
Keep $O^{[q]}$ as defined there, including $a_0^{-4}$ and the inverse lift.
Here $n_F=0$ and $n_\lambda=2k$, so the product multiplier in Short (5) is
$h^{2k}$. Include it in the lists by the same factor $h^2$ per label.
No new field normalization is used. Multilinearity restores the finite test norms.

At fixed $d$ use the proof of Short (5) as in the fixed-period argument cited above.
In particular Short (7) and the change of start are uniform in the period.
The comparison with the cover in (14b) is on each exponentially localized step,
before the free limit in (19)–(20). For this fixed $d$, $d/a_s$ exceeds the required
multiple of $b_s$ throughout the comparison window for large $q$. No image sum of
a massless propagator is taken. Choose $q$ large enough that the short-distance error
is at most $z/(12\cdot3^k)$ in every entry. Hold $q$ fixed hereafter.

1. Use the common microscopic cutoff and the exact map $(C^2)^{-1}C^1$ of
   [Matching (1)–(2),(6)](../overlap_current_comparison_matching_dec26.md).
   It acts on the original weight-three reading vectors after the lift in Short (2).
   Its boundedness and the fixed-$q$ bounds give bounded vectors on the increasing schedule.
   Along the selected microscopic convergence in [Joint limits §2](../overlap_joint_schedule_limits_dec26.md)
   the cutoff error is at most $z/(12\cdot3^k)$ eventually.
2. At a fixed observation level $s$ above the required references, replace the
   microscopic start by a fixed $t>\max(s,\sigma)$. By
   [Limits (1)](../overlap_schedule_limits_dec26.md) the uncut error is bounded by
   $C_{s,d}M_{s,t-1}^{-1/20}$ with the fixed test costs absorbed. The
   [microscopic scalar correction](../overlap_schedule_translations_dec26.md)
   multiplies **both** polynomials as in [Sewing §4](../overlap_joint_schedule_sewing_dec26.md).
   Its finitely many coefficients are bounded at this period. Take $t$ large enough
   for the resulting error to be at most $z/(12\cdot3^k)$.
3. Keep these delayed operators, masks and reference constants. Apply
   [Analytic (5)](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
   to the retained vector at $t$, or at the finer stop with the fixed prefix included.
   Its variation estimate is paired only with retained data. The fixed operator cost
   is bounded by [Products (12)](../overlap_schedule_products_dec26.md).
   Use $m=a\rho$ from [Start (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
   and the finite onsets of [Selection §3](../../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
   The mass error is eventually at most $z/(12\cdot3^k)$.
   This uses the reference constants at a delayed birth. The mass Taylor prescription
   for a microscopic birth is separate, as in
   [Continuations §1](../../mass_gap_d01_common_residual_trajectory_20261229/continuations.md).

Thus for the corrected delayed expectation matrix $G$, writing $1$ for the identity
on placement lists, the six errors give
$$
       |G(u,v)-z1(u,v)|\le E,\qquad E=\frac{z}{2\cdot3^k}.
       \tag{1}
$$
The auxiliary test uses fixed $t$ to study the bare gauge law. Its insertion
does not change that law or require the physical prescription to stop at this $t$ forever.

## 3. Eliminating every removed singleton

By [Products §§2,4](../overlap_schedule_products_dec26.md) every multi-label
counterterm has profile jets at one common position, hence vanishes.
This also holds for the multi-label scalar correction
$D=C-P_N C=P_N K-K$ of [Translations (5)–(6)](../overlap_schedule_translations_dec26.md).
Here $K$ is the logarithm of the physical source polynomial.
[Matching §1](../overlap_current_comparison_matching_dec26.md) establishes the
averaged microscopic vanishing. An individual coarser scalar placement need not vanish.

Collect the deterministic numerical part of each remaining singleton, with its sign,
as a functional of its three choices. Denote the resulting rows for pair $i$
by $p_i,q_i$ on the left and right. The nonscalar part is the masked, ordered
two-slot stencil at $t$. Let $H(u,v)$ be the same expectation with only these
two-slot terms. Expand in the first removed singleton, keeping the original order.
For the other factors use the two-slot part before that position and the full
factor after it. With $F_i,K_i$ the respective expectations of the remaining factors,
$$
 G(u,v)=H(u,v)+
     \sum_{\substack{1\le i\le k/2\\\mathrm{pairs}}}
       \big[p_i(u_i) F_i(u,v)+q_i(v_i) K_i(u,v)\big].
$$
$F_i$ is independent of $u_i$ and $K_i$ of $v_i$. The numerical terms are
independent of spectators, and deletion uses the same draw with that factor
omitted. This gives [visible_subtractions](VisibleSubtract.lean).

For each $i$ the two rows $p_i,\overline{q_i}$ have rank at most two.
Take a unit vector $w_i$ in their common kernel in the three-dimensional
placement space. Thus $p_i w_i=q_i\overline{w_i}=0$. Write
$w(u)=\prod_{i=1}^{k/2} w_i(u_i)$ for the product of its placement coordinates.
With the counting inner product on lists,
$$
 \sum_{\substack{u\\\mathrm{placements}}}|w(u)|^2=1,\qquad |w(u)|\le1 .
$$
Sum first on the deleted coordinate. By (1) and
[visible_cancel](VisibleCancel.lean),
$$
 \left|\sum_{\substack{u,v\\\mathrm{placements}}}
              w(u)\overline{w(v)}H(u,v)\right|
 =\left|\sum_{\substack{u,v\\\mathrm{placements}}}
              w(u)\overline{w(v)}G(u,v)\right|
 \ge z-3^k E=z/2 .
$$
No convergence or uniform smallness of $p_i,q_i$ was used. The vectors may change
with the cutoff. This is [VisibleFamily.signal](VisibleSignal.lean) with $g=z/2$.

## 4. Actual ordered lists and the high error

Expand $H$ in sites, spin and color at $t$. Tag each list by its two placement lists.
Each term has exactly $n$ rows of $B_{t,N}$, with the original masks in the coefficient.
Include the field order factor $\mathrm i^n$ and $(1-m)^{n/2}$ there as in
[the centered identity (1)](proof.md). Keep separate copies of repeated positions.
At fixed $t,d$ all coefficient costs are bounded by Products (12) and the finite
expansion. For the finer plateau stop $s'\ge t$ use $B_{t,N}=B_{t,s'}B_{s',N}$
and [Columns (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/columns.md).
This gives the row and coefficient budget of [VisibleFamily](VisibleFamily.lean)
with $P=C_0(1+N)^M$ at that plateau. Reweighting by $w(u)\overline{w(v)}$
never increases either cost.

Take $b_N=(1+N)^{-\delta/2}$ with the positive exponent of Columns.
In each list subtract the all-low reading from the uncut one by expanding
nonempty disjoint matchings of high pairs, leaving the rest **grouped**.
By [Sharp §§2–3](../../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)
each designated comparison pair costs at most
$$
 C(1+b_N^{-1})(1+N)^{-\delta}\le 2C(1+N)^{-\delta/2}.
$$
The remaining true coefficient has bounded integrated absolute norm and the
comparison error is rapid. Sum the finitely many matchings, lists and entries
at fixed levels. This proves convergence to zero of the integral of
[VisibleFamily.error](VisibleRoster.lean), without taking absolute values
inside the remaining low spectral expansion. Impose the finite onsets for
this error, $b_N\to0$ and [the price (7)](proof.md) at each successive plateau.
[VisibleFamily.support](VisibleSignal.lean) and [visible_selected](VisibleTransfer.lean)
now apply with this same roster.
