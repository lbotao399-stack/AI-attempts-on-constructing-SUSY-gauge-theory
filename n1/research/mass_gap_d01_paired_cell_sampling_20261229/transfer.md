# From paired cells to the sharp comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

Use [Setting](setting.md).
The estimates are for coefficients in the
original gauge and history integration. Projections
used in the proof do not change that integration.

## 1. Remove only ordinary incidences outside the target

For $p+r=m\le M$ define $W^\circ$ by keeping
the original kernel top and complementary scalar,
and retaining every original incidence of the
possible $f$, but allowing only the **target**
positive block of $Z$ in ordinary-ordinary
incidences. Equivalently multiply the original
centered exterior polynomial by the exponential
of the negative mixed ordinary form on the
complement. This is the finite even-exponential
identity in [Compression §4](../mass_gap_d01_spatial_low_trace_transfer_20261229/compression.md),
with the threshold here equal to $t$.
In particular $W^\circ(I;\cdot)$ is supported
on $V$ in every ordinary argument. The possible
extra minus column comes from $g$ in Setting (1).
Put $T^\circ=\|W^\circ(I;\cdot)\|_2$, the full
Hilbert norm at this bidegree.

Use the cells of [Recovery](recovery.md) on this
tensor. Thus $T^\circ$ is at most twice the
restricted norm there. On the union of the plus
frame spaces and the entire minus space, the
omitted form has Hilbert–Schmidt norm at most
$$
                       B=G\sqrt{J_1(R+k)}                           \tag{1}
$$
by Recovery (2) and the operator bound $q/t$.
Use the exterior identity above in the restricted
norm. Sum first by the triangle inequality over
the bounded number of partial matchings of
ordinary plus and minus positions.

For a matching of size $j$, discard all conditions
on its $2j$ arguments. Their sums then give at
most $B^j$ in norm. The remaining list still
obeys the rules of [Packets](packets.md).
In particular deleting just one member of a double
visit leaves an allowed single in the same frame.
Each term is bounded by
$$
                      B^j H_0,                                     \tag{2}
$$
where $H_0$ is the norm of the **original**
remaining word on these lists, with the same $I$.
There is no independent sum over an unoccupied
cell after the deleted coordinates have been
summed. Each coordinate in a frame with its cell
tag is an orthonormal basis index of the direct
sum. The expansion keeps the full signed smaller
word in (2), including when $p_0=0$.

Under the first rank alternative or for
$R<R_0$ in [Extension](extension.md), (1)
costs at most $C_*$. In the large-rank case
$k\le M+1\le R$ and
$$
             B\le 128\sqrt{J_1}\,\nu^{-3}
                              \frac{\nu^3 D\sqrt R}{32}.
$$
Apply Extension (1) to $H_0$ successively $j$
times. No extra degree above $m$ is needed.
The result is bounded by $C_* H_j$.
Thus in both cases Packets (2) proves
$$
                  T^\circ\le C_* A_I .                              \tag{3}
$$
With fixed $h,G$ bounds and fixed remaining
spatial costs (or a uniform rank bound)
the prefactor in (3) is a constant.

Projecting the ordinary arguments of $W^\circ$
to the target recovers precisely the original
projected word. Projecting **one** minus
argument outside the target with all other
arguments in the target also gives that original
coefficient. A positive mixed pair joining
that argument to an ordinary plus argument
would have to match its height. It can therefore
only pair with $f$. This proves the two
pointwise bounds by $T^\circ$, hence
[Setting (4)](setting.md) after integration.
No norm of a divided low inverse has entered
the argument.

## 2. Full height variation

Take ordinary rows $w_i$ with
$\|w_i\|/\sqrt q\le C_*$, in addition to the
possible actual $f$. The rows may depend
measurably on the same draw. Split mixed
chiralities into their two parts.
Resolve every row, including the mark, by
the distinct heights of the actual original
$|D|$, retaining whole ties. Write $W_{\bf c}$
for the centered word at the ordered tuple
of heights. For at most $M$ ordinary
positions the result is
$$
 \boxed{\displaystyle
 \left[\mathbf1_{\mathcal A}
     \sum_{\bf c}|W_{\bf c}|\right]
   \le
   \begin{cases}
       C_* & I=\varnothing,\\
       C_* L^{-u/8}&I=f .
   \end{cases}}                                                     \tag{4}
$$
Use the corresponding events in Setting.
The following details explain why (3) is
sufficient.

* First consider all ordinary arguments in the
  target, or a single additional high minus
  argument with the mark present. Once the
  ordinary heights have been fixed there is
  at most one possible height for $f$. The
  zero count must fill exactly the kernel
  and each positive count must be even.
  Thus (if viable) the mark either fills the
  missing kernel coordinate or completes
  the only odd positive count. With the
  original sign order the sum of absolute
  values in this one height is the absolute
  value with $f$ unprojected. Additional
  restrictions can only decrease that sum.
  The ordinary tensor blocks are orthogonal.
  Cauchy–Schwarz in the height tuple therefore
  bounds the variation by $T^\circ$ times
  $\prod_i(\|w_i\|/\sqrt q)$.
* At other height tuples expand at high
  ordinary rows only, with the convention
  of [Sharp §3](../mass_gap_d01_rank_free_projected_moments_20261229/sharp.md).
  In detail, partition the ordinary positions
  according to which ones lie outside the
  target. Any such positive row must meet
  another high ordinary row of the opposite
  sign at its height, or $f$. Sum over
  the partial matchings of these high
  positions which leave zero or one
  uncovered, the latter necessarily minus
  with a mark. Keep the unmatched subword
  intact. In the case of no uncovered high
  row it contains $f$ if present. In the
  case of one uncovered high argument the
  subword itself forces its incidence with
  $f$. This expansion counts every term
  once with the original order sign and
  uses no assumption on the gauge
  dependence of the spectral data.
* Each removed high edge has absolute
  sum at most $G(\|w_i\|/\sqrt q)
  (\|w_j\|/\sqrt q)$ by orthogonality
  and the operator norm on its block.
  Removing all restrictions involving
  the assigned high heights gives a product
  bound. Use the preceding target estimate
  on the remaining word. The event and the
  bounds on its spatial costs have stayed
  fixed.

Equation (4) controls arbitrary subdivisions,
different assignments on different slots,
joint scalar multipliers of modulus at most
one, and sharp measurable choices depending
on the draw. It does not take absolute values
inside an individual surviving coefficient
of the exterior low word.

## 3. Positive projected moments

The same proof pays the sufficient inputs of
[the original moment criterion §§3–4](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md).
Use $m'$ labels with arbitrary whole-height
paired bases in the target, with either sign
on each label. Let
$$
         S_{m'}(I)=q^{m'}\sum_{\bf e} P(I,e_1,\ldots,e_{m'})
$$
where a mark now contributes its **complete**
pair, and no retained lines are summed.
By [Sharp §1](../mass_gap_d01_rank_free_projected_moments_20261229/sharp.md), take
two independent copies of the roster. Their
product term in the positive convolution
bounds the squared sum by the squared
Hilbert norm of the doubled tensor. In the
marked case both copies contain the mark,
so the complex tensor has both $f$ and
its partner. The latter can first be
projected to the target since its sign is
plus and the ordinary variables are in
the target. Contracting it as an additional
ordinary row costs $\|f\|/\sqrt q\le P_N$.
This gives
$$
  [\mathbf1_{\mathcal A}S_{m'}(\varnothing)]\le C_*,
       \qquad
  [\mathbf1_{\mathcal A}S_{m'}(f)]\le C_* L^{-u/8}
$$
for $2m'\le M$ and $2m'+1\le M$ respectively.
The cutoff powers $a$ of the criterion in
place of $q$ cost $\beta_N^{m'}$.
In particular $M=7$ suffices for the
two-pair base and three-pair marked
inputs. Equation (4) reaches the four-slot
residual directly with $M=3$.

## 4. Original physical comparison

Use the actual $B,T$ in Setting and the original
measured rows on the admitted domain, with
the bounds of [Sharp §§3–4](../mass_gap_d01_rank_free_projected_moments_20261229/sharp.md).
Telescope at each changed $B$ in the fixed
ordered list. The changed slot supplies the
actual $f$; every remaining row satisfies
the ordinary counting bound. Here and below
take the intersection of the needed good
events over the finite coordinate changes
and the two orientations. Equation (4) gives
rapid variation of the residual at fixed
observing level. It includes arbitrary
unfiltered spectators by expanding all
their heights and summing. A bounded
gauge and history multiplier can be used
separately on every term. The sum over the
finite retained output components at a fixed
observing level costs a fixed constant.

Use the original raw-contact expansion of
[Cuts §1](../overlap_adjoint_20261205/overlap_window_contacts_dec28.md)
**first**. For any raw unit $G_c$ edge its
absolute sum including zero is bounded by
the product of the endpoint norms, hence
by $q C_*$. This is true also for a
difference by bounding the two terms.
Use (4) with the unmarked rows on the
remaining word when the error is on
that edge. When the error is on an
ordinary word use the marked bound there.
Preserve all prescribed equation,
mixed, birth, scalar and incident terms
with their original signs, including
joint mask choices; no new spectral
edge is assigned to a counterterm.
The powers of $q$ dominate the allowed
costs. The finite coefficient prices at
a fixed delayed level can be absorbed by
the [common onsets](../overlap_adjoint_20261205/overlap_window_diagonal_dec28.md)
for the given lists, within the same order
of choices. This gives the sharp comparison
error on the stated events for the
[physical prescription](../overlap_adjoint_20261205/overlap_window_physical_dec28.md).
In particular the original physical height is
$c/a$, with any fixed $b_{\rm phys}>0$
followed by $b_{\rm phys}\downarrow0$.
Neither $q$ nor the broad test threshold
$b$ changes this unit.

No distributional limit of the conditioning
events has been assumed. Passing from this
estimate to the original unrestricted
comparison still requires controlling
the complementary histories in the
weighted physical law.
