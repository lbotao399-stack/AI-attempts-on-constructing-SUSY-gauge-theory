# Projected paired moments and unrestricted sharp heights

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/401ff31e12cc2f579e0b2ba52b2d1dea205c90a4).
[Projected moment criterion](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md)
from [PR 1502](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1502).
The new results below are conditional on the indicated spatial
inequalities. No grade change.

## 1. Positive moments with no loss in rank

Adopt [Blocks §1](blocks.md). Take $m$ ordinary chiral
labels, each with its own paired orthonormal basis
$\mathcal E_i$ of first-coordinate rows of a spectral
subspace of $E$ in that chirality. Distinct labels can
use the same subspace, unrelated bases or overlapping
collections of entire heights. Use the original signed
complete-pair source $P$ with **empty** output, as in
[Square §1](../overlap_adjoint_20261205/overlap_division_square_dec24.md).
For $I=\varnothing$ or the complete pair of $f$, define
$$
     S_m(I)=q^m\sum_{e_i\in\mathcal E_i}P(I,e_1,\ldots,e_m).
$$
Here a marked $S$ takes the complete pair. A marked scalar
tensor $\mathcal T$ or $\mathcal U$ of
[Sampling](sampling.md) still takes just **one** complex
discrepancy row. Include repetitions across labels.
For $2m\le m_0$ in the unmarked case and $2m+1\le m_0$
in the marked case we obtain
$$
 \boxed{\quad
 [\mathbf1_{\mathcal A}S_m(\varnothing)]\le C_* ,\qquad
 [\mathbf1_{\mathcal A}S_m(f)]\le C_* L^{-u/8}.
 \quad}                                                            \tag{1}
$$
When the spatial costs and $G=q/t$ are uniformly bounded,
the unmarked right side in these $q$ units is a **constant**
independent of $N$. In the $a$ units of the
[projected moment criterion §§3–4](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md)
multiply both bounds by $\beta_N^m\le P_N$. In particular
polynomial spatial costs deliver the polynomial base and
rapid marked condition in that criterion. More generally
the subexponential costs still give the rapid comparison
by the displayed exponents. For a four-slot word, $m_0=7$
suffices for the new two-pair base and three-pair marked
moments, including exact kernels. Direct scalar comparison
in §3 needs only three ordinary arguments for that word.

To prove (1), let $A$ and $B'$ be **independent tuples**
of first coordinates for this same roster. Use separate
labels for both copies, including when rows coincide.
Use [Variation (1)](../overlap_adjoint_20261205/overlap_division_variation_dec24.md)
on the doubled list. Read the coefficient of degree one in
every ordinary label variable. In the marked case add one
label for $f$ and read degree **two** in it. On the right
side the choice putting all of $A$ into the first factor
and all of $B'$ into the second contributes
$$
                         P(I,A)P(I,B').
$$
Both factors receive the complete mark when present.
All other terms are nonnegative. The left side sums
squared absolute scalar words on one complex row choice
per ordinary label and both distinguished rows in the
marked case.

Sum over $A,B'$ and their complex coordinate choices and
multiply by $q^{2m}$. This gives a lower bound by $S_m(I)^2$
for the squared Hilbert norm of the doubled scalar tensor.
The change to independent ordinary bases is unitary in
each argument. Projecting to smaller subspaces is contractive.
The resulting sum is basis independent, also directly by
the invariant paired wedge for $S_m$. There is no height
multiplicity or trace factor in taking the square root.

For the mark call its partner $f'$. In the doubled tensor
all ordinary rows are in $E$. A high component of $f'$ could
only pair with the other mark, which has the same sign.
A high component cannot enter the kernel top either. Thus
$f'$ can first be projected to $E_+$, then realized by
contracting one further ordinary argument with $f'/\sqrt q$.
Its norm costs at most $P_N$ by
[Defect (1)](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md).
For a roster with $v$ plus and $w$ minus labels this proves
pointwise
$$
 S_m(\varnothing)\le\mathcal T_{2v,2w}(\varnothing),\qquad
 S_m(f)\le(\|f'\|/\sqrt q)\,\mathcal T_{2v+1,2w}(f).
$$
See [Duplicate.lean](Duplicate.lean) for the finite sums.
Apply [Sampling (1)](sampling.md) and
[Blocks (1)](blocks.md). This also handles $m=0$,
where $S_0(\varnothing)=p_0$. No pointwise $p_0$ was
divided out. The proof does not use the additional
trivial-center parity omissions.

## 2. Height variation with one free high argument

Consider a displayed scalar word at fixed $s$. Apart from
$I$ use ordinary rows $w_i$ of definite chirality with
$\|w_i\|/\sqrt q\le C_*$, possibly depending on the draw.
Split mixed rows into their chiralities. For each row use
the original projectors $E_c$ onto **whole** distinct heights.
The following two pointwise bounds on absolute variation
are consequences of the tensor norm.

* If every ordinary argument is in $E$, the sum over its
  independent heights of the absolute values of the scalar
  words is at most
  $\mathcal T_{p,r}(I)\prod_i(\|w_i\|/\sqrt q)$.
* If exactly one ordinary argument is in $1-E$, with sign
  opposite the discrepancy, and the mark is present, use
  $\mathcal U_{p,r}(f)$ instead.

In both assertions sum **also** over the independent
height of $f$ when present. To see this, for fixed heights
of the ordinary arguments, a nonzero term must fill every
kernel position and have even multiplicity at each positive
height. Thus the mark has at most one possible height,
by [the criterion §1](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md).
If it must fill the last kernel position, its height is zero.
If the kernel count is full, it must complete the sole odd
positive count. Any further sign mismatch gives zero.
Consequently the absolute sum over this extra height is the
absolute value with the mark uncut. For the remaining height
sum apply Cauchy–Schwarz to the mutually orthogonal tensor
blocks of the coefficient and the ordinary product vector.
This uses the complex Hilbert dual, and is valid for every
choice of rows, repeated height and singular stratum.

## 3. All ordinary arguments may have high components

Allow up to $m_0$ ordinary arguments. For the full centered
scalar word use all sharp heights on all slots, including
the discrepancy. Then
$$
 \begin{aligned}
 \left[\mathbf1_{\mathcal A}
    \sum_{\mathbf c}|W(w_1 E_{c_1},\ldots,w_m E_{c_m})|\right]
        &\le C_*,\\
 \left[\mathbf1_{\mathcal A}
    \sum_{c,\mathbf c}|W(f E_c,w_1 E_{c_1},\ldots,w_m E_{c_m})|\right]
        &\le C_* L^{-u/8}.                                         \tag{2}
 \end{aligned}
$$
The first bound is uniform for bounded spatial costs, $G$
and normalized row norms. In particular it is independent
of the total positive rank below $t$ and of the rank below
$b$. The estimate is for the variation of the **full**
scalar coefficient.

To prove (2), split the ordinary arguments into low and
high at $t$. For fixed height labels, expand only the
ordinary high arguments. None can hit the kernel or any
ordinary low argument. An ordinary high pair must have
the same height and its entire absolute sum costs at most
$$
    \sum_{c\ge t}|w_i E_c X w_j^T|
                  \le G(\|w_i\|/\sqrt q)(\|w_j\|/\sqrt q)
$$
by orthogonality on the two sides of the mixed block.
With the inclusive endpoint convention use $c>t$.
For an even number of high arguments all must pair among
themselves, since at most one can be paired to the mark.
What remains is the first case of §2. For an odd number
there must be a mark, and exactly one high argument of
opposite sign must remain with it. Group the expansion by
that index and the pairing of the other high arguments.
The remaining coefficient is the full word on that one
high argument, the mark and all low arguments, since this
high argument has no other possible partner. This is
precisely the second case of §2. Each grouping preserves
the exterior order up to sign. Thus no high inverse entry
involving $f$ was charged on its own. There are only
finitely many high pairings at the fixed order. Now use
[Sampling (1)](sampling.md) followed by
[Blocks (1)](blocks.md).

This proof allows masks bounded by one, with joint restrictions
on all slots, ties and gauge-dependent Borel sets. One may
also display each of the fixed number of remaining actual
$B$ output rows, and bound a retained array by summing its
scalar coefficients. Increase $m_0$ to include these
arguments. Unfiltered spectators follow by expanding their
spectral resolutions. No spatial hypothesis on the individual
high eigenvectors or on the observation rows was used.

## 4. Scope for the original comparison

Telescope $B-T$ at one position at a time in a fixed
centered word. Check the spatial tests for the sign
of the changing position. All other $B,T$ and the given
measured rows satisfy the required row bounds. Equation
(2) pays the absolute variation of the residual with the
original ordered signs, on the same gauge and history.
Fixed bounded physical coefficients can multiply it.

For raw unit contacts first make the original bare expansion
of [Frames §4](../mass_gap_d01_separated_low_frames_20261229/frames.md).
Each $G_c$ edge has absolute sum bounded by
$\|w_i\|\,\|w_j\|\le q C_*$, also when one row is a
discrepancy, by [Edges (4)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md).
If a contact consumes the discrepancy, use the unmarked
part of (2) on the remainder. The factor $q$ is rapid
after all the allowed costs. Otherwise use the marked
bound. This does not supply an estimate for arbitrary
divergent contact multipliers. Use the original common
delayed choice for fixed physical coefficients.

The [full detector criterion](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-stable-full-physical-B-low-detector-all-projected-moments-dec29.md)
and its [mixed high extension](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-stable-full-low-detector-mixed-high-sharp-composite-residual-dec29.md)
assume an injective actual $B$ on the full low space at
fixed resolution. Here no such rank bound is imposed.
[Spatial inverse-square tests](../mass_gap_d01_growing_rank_spatial_tests_20261229/words.md)
control a different class of cyclic spans. The present
test allows concentration at arbitrarily small radii
provided that the specified **subspaces** retain some mass
away from every allowed union. Its cost is the wider
opposite window and the uniformity over linear combinations.
The estimates can be combined on a measurable union of
events by splitting the bracket.

What remains is a source-weighted estimate on the uncovered
fields of the original law, or another argument controlling
their residual. The present result supplies neither the
occurrence of the spatial test nor absolute disappearance
of a physical bottom propagator. No assertion of the
unconditional XuGap mass-gap statement follows.
