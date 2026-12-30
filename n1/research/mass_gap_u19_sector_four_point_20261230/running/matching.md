# Both tests from the same six matched fields

This is a paper route to [`Earlier`](Transport.lean) and
[`ShortDistanceInput`](../Short.lean) together. It uses just
one fixed-ratio integration for the lower fields. The separate
[common-schedule route](../schedule.md) to the second input
is also available.

## 1. Hypotheses on the selection

Fix $P$ and a selection $s$ with zero vacuum energy. Keep
the same operators and renormalized fields as in `Tie`,
`FieldOperators` and `LorentzRestored`. Use the following inputs.

1. For the words of centred dimension-three bilinears on
   separated supports the selected Schwinger values are
   those of the common schedule of
   [Older fields, Theorem 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md#L346-L361)
   on the same extracted subsequences. Only two, four and
   eight insertions are needed. For residual mass, the
   identification may instead hold for a massless comparison
   with equal selected readings, as explained in §6.
2. On this common extraction use that theorem, including (c),
   with its stated input results. These include the common
   integral with the fixed-ratio construction and its actual
   renormalization at mass zero. Use
   [Short distance, Theorem 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_short_distance_dec25.md#L66-L136),
   the extension to arbitrary fixed balls in
   [Clustered sectors §5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_clustered_sectors_dec25.md#L358-L385)
   and [Running witness, Lemma 1 and (14)–(22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_running_witness_dec25.md).
   These are results about the **mixture**. No identification
   of the two decompositions enters the hypotheses.
3. On the matched labels the common-schedule reflection is
   the actual adjoint after `read`, modulo its kernel.
   The lifting required here is the one in
   [Schedule operators](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md)
   and [Built.star](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L393-L407).
   The label image of the six matched bilinears has filtration
   level at most six in the doubled numbering.

Require this for every such selection. A further extraction of
the cutoff sequences followed by a further extraction of the
periods is harmless if made inside the original selection.
Its convergent readings are unchanged at each limit. A theorem
on some other extracted functional with the same formal continuum
parameters would not give item 1. The hypotheses retain the
November inputs and common fits of the cited work.

Let $U$ denote the restriction of the matching map to weight
three. Part (c) keeps this subspace at weight three. Equation
(10) of Older fields transfers **all** the relevant separated
centred words, including the adjoint reflections. On the
fixed-ratio side take the two charged columns
$\mathsf G_\infty v_\pm$ of Running (15)–(16), and the four
centred axial columns $v_\mu$. Use representatives of their
$U$-images in the lattice label space. The six images are
fixed for the whole calculation, before any sector decomposition.
Write them as $M_\pm,A_0,A_1,A_2,A_3$ in time-first order.
The spatial axes can be chosen as in
[the spin calculation](../calculation.md), transforming the
vector components with the same spatial frame.

## 2. Normalization before decomposition

Write $a_0$ for the older spacing, $L>1$ for its ratio,
$d=a_q=a_0 L^{-q}$, $f_d(x)=f(x/d)$ and $\ell_d=\log(1/d)$.
Use $h$ for the letter normalization in Short distance.
In any fixed product of such profiles, by Running (14)–(20),
the two kinds of insertions
$$
 d^{-1}\ell_d M_\pm(f_d),\qquad d^{-1} A_\mu(f_d)
$$
tend in joint readings to **free Wick bilinears** with
respective coefficients
$$
 c_m=\frac{a_0^3\pi^2\beta_0}{3 K_\infty h^2},
 \qquad c_a=\frac{a_0^3}{K_\infty^{\rm a} h^2}.              \tag{1}
$$
To see this for more than two insertions, expand the six
columns at level $q$. The coefficients of the charged columns
in units of $h^2 O^{[q]}$ are
$a_0^3\ell_d \beta_0/(K_q\beta_q h^2)$ times a matrix tending
to the identity. This uses the **fixed** $\mathsf G_\infty$
and $\beta_q/\ell_d\to 3/\pi^2$. For the axial ones the
coefficient is $a_0^3/(K_q^{\rm a} h^2)$. The coefficients
are bounded. Apply (5) of Short distance to each term of the
finite expansion. Each removed one-point value in these units
tends to zero by the one-label case and the grid subtraction
in Clustered sectors §5. The remaining subwords stay bounded.
This proves (1) for all the products used here. Keep the entire
finite list of normalized supports fixed in this step.

In particular the constants in (5) of
[Sector Wick](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_sector_wick_dec26.md#L108-L139)
are
$$
 \mathfrak b=3c_m^2/\pi^4>0,\qquad
 \mathfrak a=6c_a^2/\pi^4>0.
$$
The real charged mixing commutes with the interchange of the
two chiralities, by Running Lemma 1. In the convention
$S=C\gamma_0$ the reflection of a spin bilinear $B$ is
$-S^t\overline B S$. It interchanges $CP_+,CP_-$, fixes
$C\gamma_0\Gamma$ and negates $C\gamma_j\Gamma$ for $j=1,2,3$.
Indeed $\Gamma$ commutes with $C$ and anticommutes with
$\gamma_\mu$. In the chiral block basis,
insertion of the matrices of
[the spin calculation](../calculation.md) gives these signs.
[check_limits.py](check_limits.py) checks all six separately.
Thus the following **fixed self-adjoint** labels give [Axes](Axes.lean).
$$
 V=\left(
 \frac{M_++M_-}{\sqrt{2\mathfrak b}},\
 \frac{i(M_+-M_-)}{\sqrt{2\mathfrak b}},\
 \frac{A_0}{\sqrt{\mathfrak a}},\
 \frac{i A_1}{\sqrt{\mathfrak a}},\
 \frac{i A_2}{\sqrt{\mathfrak a}},\
 \frac{i A_3}{\sqrt{\mathfrak a}}
 \right).                                                     \tag{2}
$$
The adjoint requirement is after the reading map.
The axial basis change accounts for the three negative
spatial entries in the older time-axis kernel.

## 3. The polarized pairs and their free limit

Write $D_d$ for the diagonal matrix
$(\ell_d,\ell_d,1,1,1,1)$, as in the original
[LogRunning predicate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean#L162-L185).
For $p,q=0,\ldots,5$ and $z\in\{1,-1,i,-i\}$ set
$$
 W=d^3\big((D_d)_{pp}V_p+z (D_d)_{qq} V_q\big).
$$
The two labels are $W^*,W$. Using $d^{-4}$ in each test
gives exactly the $d^{-1}$ in (1). The factors depend on the
level and are included before evaluating the lattice reading.
The six labels in (2) stay fixed.

Choose $r_k=1/(16(k+1))$, $k\ge0$, and a normalized nonnegative
radial $C_c^\infty$ bump on the radius-$r_k$ ball, obtained by
dilating a fixed such bump. For both $d=a_n$ and $d=a_{2n}$
use the two profiles of [positivity §3](positivity.md) at
dimensionless times $H+1$ and $H+1+g$, where $H\ge0$ is an
integer. The negative profiles are their time reflections.
The supports are disjoint in time by the bounds on $r_k$ and
$H$. The same bump is used at both scales and both sides of
the point bound. These choices give
[`Family`](Schedule.lean) for every finite prefix removed
from the geometric sequences to put them below one. Existence
of such a prefix and both scale ratios are in
[Geometric.lean](Geometric.lean).

Let $u=y-x$ in dimensionless coordinates. In the normalized
basis (2), the two-point limit of (1) is
$$
 K(u)=|u|^{-6}
 \begin{pmatrix}
  I_2 & 0\\
  0 & J\left(2uu^t/|u|^2-I_4\right)J
 \end{pmatrix},
 \qquad J=\operatorname{diag}(1,i,i,i).                      \tag{3}
$$
Indeed the charged kernel before (2) has just the two
off-diagonal entries $\mathfrak b/|u|^6$. The mixed entries
vanish because a charged and an axial bilinear have an excess
of one chirality and the massless covariance pairs opposite
chiralities only. The axial block is Running (21). The
congruence in (3) uses $J$ on both sides because the original
correlator is bilinear. There is also a conjugation of the
coefficients of the first label in a polarized pair.

For the position law of $u$ take the difference of two independent
normalized bumps shifted to the two stated centres. It is
supported within $6r_k$ of $t e_0$, $t=1,2$, by the $4r_k$
shift and the two radii. The integral of
$$
 Q_z(K)=K_{pp}+zK_{pq}+\bar z K_{qp}+K_{qq}
$$
against this probability measure is exactly the first
limit in [`WickLimit`](Pairing.lean). It is independent of the shift
$H$, by common translation. The denominator in
(3) is bounded away from zero on the support. This verifies
the [`Averages`](Kernel.lean) conditions.
[Angular.lean](Angular.lean) and [Density.lean](Density.lean)
give $K(t e_0)=t^{-6}I_6$ and check continuity there.

## 4. Why the reflected square has the required decay

Fix the bump index $k$ and the shift $H$. Apply (1) with
four insertions to
$$
       (\Theta W_1)(\Theta W_0)\, W_0 W_1 ,
$$
where $W_0,W_1$ stand for the two ordered smeared labels
$W^*,W$. In the free expansion those pairings having no
contractions across the two halves give the squared modulus
of the first limit. Indeed the negative block is the
reflected adjoint in reverse order and the two blocks are even.
The product integral separates into independent integrals.
There are four fermion legs on either side. Any pairing
connecting the halves therefore has either two or four
crossings. Each such contraction is bounded by
$C (H+1)^{-3}$ on the product of supports by the massless
propagator. Every remaining contraction between distinct
positive sites or distinct negative sites is bounded by a
constant using $g-2r_k\ge 1-6r_k$. The Wick bilinears have
no self contractions. The number of spin, colour and pairing
terms is finite. All bump masses are one. Taking the real
part, the error in the square is at most $C_k (H+1)^{-6}$.
This estimate is for the **free limit at fixed profiles**.
The short-distance estimate of step (1) need not be uniform
in $H$ or in $k$.

This proves [`Matched`](Transport.lean) under §1.
The Lean steps [WickLimit.smooth](Pairing.lean),
[Smooth.batch](Schedule.lean) and [Earlier.input](Transport.lean)
then give [`RunningInput`](Nodes.lean). The order after the
two lattice limits is $n\to\infty$, $H\to\infty$, $k\to\infty$.

## 5. Supplying the fourth cumulant with the same labels

Invert the charged change of basis in (2). The two resulting
labels are exactly the matched $M_\pm$. In the positive
slots of the [four-point calculation](../calculation.md)
use the alternating labels
$$
          \sqrt{3/\mathfrak b}\ \frac{\ell_d}{d}\,M_\pm
$$
and the dimensionless differences of translated profiles
evaluated at $x/d$. Here there is **no** $d^{-4}$ multiplier
on the profiles. In the reflected slots use the opposite
chirality. Since $c_m\sqrt{3/\mathfrak b}=\pi^2$, formula (1)
gives exactly the normalization of the four-point free kernel.
Use the profile and centering argument of
[the schedule estimate §3](../schedule.md) for the supports
and centering, and §4 there for the independent positions.
For a fixed displacement parameter and fixed bump size,
(1) applies through eight insertions. Thus the corresponding
four-point packets satisfy the limit on the selected
Schwinger values. [grid_iff](../Short.lean) gives the required
finite estimate. This proves [`ShortDistanceInput`](../Short.lean)
under the very same §1. The upper bound of eight is why an
identification of just two-point functions would be insufficient.

The four-point proof may choose another subsequence inside
a given decomposition. Both statements hold almost everywhere
in that same decomposition. Intersect the two full-measure
sets. No assertion that the witnesses use a common subsequence
between the two tests is needed.

## 6. The two mass choices

Older fields concerns mass zero. If using it for a positive
residual mass, the simplest sufficient comparison is
[`Near` on `Xi.corrA`](../Comparison.lean) against that
reference. This gives literally the same selected Schwinger
values for all the needed words. Both comparisons above then
apply to the selected mixture, provided §1 holds. The precise
transfer of the finite estimates is in
[Reference.lean](Reference.lean) and
[the four-point version](../Reference.lean).
[`massless_reference`](Reference.lean) obtains both from
the input [`Sea`](../Sea.lean) to the ordered graph.

There is also a statement just about the terminal vacua.
Whenever the remaining construction nodes have supplied
`FinalNonfree`, [PositiveMass.same_vacua in #2045](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c523d728f443c6dbb6e438d39e7cafeb949d722/n1/research/mass_gap_d01_ordered_mass_comparison_20261230/positive/Strict.lean)
gives a strictly positive trajectory with the same `Vacua`
and a new `IsLatticeLimit`. Keep the entire almost-everywhere
clause `Good ∧ Nonfree` unchanged. Starting at zero mass,
the new common mass can be taken below any prescribed positive
cap at each cutoff. The [separate compilation test](positive.md) verifies both
implications and the transport of all three sector predicates. It does not prove the comparison at
the mass prescribed by [#1628](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628).
