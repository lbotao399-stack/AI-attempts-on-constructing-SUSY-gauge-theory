# The fourth cumulant in almost every sector

The question in [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8201540792)
is about [`Programme.CumulantSectors`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean#L415-L435).
The conclusion quantifies over each zero-energy selection and
**every** decomposition satisfying [`Decomposes`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean#L66-L93).

## 1. The gap in an argument using only a first moment

With equal weights, mix a centred normal law of variance one
and a centred normal law of variance three. The second moment
of the mixture is two, the fourth is fifteen. Its fourth
cumulant is three, although both component cumulants vanish.
In the field problem, the mixture's fourth cumulant alone
also leaves a covariance of the two-point readings between
sectors. We control that covariance by controlling the seven
readings separately in mean square.

## 2. Compact tests and the reflected square

Fix $T$ and a decomposition $D$. Write $w_T(l)$ for the
vacuum expectation of the ordered finite list $l$ of labels
and complex-valued compact test functions on real spacetime.
Write $w_a$ for the same expression in the sector $a$.
The list $l^*$ reverses order, stars the labels and conjugates
the test functions. It is common to all sectors by the
[definition of `Sector.theory`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Sectors.lean#L20-L45).
The name `square` in [Word.lean](Word.lean) means $l^*l$.

If $A_l$ is the ordered product of the field operators, applying
`field_star` once for each letter gives
$$
 w_a(l^*l)=\|A_l\Omega_a\|^2 .
$$
This computation stays on the common smooth domain. By
Cauchy–Schwarz and the unit vacuum norm, for each $c\in\mathbb C$,
$$
 |w_a(l)-c|^2\le
 \operatorname{Re}w_a(l^*l)+|c|^2
       -2\operatorname{Re}(w_a(l)\overline c).
$$
The right side is integrable and its average uses exactly
$w_T(l^*l)$ and $w_T(l)$ by `Decomposes.average`. This also
proves integrability of the left side, by the almost-everywhere
bound and measurability of $w_a(l)$. Thus
$$
 \int |w_a(l)-c|^2\,d\mu(a)\le
 \operatorname{Re}w_T(l^*l)+|c|^2
       -2\operatorname{Re}(w_T(l)\overline c).                 \tag{1}
$$
See [Norm](Norm.lean), [Variance](Variance.lean) and
[Second](Second.lean). No sector Euclidean correlation function
or average of a product of expectations has been postulated.

## 3. The simultaneous criterion

Use four marks $p_i=(V_i,h_i)$ with $V_i\in T.\mathrm{dim}\ 6$.
Require $h_i=g_i-T_{y_i}g_i$ and compact support. Translation
covariance and vacuum invariance give zero one-point value in
every good sector, even when the uncentred field has a different
condensate in each sector. This is [mean_zero](Difference.lean).

Take the rows $l_j$ of [Seven.lean](Seven.lean) in the order
$0123,01,23,02,13,03,12$. Let $\mathcal A_T$ be the closure
of all data from a **single** such quadruple
$$
 \left((w_T(l_j))_{j=0}^6,\
       (\operatorname{Re}w_T(l_j^*l_j))_{j=0}^6\right)
      \in\mathbb C^7\times\mathbb R^7 .
$$
The closure is in a finite-dimensional metric space. If
$(c,(|c_j|^2)_j)\in\mathcal A_T$, take a sequence of quadruples
approximating it. For each row (1) tends to zero.
Hence all seven sector readings converge in measure to their
respective $c_j$. A common strictly increasing subsequence
converges almost everywhere in all seven rows. Equivalently
one can choose the subsequence with summable probabilities
of the union of the seven exceptional events at each accuracy.
See [Closure](Closure.lean), [Probability](Probability.lean),
[Shared](Shared.lean) and [Witness.common](Cumulant.lean).

The marks are selected in the mixture. The subsequence and
the exceptional null set may depend on $D$. They work for
all rows simultaneously. On that same full-measure set the
fourth connected value therefore converges to
$$
  c_0-c_1 c_2-c_3 c_4-c_5 c_6 .
$$
If this is nonzero, each such sector violates the Gaussian
identity at some finite quadruple. In fact all sufficiently
late quadruples in this subsequence work in that sector.
The labels and tests may vary with the sequence index.
This is exactly the negation of the universal identity in
[`GaussFour`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean#L56-L63).
It requires no uniform starting index across sectors.

## 4. Obtaining a point of the closed set

Use the [four common tests](spectral.md) for each fixed packet
of ordered Euclidean profiles and read the labels through
`Tie`. The direct and doubled Euclidean values together lie
in $\mathcal A_T$ by [tie_access](Products.lean). Finitely
many rows are involved. Keep the same four labels and profiles
in every one of them.

At fixed separation $R=n+1$ and fixed bump size the
[short-distance comparison](schedule.md) and closedness put
the integrals of the normalized free finite-$R$ data in
$\mathcal A_T$. The order is cutoff, period, interior scale.
[Continuity](Continuity.lean) and [Bumps](Bumps.lean) put
the free point data in $\mathcal A_T$ at each $R$. For the latter
step the norm of the error of the integral is bounded by the
largest error on the support of a probability measure.
Finally let $R\to\infty$. The
[explicit fermionic calculation](calculation.md) and
[point_limit](PointTest.lean) give
$$
  (c,(|c_j|^2)_j)\in\mathcal A_T,\qquad
  c=(748/81,3,3,0,0,1/243,3).
$$
The connected value is $2/9$. This finishes the proof under
the stated inputs. Closedness is used one limit at a time.
There is no exchange of an infrared limit with a short-distance
limit, or of a decomposition integral with either one.

The Lean theorem [grid_cumulant](Bridge.lean) is a reduction
from the two new inputs and the three named programme nodes.
[Schedule.cumulant](Schedule.lean) uses the common mass-pair
change of units. [Schedule.compared](Schedule.lean) allows the
zero-mass comparison. These implications are independent of
the argument for running. The
[second argument](running/proof.md) now supplies `RunningSectors`
from the listed two-point inputs, using the same programme.
[`SectorRunning.both`](running/Nodes.lean) combines the two
parts by the repository's theorem for `NonfreeSectors`.
The two exceptional null sets are combined for each fixed
selection and decomposition.
