# A free comparison with a nonzero remainder

Use the two scalar bilinears of
[Running witness (1), (21)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_running_witness_dec25.md)
and the charge matrix of
[Measure and chiral §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/measure_and_chiral.md).
Write $J_{12}=1$, $J_{21}=-1$, $J_{11}=J_{22}=0$,
$C=\operatorname{diag}(-J,J)$, $\Gamma=\operatorname{diag}(I,-I)$
and $P_\pm=(1\pm\Gamma)/2$. We distribute a factor $\pi^2$ to each
mass insertion. Equivalently remove the factor $\pi^{-2}$ from
each contraction of the two Majorana letters and use
$$
 M_\pm=\tfrac12\sum_{a=1}^3 {:} X_a^t C P_\pm X_a {:}.
$$
There are exactly as many contractions as insertions. Use $M_+$
at indices 0 and 2 and $M_-$ at 1 and 3. With upper spin
coordinate first in each two-component block, these are minus
and plus the ordered spin pair, respectively, summed over colour.

## 1. Spin kernel and reflection

Choose the Hermitian Clifford basis with time matrix
$\gamma_0=\left(\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\right)$
and spatial matrices with off-diagonal blocks $i\sigma_j,-i\sigma_j$
for the three Pauli matrices. The product $\gamma_0\gamma_1\gamma_2\gamma_3$
is $\Gamma$. The [actual U01 matrices](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L76-L85)
put time last and have the opposite spatial signs. Accordingly
each position $y$ in this note specifies the physical point
$(y_0,-y_1,-y_2,-y_3)$ in the time-first ordering of
[`Trajectory.pos`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L54-L58).
This is a choice of the test positions. It requires no parity
invariance of a lattice or of a sector. [Donor](Donor.lean),
[Matrices](Matrices.lean) and [Match](Match.lean) prove the
charge inverse, denominators and all spin entries in this
convention using `gammaSpin` and `chargeSpin`. The contraction for a single colour is
$$
  S(y)={\slashed y C^{-1}\over |y|^4}.
$$
It is zero between letters of the same chirality and between
different colours. In the block from chirality $p$ to the opposite one,
the numerator is
$$
 \epsilon_p y_0 J + y_2 I +
 i\begin{pmatrix}y_1&-y_3\\-y_3&-y_1\end{pmatrix},
 \qquad \epsilon_+=-1,\quad\epsilon_-=1.
$$
These are the entries in [Propagator.lean](Propagator.lean).
At equal sites no self-contraction enters the Wick monomial.
The arbitrary value of $0/0$ in Lean is immaterial. On a row
each pair that could contract has a nonzero denominator at the
centres and throughout all sufficiently small bumps.

For reflection take the time matrix of U01, written $\gamma_4$
in [Plane (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md#L79-L97).
For $S=C\gamma_4$ we have $S^t C P_\pm S=-C P_\mp$ by the
block matrices. Together with $i^2=-1$ from the two letters
in $\Theta_p$ this gives $M_\pm\mapsto M_\mp$. Equivalently
one uses the reversing rule of (3) for degree two. Thus the
reflected row uses the opposite chiralities. Even a common
sign from a change of reflection phase cancels on rows of
even length. In writing the reflected
Pfaffian we have put the left insertions in increasing **index**
order. The actual reflected list reverses the order of these
bilinears. Exchanging two entire two-letter blocks costs four
fermion transpositions. Their order can therefore be restored
without a sign, keeping each internal spin order. Changing
chirality reverses the coefficient of each spin pair. Their
product is unchanged for both two and four insertions. This
justifies the left coefficients in [Tests.lean](Tests.lean).
The formula for the mixed reflected word uses $S$ at the actual
point differences, including all cross contractions.

[Alternating](Alternating.lean) proves the sign under reversal
of the internal spin pair in the quotient by classical zeros.
[Projectors](Projectors.lean) and [Bare](Bare.lean) contract
the exact two U01 projectors, including the factor $1/2$.
They give the labels $-\mathrm{singlet}(0,1)$ and
$\mathrm{singlet}(2,3)$ in `Label.dim 6`. The first agrees with
the image of `LatticeGap.Xi.plusRaw`. This identification is
in the label space. The renormalized fields still require
their prescribed change of units and subtractions.

## 2. The geometry

Let $R=n+1$ and $i=0,1,2,3$. On the positive side use the
difference of two evaluations at
$$
   x_{i,0}=(R+i,0,0,0),\qquad x_{i,1}=(R+i,0,(i+1)R,0).
$$
On the negative side reflect time alone. The labels are as in
§1 with the reflected chirality on the negative side. Each
ordered row uses distinct times, and the gap between a reflected
and a positive time is at least $2R$. At fixed $R$ all points
are in a bounded ball. The choice of four different spatial
displacements is important. Translating by just one common
vector would leave an additional cluster of four insertions.

[Decay.lean](Decay.lean) proves homogeneity of degree $-3$ on
the indicated plane and convergence to zero along every affine
ray of nonzero velocity. There are three cases.

* All cross entries go to zero by the time difference.
* Within one half, a pair with at least one displaced point and
  different indices has a nonzero relative spatial velocity.
  At equal index and in one half both letters have the same
  chirality, giving zero.
* The remaining positive-half entries are the time-axis
  contractions. In the negative half both time difference
  and the time spin coefficient change sign, giving the
  complex conjugate of the original real entries.

Thus the limiting matrix has two separate blocks. A displaced
vertex in either block has a zero row and column, so every
monomial containing it vanishes. For a word $w$ the limiting
reflected expectation is $\overline{c_w}c_w$. This follows by
expanding the ordered Pfaffian by its first letter and using
the zero cross entries. See [Split](Split.lean),
[Isolated](Isolated.lean), [Factor](Factor.lean) and
[FreeLimit](FreeLimit.lean). No positivity assumption about the
interacting model enters this factorization.

## 3. Exact value

At zero displacement, a spin-up to spin-down contraction in the
positive block is
$$
  E_{ij}(a,b)=
   \mathbf 1_{a=b}\mathbf 1_{p_i\ne p_j}
               {\epsilon_{p_i}\over(i-j)^3}.
$$
The reverse spin entry for fixed $i,j$ is its negative. Equal
spins give zero. Summing over colour for a pair of insertions
gives $3/(i-j)^6$ for opposite chiralities and zero otherwise.

For fixed colours $a,b,c,d$, [the eight-letter expansion](Quartet.lean)
gives the square
$$
 (E_{01}(a,b)E_{23}(c,d)-E_{03}(a,d)E_{12}(b,c))^2
   =\left(\mathbf 1_{a=b,c=d}+
       \tfrac1{27}\mathbf 1_{a=d,b=c}\right)^2 .
$$
The two diagonal terms have nine assignments each. The mixed
term has three assignments where all colours agree. The sum is
$9+9/729+6/27=748/81$. The seven values, in the order
$0123,01,23,02,13,03,12$, are
$$
 c=(748/81,\,3,\,3,\,0,\,0,\,1/243,\,3).
$$
Consequently
$$
 \boxed{\quad c_0-c_1c_2-c_3c_4-c_5c_6=2/9.\quad}
$$
[Residual.lean](Residual.lean) proves this equality in $\mathbb C$,
including the indexing of all seven rows.

## 4. Independent checks

[check_wick.py](check_wick.py) enumerates the two internal
spin orders at each insertion, including the half in the
antisymmetric bilinear. It checks all 576 time-axis covariance
pairs, all 81 four-field colour assignments and all 54 pair
assignments by rational Pfaffian recursion.

[check_reflection.py](check_reflection.py) checks the basis
and all 64 spin entries. It evaluates the actual finite-$R$
words by a different method. Group entire bilinears by colour.
For one colour with $m$ plus and $m$ minus bilinears the
Pfaffian of the off-diagonal matrix is
$(-1)^{m(2m-1)}\det B$. This sign cancels the $m$ minus signs
of the plus bilinears. Unequal counts give zero. Sum over all
displacements and all partitions of the marked vertices among
three distinguishable colours. The determinants use integer
elimination after clearing denominators. In the table $a_j$
and $b_j$ are the finite direct and reflected values.

| $R$ | $\max \lvert a_j-c_j\rvert$ | $\max \lvert b_j-c_j^2\rvert$ | $\max(b_j-2c_j a_j+c_j^2)$ |
|---:|---:|---:|---:|
| 1 | 0.966 | 18.98 | 1.142 |
| 4 | 0.0006095 | 0.01119 | 0.0002499 |
| 16 | 2.96e-7 | 5.30e-6 | 1.72e-7 |
| 32 | 5.43e-9 | 9.68e-8 | 3.42e-9 |

The script checks $b_j\ge a_j^2$ exactly at all six sampled
separations. The printed values are rounded. The limit proof
uses [point_limit](PointTest.lean), independently of these
finite checks.
