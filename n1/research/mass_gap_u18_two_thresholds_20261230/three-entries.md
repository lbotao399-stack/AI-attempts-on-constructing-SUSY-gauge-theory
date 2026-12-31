# Three mixed readings on the positive time axis

The [time-axis test](two-points.md) can use just three entries if
the labels are the scalar, its partner and the four components of
the current already named in the multiplet. This is a sufficient
test. A general matrix test may choose different labels.

## What to measure

Use the exact zero-mass law, ordered bumps, nested frequencies
and subgrids of [§1](two-points.md#1-which-finite-observations-are-needed).
In the following table $L=\log(1/d)$ and the centers are $0,d e_0$.

| Labels at the two centers | Multiplier on the finite word | Required coefficient |
|---|---|---|
| $\phi,\bar\phi$ | $d^6 L^2$ | $a\ne 0$ |
| $R_0,R_0$ | $d^6$ | $t\ne 0$ |
| $R_1,R_1$ | $d^6$ | $p\ne 0$ |

[`AxisTest.Three`](SectorGap/AxisWords.lean) asks, for each
selection and every positive tolerance, that the normalized values
frequently lie within that tolerance of the indicated complex
number at every sufficiently small positive distance. Each entry
may use different good lattice indices. The three coefficients are
fixed on the selection. No equality between $t$ and $p$ is needed.

The resulting leading matrix, in the order
$\phi,\bar\phi,R_0,R_1,R_2,R_3$, is

$$
 \begin{pmatrix}0&a\\a&0\end{pmatrix}
 \oplus (t)\oplus p I_3,\qquad
 \det=-a^2 t p^3 .
$$

[`Leading.valid`](SectorGap/AxisForm.lean) supplies the determinant,
block and label conditions of the general test. The first observation
alone yields the [ordered smear](SectorGap/AxisSignal.lean) used
to exclude a zero anomaly. Only after this step do we use the
resulting charge and multiplet identities to fill in the matrix.

## Why the mixed term needs no estimate

Write $C$ for the limit charge action obtained by
`LatticeDag.RingSplit.exists_charge` at zero vacuum energy.
On the named fields it sends $\phi$ to $-\phi$ and
$\bar J_{\mu\alpha}$ to $i\bar J_{\mu\alpha}$. It satisfies
$C\bar\delta_\alpha=i\bar\delta_\alpha C$.
We have no need to require $C R_\mu=R_\mu$.

1. Write $J_{iab}$ for the bispinor contraction of
   $\bar J_{\mu i}$ at $a,b$. The gamma trace in
   `CurrentVariationsT` rewrites the variation of the bispinor
   current as
   $$
   \bar\delta_i R_{ab}
      =-J_{iab}+\tfrac23(J_{iab}-J_{bai}).
   $$
   Both terms acquire the factor $i$ under $C$. Inverting the four
   bispinor components gives
   [`defect_chiral`](SectorGap/AxisDefect.lean),
   $\bar\delta_i X_\mu=0$ for $X_\mu=C R_\mu-R_\mu$.
   Even the zero gamma trace causes no division by zero.
2. The mixed supersymmetry anticommutator writes $\partial_0 X_\mu$
   as $\bar\delta_0 V+\bar\delta_1 W$. This uses only the positive
   translation coefficient. The vacuum identity
   `LatticeDag.PairConstant.ward_right` annihilates both terms with
   $\phi$ on the left. The [continuation](SectorGap/AxisWard.lean)
   for that derivative is zero. Uniqueness on ordered points and
   [differentiation in the second slot](SectorGap/AxisDer.lean)
   make $G_d(\phi,X_\mu)$ constant on $d>0$.
3. [Charge invariance](SectorGap/AxisCross.lean) gives
   $G_d(\phi,C R_\mu)=-G_d(\phi,R_\mu)$. The constant in step 2 is
   therefore $-2G_d(\phi,R_\mu)$. Multiplication by
   $d^6\log(1/d)$ gives zero in the limit. No claim about the
   value at coincidence is involved.

## The remaining entries

* The [half turn](SectorGap/AxisSpin.lean) has signs $(+,-,-,+)$
  on the current. A [cycle](SectorGap/AxisCycle.lean) permutes the
  three spatial directions. Both fix the time axis. Covariance
  kills the mixed spatial entries and all off-diagonal spatial
  pairs, in both orders. The spatial diagonals are equal.
* The central spin element reverses the time axis and negates the
  vector. Translation and even exchange give the
  [reverse-order entries](SectorGap/AxisEntry.lean) for a scalar
  on the left. The same-chirality pair is constant by
  `LatticeDag.PairConstant.twoPoint_of_mixture`.
* The [one-point Gram matrix](SectorGap/AxisGram.lean) has entries
  $G_d(V^\star,W)$. Hermitian symmetry and involution give
  $\overline{G_d(V,W)}=G_d(W^\star,V^\star)$. The named reflection
  sends $\phi$ to a nonzero multiple of $\bar\phi$ and fixes $R_0$.
  The weights are real, so the reflected zero limits follow.
* [`Seen.fill`](SectorGap/AxisFill.lean) checks every position.
  [`Readings.trace`](SectorGap/AxisTrace.lean) uses the same read
  map that builds the selected theory. [`Three.running`](SectorGap/AxisUse.lean)
  then gives the four running limits with their original scales.

[`UV.part_of_facts`](SectorGap/UVBuild.lean) obtains the charge
action and its values on $\bar J$ from the existing lattice charge
and Ward hypotheses. The construction also supplies the required
chirality and reflection facts. The three actual finite estimates,
the sharp expansion used to pass to sectors, and the other
[physical inputs](closure.md) remain open.

[The finite check](check_axis.py) includes a control with
a nonvanishing normalized scalar–time entry that obeys the rotation,
exchange and reflection tests. It violates constancy of the charge
defect. The arrays test this distinction algebraically and carry no
assertion of realizability as a field theory.
