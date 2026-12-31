# Sharp-time insertions from finite word forms

[Guide](README.md) · [Heat flow](FLOW.md) · [Point limit](POINTS.md) ·
[Positive words](VECTORS.md)

The high-field estimate in the assembly must control **finite linear
combinations** of the words on both sides of an insertion. For a fixed
carrier this is exactly the bounded operator estimate needed by
[the point construction](ChargeLimit/HeatPoint.lean). The equivalence also
keeps track of spatial displacements and reflection.

## Inputs

Use a complex vector space $D$ of formal words and their finite sums. No
topology is needed on $D$. A [`Model`](ChargeLimit/SharpData.lean) gives a
linear evaluation $j:D\to E$ with dense range in a Hilbert space. Its kernel
may be nonzero. The size $n(x)$ is $\|jx\|$. The representative shifts
$S(s,a)$ satisfy $jS(s,a)x=K(i s e_0+a)jx$ for positive $s$. On real fronts
the flow has the reflection adjoint identity.

For a label and a compact spatial profile $f$ use a scalar form
$b_\epsilon(f;x,y)$, conjugate linear in $x$, linear in $y$ and in $f$.
[`Sharp`](ChargeLimit/SharpData.lean) uses $0<\epsilon\le1$ and, on each
fixed compact ball, one $C,N,j_0$ with
\[
 |b_\epsilon(f;x,y)|\le C\epsilon^{-N}M n(x)n(y)
\]
whenever the suprema of all derivatives of order at most $j_0$ are at most
$M$. Only the joint bound on the two word arguments controls the null space
and the operator norm. The shift rule for $\epsilon+s\le1$ is
\[
 b_{\epsilon+s}(f(\cdot-a);x,y)
  = b_\epsilon(f;S(s,-a)x,S(s,-a)y).
\]
The same minus sign on both arguments comes from taking the adjoint of the
left heat factor.

## Descent, uniqueness and the reverse calculation

[`Words.extend`](ChargeLimit/DenseWord.lean) first chooses a linear section
onto the range of evaluation. The bound kills the difference of any two
representatives. Continuous extension now applies to a dense normed
subspace. For a fixed $x$, Riesz representation in the second variable gives
a vector $m(x)$ satisfying
$\langle m(x),jy\rangle=b_\epsilon(f;x,y)$. The map $m$ is linear, bounded
by the same constant times $n(x)$ and zero on null words. Extend it once
more and take its adjoint. This is [`Words.operator`](ChargeLimit/DenseForm.lean).

[`Model.smeared`](ChargeLimit/SharpLift.lean) is characterized on the used
profiles and scales by
$\langle jx,A_\epsilon(f)jy\rangle=b_\epsilon(f;x,y)$.
All linearity and shift relations follow by testing on the two dense
arguments. [`bound_iff`, `lift_restrict` and
`restrict_lift`](ChargeLimit/SharpRestriction.lean) give the converse,
with the same constants and exact recovery on those profiles and scales.
Outside that set the extension assigns zero, and no uniqueness is claimed.
[`reflected_iff`](ChargeLimit/SharpAdjoint.lean) identifies the operator
adjoint rule with the scalar reflected-entry identity including the full
field conjugation matrix.

These lemmas convert the proposed scalar estimates into operators. They do
not establish the estimates for the signed lattice ensemble.
