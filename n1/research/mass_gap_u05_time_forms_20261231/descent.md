# Reality and the adjoint on the quotient

There are five requirements in
[the formal reflection statement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L153-L159).
A real-part inequality by itself would be insufficient. Here is
how the other requirements enter the argument.

## Start with the lattice adjoint

First use the time reflection of the label, including its
antilinearity, as the adjoint. For a finite family of strictly
positive time words [`Reads.gram`](Readings.lean) supplies
positivity as an equality with a nonnegative real number.
In particular the matrix is Hermitian. Taking the pair
$(1,F)$ of the empty word and a positive word gives

$$
 S(\Theta F)=\overline{S(F)} .
$$

For a word with arbitrary ordered times, [shift it above the
plane](Reality.lean) by a fixed multiple of the grid step.
Its reflected word has moved by the negative of that shift.
Both shifts can be removed using [finite-box translation and
the two limits](Fixed.lean). The argument uses the ordered
representative even before ordinary representatives have been
chosen.

The [time bound](endpoints.md) is the third requirement.
For the last two, the square of the lattice adjoint is exactly
the identity. Suppose a word contains a label whose adjoint is
null. The reflected word has zero integral, so the original
one has zero integral by reality. The preimage of the null
space under the adjoint is a submodule. Its invariance under
parity follows from the central rotation and the adjoint
covariance modulo null labels. Apply the
[ordered null-space result](DetectNull.lean) to this submodule.
The [involution argument](Parity.lean) now proves that the
adjoint of each null label is null.

## Replace representatives

Let $J$ denote the lattice adjoint and $A$ the chosen one.
The hypothesis is $(J-A)V\in\mathcal N$ for every label $V$,
where $\mathcal N$ is the null space of the point kernel.
The reflected words have [identical test functions](NullRelation.lean)
and their corresponding labels differ by null labels.
Changing them one slot at a time [preserves the smeared
values](NullRelation.lean). This works for forms, reality and
the bound at every time, including after reflection reverses
the order of the first word.

Null membership of $AV$ and $JV$ is equivalent. The two
differences in

$$
 A^2V-J^2V=(A-J)AV+J(A-J)V
$$

are null by the hypothesis and the already proved stability
under $J$. Thus only $A^2V-V\in\mathcal N$ is required.
[`Full.modulo`](Modulo.lean) packages the passage to the chosen
representative. At no point is equality of adjoints on the
whole space inferred from agreement on the quotient.
