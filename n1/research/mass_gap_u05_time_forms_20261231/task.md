# Task and assumptions

This is a further result in the [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) overlap
workstream of [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686). The main revision at the
start of this step was [`85c9b8e78`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/85c9b8e78d78c80e23d763be3c60108d8172c3e8). The exact formal
inputs are in [the replay instructions](replay.md).
The project keeps the four antiperiodic spin directions, periodic
SU(2) gauge links, the original Majorana functional and the
lattice definition of a selected limit.

## What is common to the two arguments

The [field clauses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L120-L159)
use the value of a Schwinger functional on time-ordered products.
The [point clauses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L120-L127)
include smoothness at distinct tuples, agreement of the integrals
on ordered test functions and graded exchange. We never recover
values on the coincidence diagonals. All claims about kernels
refer to the same choice of label operations.

The [translation implication](Leaves.lean) is quantified over
**every** programme and Euclidean datum. It assumes no choice of
mass trajectory beyond the lattice definitions. It can be used
when no reflection argument is available. It does not assert that
a programme has a selection, or that kernels exist.

## What reflection costs

[`FaceInputs`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/73ba7284cbb80b0428348da9557c168db78d3c1d/n1/research/mass_gap_u05_massive_reflection_20261231/README.md) contains the original conventions,
covariance, the label reflection formula, a polynomial mass floor
and the signed bound on the connected response at the two faces
for every finite family. The signed estimate is still open.
[Grid](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L710) permits a fixed physical
time step and the half-period move. For the [ordinary application](Modulo.lean)
the additional input `Near` is pointwise agreement at fixed period
on separated words. For a supplied selection we do not use a
bound for filled tori.

The point data for the programme include rotations. The reflection
argument only uses the consequence for parity of the adjoint on
the quotient. See [the proof](Parity.lean). Agreement of the
adjoint is the [original condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L21-L23)
on the null space. The large-time estimate has no assumed spectral
representation or Hamiltonian.

Other construction paths, such as [the open lattice programme](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/80c0dfbd6836c47cbf36eb5db51211cfcae980e5/n1/research/lattice_gap_open_20261230),
organize the field data differently. These implications concern
the displayed interfaces. They do not reduce the open-leaf count
in a different construction by themselves.
