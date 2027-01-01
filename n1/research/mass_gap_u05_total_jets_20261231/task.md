# Setting and quantifiers

Work on [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686),
XuGap H1, the U1 construction and specifically U05. The output is
`n1/research/mass_gap_u05_total_jets_20261231`. The operator is
Li Botao and the AI author is OpenAI Codex GPT-6 `/root`.

## Which derivative problem

The [schedule argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/overlap_adjoint_20261205/overlap_schedule_derivatives_dec26.md)
asks how normalization of independent fields can coexist with all
mixed total derivative identities. Its equation (1) gives a useful
warning. For a color pairing of gluinos one gets
$$
 \partial_\mu(\lambda_\alpha\cdot\lambda_\beta)
 =\lambda_\alpha\cdot\nabla_\mu\lambda_\beta
  -\lambda_\beta\cdot\nabla_\mu\lambda_\alpha .
$$
Reordering the two odd factors accounts for the sign. Independent
fits to the three columns need not satisfy that identity. Here the
*whole derivative* is prescribed from the original column. This
forces every linear identity of the classical labels to be respected.

The [original labels](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L21-L147) are invariant
nonconstant polynomials in covariant derivatives of curvature and
of the adjoint gluino. They are taken modulo equality on all smooth
potentials with all finite Grassmann coefficient spaces. Write
$E_n$ for `Label.dim n`. The integer $n$ is twice engineering
dimension. Curvature costs 4, a gluino 3, each derivative 2. These
spaces form an exhaustive filtration. There are no equations of
motion imposed in this quotient. Restriction to free solutions
appears separately in [the free null space](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L150-L164).

The [lattice data](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L24-L86) specify the same
four-dimensional family, side lengths, spacing, running gauge
coupling and allowed residual mass as the U1 problem. A field table
is finitely supported in derivative lists for each period index $i$
and cutoff index $N$. The bound is uniform in $i$. Nothing in the
construction changes the overlap operator, Majorana expectation,
antiperiodic seam or vacuum normalization.

## Two distinct questions

* **For a supplied prescription**, [the preceding work](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/README.md)
  gives a test using separated lattice correlations. The test can
  detect a derivative even when equality of coefficient tables is
  absent. The present [`Compatible`](Products.lean#L31) condition suffices for those
  insertions directly.
* **For a prescription to be chosen**, fix independent subspaces
  before any trajectory-dependent limit. A sequence of covariant
  input tables may be prescribed on these subspaces. A recursive
  construction extends them to the derivatives. The potential
  obstruction concerns only classical relations. Its reduction to
  pure gauge data is [`reduce_to_gauge`](Contraction.lean#L175).

The exact statement of [the derivative leaf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_open_20261230/LatticeOpen/Leaves.lean#L31-L40)
uses a programme $P$, a family of moves and ordered data $Y$.
The choice $Y.R$ in [`DerivativeLaw`](Result.lean#L38) must satisfy the coefficient
identity. All rotations are retained by replacing only the derivative
field of the moves. The sign comes from the test convention in the
[point clause](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L144-L148).
Each selection can have different limiting functions. Our four
derivative operators are fixed before the selections.

The formal proof uses [the earlier reduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/Result.lean)
at `06da70a5abe5318a3e86b43abfe54c377e56151b` and the lattice inputs at [fa3cc575c22a579d39aab5ec513fa9926e0292f7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fa3cc575c22a579d39aab5ec513fa9926e0292f7).
See [replay](replay.md) for the complete dependency graph. This
directory neither requires a freeness theorem for all pure gauge
jets nor proves success of the interacting fits.
