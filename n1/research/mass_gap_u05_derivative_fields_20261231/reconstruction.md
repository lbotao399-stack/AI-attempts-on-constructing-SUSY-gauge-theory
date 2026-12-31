# Carrying the count into the chosen theory

The proof uses the original
[small lattice and point hypotheses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Root.lean#L61-L87).
It has two entry points.

* [`from_matrices`](Reconstruction.lean#L78) takes the [joint ordered tests](minors.md) and
  constructs an operator for each selection.
* [`fixed_nodes`](Survival.lean#L69) takes the [complete ordinary schedule](profiles.md),
  its uniform operators, and retention of the selected rank. These
  operators are independent of the selection.

Both require the small lattice input, energy choice, grid and the
other point obligations. They take `FieldNodes.ClosedLeaves` as an
explicit argument. The existing [`Recon.closedLeaves`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/reconstruction_leaves_20261230/Recon/Proof/Built.lean#L18)
has this type. This package leaves the six reconstruction proofs in
their own build.

## Which data are preserved

The installation [`install`](Operations.lean#L38) changes just `der` and its dimension
proof. The same schedules, lattice data, moves other than derivatives
and separated words still work by [`same_lattice`](Leaves.lean#L84) and [`same_words`](Leaves.lean#L55).
The [`Remaining`](Reconstruction.lean#L72) hypothesis asks for [`OtherPoints`](Leaves.lean#L117) for every
realization of those words. These are rotations on labels given the
specified energy and flux hypotheses, and the chessboard bound.
They transfer unchanged by [`unchanged`](Leaves.lean#L123). That proof fills the
third point clause with the new derivative result.

We apply [`LatticeDag.functions`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Root.lean#L135)
and [`LatticeDag.limits`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Root.lean#L157) to obtain
$G$ and the chosen theories $t$. The conclusion includes the full
[`LatticeOpen.Theories`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_open_20261230/LatticeOpen/Leaves.lean#L23-L28),
including naming and supply, and the lattice facts. In [`from_facts`](Reconstruction.lean#L53)
the original `built` theorem identifies the kernel of each read map
with the null space of its point functions. For the **same** theories,

$$
 \dim(\ker(\mathrm{read}_s)\cap E_n)=
 \dim(\mathrm{freeNull}\cap E_n).
$$

This supplies the count in `NullFields`. The other conclusions in
[`Nodes`](Reconstruction.lean#L43) are `Tie`, `FieldOperators`, `GradedLocality` and
`LorentzRestored`, plus an implication about sectors.
Equality here is of dimensions. No equality of the two subspaces
of labels is asserted.

## An additional test in the sectors

Fix one mixture $M$ and sector $S$. A [`Sensor`](Sectors.lean#L29) chooses a Schwartz
function $f$ of integral zero and any bra vector $v$. Its entry
on a label $V$ is

$$
 \langle v,\Phi_S(\mathrm{read}_M V,f)\Omega_S\rangle .
$$

Write $B$ for the intersection of the kernels of these entries.
The condition [`Detects`](Sectors.lean#L47) asks, for every $n$, for $d_n$ sensors
and $d_n$ labels in $E_n$ giving a nonzero determinant, where
$d_n$ is the free count of visible labels. By [`detects_iff`](Sectors.lean#L81) this
is equivalent to $\dim(B\cap E_n)$ being at most the free null count.
The kernel of the read map lies in $B$. As soon as the field-equation
inequality holds for the read map, [`Detects.ker`](Sectors.lean#L96) gives equality
with $B$ on every level and hence globally.

A field proportional to the identity is killed by every sensor
because $\int f=0$. Surjectivity of the read map and this kernel
identity imply [`NoNumber`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Final.lean#L49-L51) by
[`Detects.no_number`](Sectors.lean#L109). A field zero on all compactly supported tests
is zero on all tests by the existing field continuity argument, hence
[`no_number_injective`](Sectors.lean#L126) gives [`FieldInjective`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Sectors.lean#L214-L216).

The missing hypothesis [`Detected`](Sectors.lean#L51) asks for these witnesses for
almost every sector in every allowed decomposition of every zero
energy selection. Under that hypothesis [`sectors`](Sectors.lean#L133) yields exactly
[`FieldsInSectors`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean#L228-L232). This is a sufficient
test. It is not derived from a determinant of the mixture.
The proof establishes neither the sector free limit nor any vacuum
energy estimate. It also leaves the other open leaves of the mass
gap theorem untouched.
