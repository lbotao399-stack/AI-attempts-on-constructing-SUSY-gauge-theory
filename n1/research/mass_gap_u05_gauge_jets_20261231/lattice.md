# What remains to be measured on the lattice

## Choices before taking limits

Fix any programme $P$ of the original family and any compatible
primary prescription $R$ for its trajectory. The construction
[`prepare`](Lattice.lean#L78) accepts an arbitrary other prescription $R_0$ and both
scalar slots $z,z_0$. These data make up the ordered fields $Y$.
The compatibility used in this argument concerns $Y.R$. The
other inputs remain available to the separate lattice estimates.

For any proposed family of moves $O$, the family [`canonical`](Lattice.lean#L34)
retains its rotations by [`canonical_rotation`](Lattice.lean#L37) and installs the
same four classical total derivatives by [`canonical_derivative`](Lattice.lean#L40).
The [finite identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/profiles.md) uses one marked slot at a
time, with the ordered insertion's own mean, including contacts.
Writing $p$ for a [separated probe](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/probes.md) and
$p^\mu$ for its differentiated test, it gives
$$
 a_p(D_\mu V;i,N)=-a_{p^\mu}(V;i,N)
$$
at every selected pair of indices. Thus [`canonical_goal`](Lattice.lean#L43) gives
the derivative clause for every smooth realization in the
[original formulation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_open_20261230/LatticeOpen/Leaves.lean#L31-L40).

[`Works`](Lattice.lean#L82) and [`works`](Lattice.lean#L88) assert the consequences for all such
completions of $Y$ and all rotations. [`simultaneous`](Lattice.lean#L94) chooses
the unique prescription for admissible fresh data before any
of those completions. [`calibrated`](Lattice.lean#L100) allows different input
assignments for the two prescriptions. [`faithful`](Lattice.lean#L108) includes
coefficient recovery for the normalized choice. These statements
give no bound yet on how the two mass readings differ.

## Why a derivative determinant costs no estimate

At a fixed level use $E=E_{n+2}$. For fixed $i,N$ the response
to a label in the marked slot is linear by [`cutoffRow`](Borders.lean#L99). The
derivative column is its value at a single $x=D_\mu V\in E$.
That vector is independent of $i,N$. Fix the other columns and
the row probes. The determinant with this first column is a
linear functional of $x$ by [`firstColumn`](Borders.lean#L27) and [`firstColumn_eq`](Borders.lean#L34).

Suppose each such ordinary determinant with a basis vector in the
first column is [tiny](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/XiSymmetry.lean#L246), meaning for
each positive tolerance it is eventually within tolerance in $i$,
eventually in $N$ at that $i$. Finite linear combination gives the
same conclusion for $x$ by [`tiny_on_span`](Borders.lean#L49). This argument allows
the entries in every other column to depend on $i,N$. They do
not need individual bounds or limits.

[`panels_column`](Borders.lean#L59) and [`cutoff_column`](Borders.lean#L105) yield [`no_borders`](Borders.lean#L112) at
all ranks directly, even before a smooth realization is given.
Reindexing both rows and columns in [`panel_border`](Borders.lean#L89) also gives
[`no_extra`](Borders.lean#L115). Under the ordinary upper rank bound, the enlarged
determinants at the free threshold are automatically tiny.

## Two different thresholds

Under the hypothesis `LatticeOpen.Words` let
$d_n=\dim E_n-\dim(E_n\cap\mathrm{freeNull})$. For every selection
and every level, the [rank tests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/minors.md) now have the
following precise meaning.

* [`upper_criterion`](Lattice.lean#L51) requires the ordinary determinants of size
  $d_n+1$ to be tiny. This is equivalent to the derivative clause
  and at least the free number of null directions.
* [`exact_criterion`](Lattice.lean#L46) additionally requires a surviving determinant
  of size $d_n$. This gives the derivative clause and exactly
  the free null dimension. When $d_n=0$ the empty determinant is
  already one.

The word “ordinary” here distinguishes unaugmented determinants.
The correlations in both tests are ordered. No count of the
kernel of $R$ on the space of coefficient tables can replace
either condition.

## Remaining joint hypotheses

[`rank_only`](Lattice.lean#L56) uses `Counts` on the same $Y$ together with
`SmallLattice`, `Energy.Choice`, `Grid`, `FieldNodes.ClosedLeaves`,
compatibility and `Remaining`. It produces the selected theories,
lattice facts and reconstruction nodes as in the
[previous reduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/reconstruction.md). The first missing
physical input here is a simultaneous choice of fresh data and the
other fields for which the interacting lattice estimates and rank
tests hold. One must control the integrated observables, in the
stated order of limits and with this single choice of fields. The
classical theorem alone supplies no such estimate.
