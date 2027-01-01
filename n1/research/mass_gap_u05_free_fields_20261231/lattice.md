# Installing the two variations in the lattice theorem

## Both halves obey the dimension rule

Use the same splitting, labels and measurement prescription for
each unbarred supercurrent component. The two collections of tests
are [`testsHalf`](Tests.lean#L167). If $T_\alpha$ commutes with translations then
[`bar_comm`](Tests.lean#L152) gives commutation for its mirror. The two reflected
axis signs multiply to one. Conjugation respects the dimension
bound and parity preserves the filtration. Thus [`pair_conditions`](Tests.lean#L159)
keeps all of the original list conditions when we replace both
variations by a pair of cost one and its mirror.

Use [`supplies`](Tests.lean#L171) for the list conditions, unbarred flux leaf
and commutation of both halves. With compatible coefficients and
the list conditions, [`half_iff`](Tests.lean#L176) gives

$$
  (\exists T,\ \mathrm{supplies}(T))
                  \quad\Longleftrightarrow\quad \mathrm{testsHalf}.
$$

This uses the independent-field extension and all spectator
positions from [the variation calculation](variation.md).
If the old pair already obeys the leaf, [`refine_pair`](Tests.lean#L188) can keep
its unbarred values on every origin.

## Eliminating the variation as an input

Use the original [`SmallLattice`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Root.lean#L61-L82).
[`Background`](Theories.lean#L128) contains all its requirements that are independent
of the two variations. The name check uses the list with zero
variations to express exactly the conditions on the other six
families. It does not require a zero flux.

| Inputs retained | Part of the problem |
|---|---|
| Renormalization, list, grid, seam and lattice translations | Common data on the original trajectory |
| Contact, filled cells, reflection positivity, many fields and mass comparison | Integrated ordered words on the large torus |
| Word rotation and ordered kernel with the energy and box-flux premises, half flux formula | The same currents and lattice transformations |
| Twisted pair, periodic estimate, torus translation | The auxiliary small torus |

Any solution of the original conditions gives [`background`](Theories.lean#L148) and
the tests. Conversely [`Background.build`](Theories.lean#L154) supplies an actual
list on those same physical data. This is the equivalence
[`lattice_iff`](Theories.lean#L162), collected as [`lattice_law`](Result.lean#L80). Before the
construction neither a particular smooth representative nor a
theory reading was used.

## Two uses after this step

1. **An already solved list.** With the realization hypothesis
   of [the uniqueness argument](identity.md), [`change_common`](Selection.lean#L46)
   transports every applicable common leaf by the equivalence
   on theories. For the charge assertion keep the same witness
   and its order, dimension, rotation, field and word data.
   [`improve_common`](Selection.lean#L62) supplies commutation without changing
   any unbarred origin value or the range of theories.
   [`improve_open`](Selection.lean#L72) also keeps mass comparison and contact,
   and [`improve_massless`](Selection.lean#L79) retains the zero-mass contact.
   These refer to the [pinned leaf list](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_open_20261230/LatticeOpen/Leaves.lean#L31-L72).
   It includes `rSquareHalf`. Later changes on main such as
   [#2422](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2422) are outside this source closure.

2. **Constructing the choices together.** With the background
   and both families of tests, suppose in addition we have
   `Energy.Choice`, `Grid`, `FieldNodes.ClosedLeaves` and
   [`Remaining`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/Reconstruction.lean#L72).
   The last condition requires the [other point estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/Leaves.lean#L117-L122)
   for every solution of the word problem, including rotations
   under their stated hypotheses and the chessboard bound.
   It is unaffected by changing the variations, [`change_remaining`](Selection.lean#L111).

   Install the classical $D$ on every selection by [`useD`](Selection.lean#L108).
   Compatibility supplies the [derivative goal](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/Leaves.lean#L45)
   for all smooth word realizations. The actions on the names
   have already been installed. [`producers`](Selection.lean#L115) obtains smooth
   functions from the lattice construction, supplies all the
   required point premises, and returns the lattice facts.
   The limit theorem gives actual theories with the new names
   on these functions. In particular there is now a witness
   to [`Realized`](Theories.lean#L50). This avoids using realization to obtain the
   original small-lattice equivalence.

The simultaneous result is [`simultaneous_lattice`](Selection.lean#L126) or
[`consequences`](Result.lean#L95). It includes the equivalence between
[`ExactNull` and `Counts`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/ColumnRank.lean#L261-L281)
on the original ordered words. For each selection and weight,
the latter asks for vanishing minors one size above the
reference rank and a nonvanishing witness at that rank.
**If** these rank tests hold the theorem gives the field nodes
for the very same chosen theories. Neither the interacting
two-sided ranks nor the remaining physical estimates in this
note have been established by the classical freeness result.
