# What is fixed by the physical readings

The [finite-family criterion](panels.md) constructs a variation.
It leaves open the possibility of different solutions on the
label space. This matters because the limit hypotheses refer
to the [names](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Names.lean#L33-L55) of both variations.
Here is what changing the solution can and cannot affect.

## Separated insertions

Fix a programme and ordered renormalization. Let $\delta,\tau$
satisfy the [flux identity](task.md) for the same current.
For every selection $s$ and label $V$,

$$
   \langle ((\delta-\tau)V)(g)\,w\rangle
                \ \text{is Tiny}
$$

for every separated compact test $g$ and word $w$ on that selection.
This is [`same_insertions`](Readings.lean#L52), with conclusion [`invisible`](Readings.lean#L48).

Indeed there is a compact plateau for the given tests. The empty
word on the same plateau identifies the scalar by uniqueness.
Subtract the two identities with this *same* scalar and the same
current. The flux terms cancel before passage to any limit. Exact
linearity gives the displayed difference. No growth bound on
$\langle w\rangle$, no derivative compatibility and no convergence
of the separate terms are needed for this implication. It uses
the physical identity on all spectators.

Now suppose there are separated word limits and a built theory with
the kernel clauses of [`invisible.read_zero`](Readings.lean#L68). If the image of an
invisible label were nonzero, separation would give a separated word
with nonzero bracket. Lift all its spectator fields by surjectivity
of the read map. The ordered limit for the resulting word is also
zero by invisibility. This contradiction proves [`same_read`](Readings.lean#L84).
It gives equality of the read operators on the prescribed labels,
including labels outside any preselected finite test collection.

## All choices of the smooth functions

A subtlety is that [`Theories`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_open_20261230/LatticeOpen/Leaves.lean#L19-L29)
ranges over **all** supplied smooth representatives and all
compatible choices of limit theories. Having the necessary
lattice facts for just one representative is enough here.

Let $H_0,H$ satisfy the ordered word limits and smoothness in
`Words` for the same data. Their separated integrals agree by
uniqueness of the iterated limits. The difference is continuous
on pairwise distinct points. Testing there with products supported
in disjoint neighborhoods gives zero difference at each such
point by [`same_points`](Readings.lean#L116). This also covers the sector with no
points, where the empty product reads the constant. Only distinct
points are used in the definition of a null label, so
[`same_kernel`](Readings.lean#L130) follows.

To transfer a built theory, its value at strictly increasing times
can be rewritten using equality at distinct points. Its kernel
can be rewritten by the last conclusion. Every other datum is
retained, [`transfer_built`](Readings.lean#L139). To transfer a choice, first transport
the witness to existence in one direction, apply the given choice,
then transport the theory it selects back, [`transfer_chosen`](Readings.lean#L161).
This argument needs no equality of arbitrary extensions on
collision diagonals.

## The two conjugate actions

Assume [`Realized`](Theories.lean#L50). It requires the [closed leaves and lattice
facts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L997-L1019) with a witness to the
word and smoothness conditions for one $H_0$. Given any other
$H$ with `Words` and any chosen family $t$, use the preceding
transfer to return the choice to $H_0$. The facts for $H_0$ and
the closed leaves produce the built theory for that choice and
the clauses used above. We get equality of readings of the
images under $\delta,\tau$, and equality after applying the
conjugation $\rho$, using the star of the theory. This is
[`Realized.ext`](Theories.lean#L55).

For two unbarred actions $T_\alpha$, [`installPair`](Tests.lean#L145) sets
the barred ones by [`bar_apply`](Tests.lean#L148),

$$
       \bar T_\alpha V
          =\rho\!\left(T_\alpha(\rho(\operatorname{lpar} V))\right).
$$

If the old list obeys its mirror identity, apply the second equality of
[`Realized.ext`](Theories.lean#L55) at $\rho(\operatorname{lpar} V)$ to compare the
barred readings. Provided both pairs satisfy the unbarred flux
identities, this proves [`Realized.named_iff`](Theories.lean#L73) for the whole list.
The other six families $\phi,\bar\phi,R,J,\bar J,\Theta$ never
changed. The choice, smooth functions, words and supplied action
also never changed. Hence [`Realized.theories_iff`](Theories.lean#L97) preserves the
precise range of the original quantifier over theories.

This does not prove equality of two arbitrary maps on labels. It
also makes no assertion that a finite-cutoff correlator of their
difference is exactly zero.
