# Point probes and the invariant component

The starting question comes from [Sectors §6, in particular
(14)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L484-L531).
How can a Euclidean four-point function bound fluctuations across
sectors in a reconstructed mixture? The proof has three stages.

## A point and a pair

Write `κ(t)` for a Schwartz heat kernel, `A` for the reconstructed
point vectors and `φ` for the real-time field. A single point at
positive time `t` and spatial position `x` acts on the vacuum by
`φ(V, shift x (κ t)) Ω`. [The single-point proof](PmvOne.lean)
uses the point-field step and the [exchange of the two
smearings](PmvSwap.lean) on an invariant vector. The cone calculation
in [PmvCone](PmvCone.lean) identifies the action of the heat kernel.
No point value of a real-time operator is taken.

For `d,s,t > 0` use two Euclidean times `d` and `d+s+t`, labels
`star W,V` and spatial positions `x,y`. Against every smooth fixed
vector `u` the [pairing](PmvPair.lean) is

~~~
⟨φ(W, shift x (κ s)) u, φ(V, shift y (κ t)) Ω⟩.
~~~

This identity controls the fixed component. It does not identify the
entire pair vector with an undamped product on the vacuum. The first
time `d` can be chosen freely because the bra is invariant.

For the point vectors' inner product, [join](PegClaim.lean) reverses
the first list, reflects its positions, takes its label adjoints and
appends the second list. [The proof](PegEnd.lean) uses the
reconstruction pairing and uniqueness of continuation, then the
ordered value clause for the same `Built` witness.

## Scaling and the square

[The dilation](PmvDilation.lean) has value `g(x)` at `r • x`. On the
spectral cone its pairing with a field agrees with the shifted heat
profile at scale `r`, including the Jacobian. [The mass
identity](PmvTest.lean) and the zero row sums give exactly zero
integral for the lifted profiles for each positive scale.

[Expand the word](PvwWord.lean) and [sum over the row](PvwExpand.lean).
The invariant projection of the sum of pair vectors is the projection
of the mixed product vector. The two squared norms before projection
need not agree. [The Euclidean sums](PfRead.lean) give the Gram
entry and the squared norm of the sum of pair vectors, retaining the
off-diagonal terms between different rows.

## Projection and order of limits

Orthogonal projection contracts the norm. Subtract the squared norm of
the same Gram entry. [PfBound](PfBound.lean) turns any strict upper
bound on this difference into a normalized variance test by the
[strong heat limit](../overlap_heat_projection_20261231/ThtEnd.lean).
It is legitimate to choose this last real-time smearing separately at
each scale. The Euclidean displacement in units of the scale was
already chosen before the tail of the sequence.

[PscEnd](PscEnd.lean) spends part of the tolerance on replacing the
limiting matrix entry by the observed one, then applies the existing
sector argument to every admissible decomposition. The massless and
regulated versions use the same reduction. Only their remaining
contact and mass inputs differ.

The reconstruction point vectors and their analytic boundary values
are inherited from [the reconstruction
leaves](../reconstruction_leaves_20261230/README.md). The
[preceding proof guide](../overlap_heat_projection_20261231/PROOF.md)
records the spectral and variance arguments and earlier credits.
