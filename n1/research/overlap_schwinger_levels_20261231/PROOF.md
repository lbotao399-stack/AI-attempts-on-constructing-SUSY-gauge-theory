# From derivative labels to a fixed-time comparison

## The slots

At level `q` write `T q γ` for the component whose test carries the
multi-index `γ`. Its values lie in dimension at most
`(n − 2 |γ|)/2`. [The full expansion](LvcClaim.lean) is indexed by all
functions choosing one allowed multi-index independently for every
slot. [LvcGrid](LvcGrid.lean) and [LvcParts](LvcParts.lean) split this
finite sum. The [one-slot identity](LvcSlot.lean) uses the existing
integration-by-parts and reflected derivative theorems in
[FreeLevel](../lattice_gap_dag_20261229/LatticeDag/FreeLevel.lean).
Taking a time derivative after reflection would change the sign.

For the four-slot word the unstarred labels are `V,W,W,V`. Slots 0
and 2 are reflected. The shifts of the pre-reflection profiles are
`d,−d,−d,d`. [LvwTurn](LvwTurn.lean) changes their signs in the
reflected slots. [LvwStar](LvwStar.lean) removes a double adjoint
inside the Schwinger value using the null-label relation. There is
no assumption that the raw double adjoint is the identity.

## The long-distance limit

The [pair packets](../overlap_schwinger_profiles_20261231/SliPair.lean)
are actual Hilbert vectors. Increasing `d` by `s > 0` translates both
imaginary times in each packet by `r s`. [LchFlow](LchFlow.lean)
identifies the new vector with its heat evolution. The heat operator
passes inside the compact Bochner integral, and the four-slot sum is
the squared norm of the packet sum.

[LchLimit](LchLimit.lean) keeps `r > 0` fixed, so the heat time tends
to infinity. On a single vacuum line the overlap is the pair sum.
For a mixture, [LchMixture](LchMixture.lean) instead uses the full
invariant projection and the [centered variance
identity](../overlap_heat_projection_20261231/PROOF.md). Contraction
gives a lower bound on every excess. Its limiting value is also the
greatest lower bound. This argument requires no monotonicity assertion
for the four-slot functional.

## The short-distance limit

Fix the two labels and a tolerance. In the comparison theory at scale
one, choose a positive integer increment large enough by clustering.
Only then apply the assumed short-distance upper bound at this fixed
increment. [LrfEnd](LrfEnd.lean) obtains the required strict
eventual bound. The [smooth transfer](../overlap_schwinger_profiles_20261231/PROOF.md)
gives the sector result. This is the order in the variance step of
[Sectors §6](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L484-L531).
The proof does not exchange the short-distance limit with the
large-time limit.
