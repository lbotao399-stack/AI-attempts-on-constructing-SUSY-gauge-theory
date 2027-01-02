# Literal signed stored coordinate missing module candidate

Pinned main 4bdfc2e66e84f2767eaf084ee90b821a5eedc810.
ActualFirstSignedPhysicalStoredRead432.lean is a source candidate for
the missing original import, using the exact existing Paper.Functional
fineSite and GaugeField types, rather than a fresh finite gauge law.

The actual signed coordinate type is the product of all 24 permutations
of Fin 4 and all 16 independent Boolean signs, consistent with every
existing projection h.1 and h.2 in the pinned callers. Its exact
cardinality is 384, its prescribed real channel weights 1/384 sum
to one; the code includes both elementary candidate theorems.
The existing caller formula
actualFirstSignedSite432 h x j = ± x(h.1.symm j)
is used literally, with true Boolean positive. For the inverse
signed channel permutation is h.1.symm and the sign at output j is
h.2(h.1.symm j), not the unpermuted sign.

The centered physical MID map uses center + S(x−center).
The actual raw fine map uses the odd raw pivot fineSite(center)
and applies the same signed displacement. The stored positive
link label of a negative signed axis has its predecessor in
the transformed direction, and the corresponding field value
is inverted. The generic signed stored map with a fixed center
has an explicit inverse given by the inverse channel: a negative
mapped stored predecessor is taken under the inverse signed map
to x+e_i, and its inverse negative stored predecessor then
restores x. This is the actual physical stored-link equivalence,
not a supposed equivariance of arbitrary even-site hard parents.
Both MID and raw link maps reduce to this exact generic map.
The route-step signed axis map retains both orientations.

Definition order and argument shapes were checked against
ActualOldSignedPhysicalOrientedAnchor432.lean,
Step05-ActualFirstSignedCompoundRootParent432-source-draft-dec31.lean,
ActualFirstFlatSignedRouteReads432.lean and
Step05-ActualFirstHeldSignedFineNativeMeasurable432-source-draft-dec31.lean.
In particular the latter physical field read uses the same stored
positive/inverse choice. The original signed module alias was not
located in the pinned source roster; this is an explicit proposed
source, not proof that an existing hidden alias has been found.
No global native import resolution or strict elaboration is claimed.

The separate small signed cardinality proof and prior cross-namespace
Q2 geometry bridge remain in strict replay queue on the shared
4.32.0 environment. This source can be elaborated once the actual
Paper.Functional object and the genuine dependency closure are
available, without changing any original physical regulator.
