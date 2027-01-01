# Retained samples and the ordered fit

We study the transfer part of [the charge comparison](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md#L29-L124). The eligible dimension, averaging history and response maps are fixed until explicitly replaced. Use the positive doubled field weights, ordered slots and derivative costs of [ReadingFit](../overlap_reading_fit_20270101/). Below $d$ denotes the maximum doubled weight being fitted.

## The sample equality

For a family $x$ of responses indexed by profile orders, let $x\sim_d y$ mean equality of the complete readings through $d$, including top weight with zero profile order. By [`seen_iff`](VisibleFlow/Seen.lean) this is exactly equality of the bare samples at every retained probe, order and word. Indeed, apply the zero-reading characterization to $x-y$. This comparison respects linear combinations, rotation and the profile shifts used in the fit. In the [shift proof](VisibleFlow/Shift.lean), whenever the shifted sample can contribute, its original profile order is componentwise smaller or equal. Its retained weight therefore still fits. This uses the same $d$ for both columns.

Let $F$ be a linear transfer, $G$ the input rotation, and $T$ the tests. Write $U$ for the induced action of `T.turn` on response families. To pass at $v$ means $U Fv\sim_d FGv$. By [`bare_pass`](VisibleFlow/Bare.lean), compare the bare sample of $FGv$ to the sample of $Fv$ times the phase of that word. For $Gv=zv$ this is equivalent to vanishing on the retained words with phase different from $z$. Equality extends by linearity from any spanning set. Only the input space needs the finite basis in the application.

## Completing the columns

A rotation of the full response space need not have fourth power one. Collect all bare samples of a response in the linear map $P$. Choose a linear section of $P$ on its range and write $D$ for section after $P$. Then $PD=P$. Replace the rotation of a single response by
$$
A x=D(T.\mathrm{turn}\ x)+(x-Dx).
$$
Its samples still rotate by the prescribed phases. Its component in $\ker P$ is unchanged. Since the fourth power of each phase is one, [`cycle_four`](VisibleFlow/Period.lean) follows. Use $A$ also for the induced action on families. The given positive-weight spin has fourth power one by the separating tests on label inputs. No section of a topological quotient or measurability of the auxiliary section is used.

On $G^4v=v$ put
$$
\widehat F v=\tfrac14\big(Fv+A F G^3v+A^2 F G^2v+A^3 F Gv\big).
$$
Cyclic permutation gives $A\widehat Fv=\widehat FGv$. If the tests pass at $G^3v,G^2v,Gv$, each of the last three summands has the readings of $Fv$. This proves [`retained`](VisibleFlow/Orbit.lean). Conversely agreement of the completions for all inputs, together with their exact intertwining, gives the sample test back. In fact **any** intertwining representative for this periodic action with the same readings suffices for the converse. See [`representatives`](VisibleFlow/Criteria.lean).

## Rebuilding the matrix

Assume the incoming columns at each $0<n\le d$ agree through $d$. Prove agreement of all installed columns by induction. At stage $t\le d$ the columns already installed supply the joint fit on the lower list. Each entry in this fit uses one of the permitted shifts. [`Entries`](VisibleFlow/Matching.lean) gives the same linear system and the same lower readings. Hence the subtraction coefficients agree and the two residuals still agree through $d$. Their top readings give **equal pivot maps**. The recursive choice therefore makes the same success or failure decision, and on success the two inverse pivots agree. The new installed columns agree by linearity. [`Agree.build` and `Agree.works`](VisibleFlow/Rebuild.lean) include the unsuccessful case.

This proves equality of both blocks of [Columns (4)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md#L444-L480). Thus the same estimates (5), when available, hold in both directions with identical comparison data. Every entry of the multi-position step (6) is unchanged, including the input scale factor. See [`Agree.five` and `Agree.step`](VisibleFlow/Matrix.lean). A layer originally built beyond $d$ can be rebuilt just through $d$ by coherence. Only the retained readings of its installed columns are asserted equal there. Keeping the spacings and ratios, compose the equal matrices in order. [`route`](VisibleFlow/Route.lean) preserves the length, product of spacings, path at every finite set of positions, and hence both transport directions and the reference map.

## Starting and reading out the actual test

At the start, [`origin`](VisibleFlow/Origin.lean) uses the projected Wick field with the supplied averaging law, stencil and lift. Its exact quarter turn comes from [ColumnTwist](../overlap_column_twist_20270101/). The test on the extra raw transfer at $d$ extends from the roster to all pure labels at $d$. Their rotated inputs are again in that space. This gives all the orbit comparisons needed to preserve the initial fit there. In [`adjust`](VisibleFlow/Start.lean) the transfers on other inputs are completed too, but we do not claim their readings are preserved.

For a pure label, [`solve`](VisibleFlow/Chart.lean) identifies the unique coefficient list by undoing the transport from the reference spacing. Change the initial transfer and all the layers as above while keeping the final stamp and the reference spacing fixed. The very same lists still solve the matching problem on those labels. This preserves each [comparison modulo the exterior kernel](VisibleFlow/Identified.lean). The replacement chart is common to the whole roster at the weight. No interchange of the two eventual quantifiers occurs.

Conversely an original good chart already passes the retained tests. This proves [`checked_iff`](VisibleFlow/Supply.lean). It does not select a common representative across different lattice sizes, or give the comparison with the interacting polynomial without a separate input. In particular full-array intertwining on the original history need not follow from the existence result.
