# The affine quarter on the actual minimizing velocities

[Group paths](TREE.md) · [Integrated spin](CONDITIONAL.md) · [Equation signs](ADAPTER.md) · [Insertion definitions](CLOVER.md) · [Verification](VERIFY.md) · [Signed force on optimal curves](SCORE.md)

Keep the coarse path $V$ and fine path $U$ of the [group
calculation](TREE.md), with $U$ attaining the least quadratic
coefficient. Write $F^a=dA^a$ and $G^a=G(A^a)$ in physical
coordinates $T_a=-i\sigma_a/2$. All bounds hold independently
of the periods, with counting norms. Let $L$ be the positive
coarse Laplacian on each component.

## Two distinct measurements

For a plaquette table $F$, denote by $C_{ij}F(x)$ the mean of
its $ij$ components based at $x,x-e_i,x-e_j,x-e_i-e_j$.
For a fine table $Z$ put $C^f_{ij}Z(x)=C_{ij}Z(s_x)$.
Use the *same* color, site and orientation conventions on both
lattices. The [joint estimate](ChargeLimit/LeafBounds.lean) is

\[
 \|4C^f_{ij}G^a-C_{ij}F^a\|_2\le 2048\,\|L F^a\|_2,\qquad
 \|4G^a_{ij}(s_\cdot)-F^a_{ij}\|_2\le 2048\,\|\Delta F^a\|_2.
\]

Here the norms on the right sum over all ordered planes.
The first estimate is for the centered auxiliary clover.
The second is for the original forward `Paper.fieldStrength`.
The definitions [`discrepancy`](ChargeLimit/LeafReadout.lean)
and [`forwardError`](ChargeLimit/LeafBounds.lean) actually
differentiate the SU(2) observables along the paths. The inequalities
apply to **every** minimizing velocity, including when the full
cutoff weight is used with positive scalar factor $z_\beta$.
For $LA^a=qA^a$ the [centered bound](ChargeLimit/LeafGain.lean)
is $2048|q|\|F^a\|_2$.

## Why centering gains a derivative

[The four oriented loops](ChargeLimit/LeafLoop.lean) give the four
anchored curls with the respective signs. Those signs cancel the
orientation factors of `Clover.curvature`. The [Pauli coefficient](ChargeLimit/LeafSample.lean)
is $-\frac12 C^f_{ij}G^a$ and the physical coefficient is
$C^f_{ij}G^a$. For the [trial curvature $dWA$](ChargeLimit/LeafTrial.lean)
of the [Whitney interpolation](WHITNEY.md), four times this last sample
is **exactly** the centered coarse curl.

Put $Z=dWA-G(A)$. The anchor tile sums of $Z$ vanish.
Four times its clover sample is a single tile translated by
$z=-e_j-e_i$. Write $S_k(B,y)(x)=B(s_x+y)+B(s_x+y+e_k)$.
[Moving the tile back in two steps](ChargeLimit/LeafTile.lean) gives

\[
 4C^f_{ij} Z =
 \Delta_j S_i(Z_{ji},-e_j) - \Delta_i S_j(Z_{ij},z).
\]

[Uniqueness of the minimizing curvature](ChargeLimit/LeafTranslation.lean)
makes each coarse difference of $Z$ the defect of the differenced
coarse input. The [estimate of one strip](ChargeLimit/LeafDerivative.lean)
therefore costs at most $2\cdot512\,\|L dA\|_2$, by
$\|\Delta\Delta_k F\|_2\le\|LF\|_2$. This is the second difference
in the centered bound. For the [forward sample](ChargeLimit/LeafForward.lean)
one uses the defect bound at the single anchor.

## What happens to the actual letters

[`Tangent.paper_current` and `Tangent.clover_current`](ChargeLimit/LeafCurrent.lean)
differentiate both matrix orders with the article gamma matrices
and the literal Grassmann generators. Every complex linear
functional on the finite exterior algebra is allowed as probe.

For the spin response the [one-letter formula](ADAPTER.md)
contains the moving overlap $D(V(t))$. The weight stays positive
[near the base](ChargeLimit/LeafRegular.lean), so this matrix is
continuous there. The flat clover vanishes. The [product rule at
a vanishing factor](ChargeLimit/LeafProduct.lean) then gives, at
[every optimal lift](ChargeLimit/LeafOptimal.lean),

\[
 \left.\frac{d}{dt}\phi\big((4/\beta)E_H(U(t))\big)\right|_{0}
 =-\phi\big(X(C^fG,D(1))\big).
\]

Here $X(F,D)=2\gamma(F)D\lambda$ with the stated order of the
single letter. Thus the factor $-1/4$ against the centered coarse
spin insertion has an explicit tensor error as above. This does
not bound the size of the probe or the higher-field Wick terms
under the signed measure. The measured linearization and the
nonlinear transport estimate are separate steps.
