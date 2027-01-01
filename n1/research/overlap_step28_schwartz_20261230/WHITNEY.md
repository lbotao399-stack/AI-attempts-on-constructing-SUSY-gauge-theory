# The constrained quadratic action on the doubled gauge lattice

[Guide](README.md) · [Exact Haar reduction](REDUCTION.md) · [Two equations](EQUATIONS.md) · [Channel](CHANNEL.md) · [Verification](VERIFY.md)

The real quadratic problem here is the one in the
[stationary chart note](../native_referee_source_packet130_20261230/PR1639-target-hard-two-actual-stationary-chart-and-flat-Schur-kinetic-metric-dec30.md)
(blob `adc77a45b2c1730dcffd7e24e9573cfada92701f`).
The following proofs hold at every positive period. They include
period one, the periodic seam and flat gauge directions.

## What is minimized

Work with one real color and one forward coordinate per oriented
positive link. On a torus let $\Delta_i f(x)=f(x+e_i)-f(x)$ and
$(dA)_{ij}=\Delta_i A_j-\Delta_j A_i$. Write
$E(A)=\sum_{i,j,x}(dA)_{ij}(x)^2$. Both orientations occur in
this convention. A common positive action prefactor cancels in
the comparison. On the coarse torus put $s_x=2x+1$ coordinatewise,
the article's `Paper.fineSite`. Impose the linearized two-link constraint

\[
 (Da)_i(x)=a_i(s_x)+a_i(s_x+e_i)=A_i(x).
\]

For coarse $A$ write $K(A)=\min_{Da=A}E(a)$ and $G(A)$ for the
minimizing fine curvature. [`Whitney.bounds`](ChargeLimit/WhitneySchur.lean)
gives

\[
 \tfrac14 E(A)\le K(A)\le E(A),\qquad
 E(a)=K(A)+\|da-G(A)\|_2^2\quad(Da=A).
\]

The second identity is `Whitney.pythagoras`. The minimizing
curvature is unique and linear in the coarse link table. For
example, $K(A)=0$ exactly when $dA=0$, including nontrivial flat
directions. The proof keeps the freedom to add gradients with zero
coarse restriction.

## The explicit extension

[The 16-corner bijection](ChargeLimit/WhitneyCell.lean) writes every
fine site uniquely as $s_x+b$, $b\in\{0,1\}^4$. For a real scalar
function $f$ define

\[
 I_b f(x)=2^{-4}\sum_{c\in\{0,1\}^4} f(x+b\wedge c).
\]

Here $b\wedge c$ is the vector of componentwise products.
[Pairing the terms](ChargeLimit/WhitneyMidpoint.lean) makes each
high bit an arithmetic midpoint. Let $b\setminus i$ clear bit $i$.
The [link extension](ChargeLimit/WhitneyLift.lean) and
[its exact curl](ChargeLimit/WhitneyCurl.lean) are

\[
 (WA)_i(s_x+b)=\tfrac12 I_{b\setminus i} A_i(x),\qquad
 (dWA)_{ij}(s_x+b)=\tfrac14 I_{b\setminus\{i,j\}}(dA)_{ij}(x).
\]

Each of the two designated halves contributes $A_i(x)/2$.
[Jensen's inequality](ChargeLimit/WhitneyUpper.lean) at each
corner and periodic translation give $E(WA)\le E(A)$. The sum
over 16 sites cancels the square of $1/4$. In the other direction,
[the exact sum over four tiles](ChargeLimit/WhitneyDown.lean)
for every coarse curl and [disjointness at a fixed plane](ChargeLimit/WhitneyLower.lean)
give $E(Da)\le4E(a)$.

Finally $dWA+d(\ker D)$ is exactly the affine space of possible
fine curvatures. A [finite duality argument](ChargeLimit/WhitneyProjection.lean)
projects off the [subspace $d(\ker D)$](ChargeLimit/WhitneyLinear.lean).
The residual is attained, is orthogonal to that subspace, and
gives the asserted minimum. The upper bound uses a trial field.
Even at the quadratic level it would be incorrect to identify
the trial and minimizing fields from that bound alone.

The comparison concerns the constrained quadratic action. The
nonlinear chart and the integrated gauge density require further
estimates, including the rough part of the same signed law.
