# The constrained quadratic action on the doubled gauge lattice

[Guide](README.md) · [Exact Haar reduction](REDUCTION.md) · [Group paths](TREE.md) · [Two equations](EQUATIONS.md) · [Channel](CHANNEL.md) · [Verification](VERIFY.md) · [Relative gauge](FOREST.md)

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

## Principal coefficient and the force tested on a single link

There is a volume-independent estimate one order beyond comparison.
Let $L=\sum_k\Delta_k^*\Delta_k$ act on each edge component,
and write $S(F)=\sum_{i,j,k}\|\Delta_k F_{ij}\|_2^2$.
The norms and dot products use counting measure, with no power of
the period in front. The constants below are upper bounds.

* [Approximation of the minimizer](ChargeLimit/WhitneyKinetic.lean)
  gives $\|G(A)-dWA\|_2\le512\sqrt{S(dA)}$.
* [`kinetic`](ChargeLimit/WhitneyKinetic.lean) gives
  $0\le E(A)-K(A)\le262160\,S(dA)$.
* For every test direction $B$, including one supported on one link,
  [`principal`](ChargeLimit/WhitneyForce.lean) gives
  \[
  \left|\left.\frac{d}{dt}\frac{E(A+tB)-K(A+tB)}2\right|_{t=0}\right|
       \le1048640\,\|L^2 A\|_2\,\|B\|_2.
  \]
  On a real mode $LA=qA$, [`eigen`](ChargeLimit/WhitneyForce.lean)
  replaces $\|L^2A\|_2$ by $q^2\|A\|_2$. In particular the coefficient
  of the leading Maxwell term in this normalization is one.

The proof has three steps. First,
[the variance identity](ChargeLimit/WhitneyVariance.lean) bounds
both $\|I_b f-f\|_2^2$ and $\|f\|_2^2-\|I_bf\|_2^2$ by the
mean square cost of translating by $b\wedge c$.
[A walk of at most four steps](ChargeLimit/WhitneyTranslate.lean)
bounds this by $16\sum_k\|\Delta_k f\|_2^2$. Thus the
[loss on the trial field](ChargeLimit/WhitneyLoss.lean) is at most
$16 S(dA)$.

Second, take $Z=da$ with $Da=0$. Let $\Phi_z$ sum the four
fine plaquettes in the $ij$ plane based at $s_x+z$.
Then $\Phi_0 Z=0$. Translating this tile one fine step changes it
by [two coarse differences](ChargeLimit/WhitneyStrip.lean),

\[
 \Phi_{z+e_k} Z-\Phi_z Z
 =\Delta_i (Z_{kj}(s_x+z)+Z_{kj}(s_x+z+e_j))
 -\Delta_j (Z_{ki}(s_x+z)+Z_{ki}(s_x+z+e_i)).
\]

[Summation by parts](ChargeLimit/WhitneyFlux.lean) now costs only
one difference of a coarse test. [A count of the anchors](ChargeLimit/WhitneyAnchor.lean)
and the interpolation error give
[the pairing estimate](ChargeLimit/WhitneyOff.lean)
$|\langle dWA,Z\rangle|\le512\sqrt{S(dA)}\,\|Z\|_2$.
For $Z=dWA-G(A)$ the left side is $\|Z\|_2^2$ by orthogonality.
This explains the additional $512^2$ in the kinetic estimate.

Finally let $R(A,B)$ be the [derivative displayed above](ChargeLimit/WhitneyDerivative.lean).
It is a symmetric positive semidefinite form. Cauchy–Schwarz and
[the discrete Hessian identity](ChargeLimit/WhitneyHessian.lean)
first give $|R(A,B)|\le1048640\|LA\|_2\|LB\|_2$.
[Translation invariance](ChargeLimit/WhitneyInvariant.lean)
uses a translation by **two** fine steps in the constrained minimum,
hence [`transfer`](ChargeLimit/WhitneyTransfer.lean) gives
$R(A,LD)=R(LA,D)$. Write
[$B=LD+B_0$](ChargeLimit/WhitneyDecomposition.lean)
with $LB_0=0$ and $\|LD\|_2\le\|B\|_2$. Then $R(A,B_0)=0$.
Applying the mixed estimate to $R(LA,D)$ yields the claim
without estimating the inverse of $L$.

[The group calculation](TREE.md) identifies this minimum with the
least quadratic coefficient over all differentiable lifts of a fixed
coarse SU(2) path, including the cutoff-dependent factor. The
nonlinear chart and the integrated gauge density require further
estimates, including the rough part of the same signed law.
