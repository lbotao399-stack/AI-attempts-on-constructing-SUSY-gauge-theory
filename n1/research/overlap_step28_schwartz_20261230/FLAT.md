# The Ward value of a word in one time slice

[Guide](README.md) · [Measured vacuum selection](MEASURED.md) · [Flux sign](SIGN.md) · [Pauli test](TANGENT.md)

## What has been checked

[`Flat.Components.vanish`](ChargeLimit/FlatBands.lean) proves that a
complex Ward reading is zero from two real tests on a measured
zero-flux extraction. It is intended for $d=\omega(qW)$ or
$\omega(\bar q W)$, where $W$ has odd parity and its points lie on a
common time slice. Derivative labels are allowed. For the sequence
selected by [`Sources.resolved`](ChargeLimit/SelectedFlux.lean), use
the `Measured` and zero-flux clauses on that very sequence.

The argument follows the geometry of
[the 26 December cone note, section 2](../overlap_adjoint_20261205/overlap_forward_cone_dec26.md).
The estimates below use the Hankel differences of the
[local sign proof](SIGN.md) for both the current and the odd word.
There is no input of a forward cone, spectral representation,
Hamiltonian or global Ward identity.

## Inputs in the real test

* Fix the fourth component, side reading $P$ and order $n\ge5$ of
  [`Measured`](ChargeLimit/MeasuredSign.lean). The extra condition
  [`CurrentSides`](ChargeLimit/FlatMeasured.lean) identifies $P$
  with the sum of the three spatial components against the derivatives
  of the fixed cutoff. On $|z|\ge1/2$ these components are continuous
  and have an order-$(n-1)$ time jet on $[0,n]$ with uniform bound
  on the last derivative. The time-even average is used here.
* Average translates of the word with
  $R^{-3}\psi(y/R)$, where $\psi$ is real, smooth, supported in the
  ball of radius $1/8$, of integral one. [An explicit choice](ChargeLimit/FlatAverage.lean)
  is provided. Use the unnormalized spatial cutoff $\zeta(y/R)$
  for the current, with $\zeta$ the fixed cutoff of the sign tests.
  The average preserves the constant reading. The cutoff is one at
  every translated insertion once the unshifted points have norm
  at most $R/4$.
* Let $G(t,z)$ be the real two-word contraction. In the other order
  use $-G(-t,-z)$, the sign of interchanging two odd words. For
  $t\ne0$ require joint continuity and the bound
  $C\min(1,|t|)^{-K}$ for an integer $K\ge0$.
  Set $p=(K+2)(n+3)$. Outside a fixed spatial ball require $C^{3p}$
  dependence on time with last derivative bounded for $|t|\le3p$.
  [`TwoSided`](ChargeLimit/FlatOrders.lean) allows all spatial
  collision points at zero time to lie in that ball.
* Use the two [oriented reflected tests](ChargeLimit/FlatOriented.lean)
  at all sufficiently large radii. Each pairs the current with one
  orientation of the word, with mixed readings $F_R,T_R$ respectively.
  At each smooth real positive-side time smear and all real scalar
  coefficients the two by two form must be positive. Its first
  diagonal is the reflected current trace times a nonnegative
  constant $c$ independent of $R$, allowing for the spin projection
  and profile normalization. Its second diagonal is the corresponding
  spatially averaged word norm. Each entry is continuous on positive
  total times. The time profile itself can change sign.
* The local variation formula is required only with the same
  [smooth time bands](ChargeLimit/FluxSwitch.lean) as in the sign
  proof. For all sufficiently large $R$ and every $0<a<b$ take
  \[
   d=-\int_a^b (F_R-T_R)\theta_{ab}'
       +\int_0^b P_R\,\theta_{ab}.
  \]
  Here $P_R$ is the side reading using the **sum** of the two
  time directions, with the spatial test
  \[
    R^{-1}\int\partial_i\zeta(z/R+y)\psi(y)\,dy
  \]
  in direction $i$. See [FlatFace](ChargeLimit/FlatFace.lean) for
  the exact averaged derivative identity. For the side kernels
  require continuity outside the fixed ball and a time jet of order
  $2p$ on $[0,2p+1]$ there, with last derivative uniformly bounded.
  The [weak slab lemma](ChargeLimit/FlatBands.lean) recovers
  $d=F_R(t)-T_R(t)+U_R(t)$ for $t>0$, where
  $U_R(t)=\int_0^t P_R(u)\,du$.

The analytic and reflection estimates and the local variation
formula must hold for the corresponding current and word on the
same limiting functional. The theorem does not identify or
construct those microscopic insertions.

## Bounds along one family of scales

Take $s\ge1$, $R=s^p$, $t\ge1/s$. Write $A_R$ for the normalized
current panel of the sign theorem. Applying its estimate with
$\sigma=s^{K+2}$, window $\sigma^{n+3}$ and step $\sigma^{-5}$
gives
\[
  0\le A_R(t)\le C_A \sigma^{9-2n}\le C_A s^{-K-2}.
\]
This [small-time estimate](ChargeLimit/FlatWindow.lean) uses the
actual trace remainder. The fixed spatial sides supply it by
[passing finite differences through their integrals](ChargeLimit/FlatPrimitive.lean).

Let $B_R$ be $R^3$ times the sum of the two averaged word norms.
The [normalization and exchange proof](ChargeLimit/FlatNorm.lean)
gives exactly
\[
  B_R(t)=\int\chi(z/R)(G(t,z)-G(-t,z))\,dz,\qquad
  \chi(z)=\int\psi(y)\psi(y-z)\,dy .
\]
The sum has Hankel positivity. Extrapolate it using the order-$3p$
stencil of step $1/s$. In the fixed ball only positive-time values
are needed, costing $O(s^K)$. Outside it, the difference vanishes
at date zero and the cost is $O(R^3s^{-3p})=O(1)$.
[FlatWord](ChargeLimit/FlatWord.lean) thus gives $B_R(t)\le C_Bs^K$.
No odd-polynomial approximation of a spectral variable is needed.

The [two orientations](ChargeLimit/FlatPolarization.lean), used
with coefficients $(x,\pm R^3 y)$ and divided by $R^3$, give
\[
  0\le 2c x^2 A_R(t)+2xy(F_R(t)-T_R(t))+y^2 B_R(t).
\]
This passes from smooth time smears to points at positive time
by [the pulse lemma](ChargeLimit/FlatGram.lean). Take $x=s^{K+1}$
and $y=\pm1$. The [mixed term](ChargeLimit/FlatMixed.lean) is
bounded by $C/s$ even if a diagonal is zero.

The averaged spatial derivative vanishes on the ball of radius
$R/4$ and has $L^1$ norm $O(R^2)$. Consequently
[the face estimate](ChargeLimit/FlatSides.lean) gives
$|\Delta_{1/s}^{2p+1}U_R(0)|\le C R^2s^{-2p-1}=C/s$.
Extrapolate $d-U_R$ at the same step from positive dates.
Since $U_R(0)=0$, [the last stencil](ChargeLimit/FlatRemainder.lean)
gives $|d|\le C'/s$ for all large $s$, hence $d=0$.
The proof assembles in [FlatMeasured](ChargeLimit/FlatMeasured.lean)
and [FlatBands](ChargeLimit/FlatBands.lean).

The restriction to a single time slice enters through the two
orderings and the band identity at arbitrarily small positive
times. Extending an identity of this kind to separated words with
different times requires further arguments.
