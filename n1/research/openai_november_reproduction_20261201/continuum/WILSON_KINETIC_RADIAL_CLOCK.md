# Exact positive heat-clock representation of the Wilson kinetic convolution

Let \(K_\beta\) be the normalized single-link Wilson convolution
with density proportional to \(\exp(\beta \operatorname{Re}U)\)
on \(SU(2)\). This is the positive kinetic factor itself, not
a fieldwise positivity assertion for the interacting AP measure.
It has an exact mixture representation by genuine heat kernels
at positive random angular times. The representation yields
uniform all-representation form bounds without assuming the
kinetic logarithm is exactly a multiple of the Casimir.

Identify \(SU(2)\) with the unit sphere \(S^3\) of quaternions,
with its round unit metric. Put \(t=1/\beta\). Start standard
Brownian motion in \(\mathbb R^4\) at \(x\in S^3\), and write its
radius \(R_s\). Conditional on \(R_t=1\), define
\[
 A=\int_0^t R_s^{-2}\,ds .
\]
With \(\Delta\) the round spherical Laplacian, the kernel is exactly
\[
 K_\beta=\mathbb E\!\left[e^{A\Delta/2}\mid R_t=1\right] .
 \tag{1}
\]
To see the separation directly, construct the four-dimensional
Bessel radius and an independent angular Brownian motion on
\(S^3\) started at \(x\). Run the angular motion at time
\(\int R_s^{-2}ds\). The polar generator of their recombination is
\(\frac12(\partial_r^2+3r^{-1}\partial_r+r^{-2}\Delta)\), so by
uniqueness of the Euclidean Brownian law it produces the original
process. The radius stays positive almost surely; conditioning
its endpoint is defined by the positive radial transition
density (equivalently via the ordinary Gaussian bridge
disintegration in the next paragraph). Since the endpoint
conditioning involves only the radius, the conditional angular
kernel is the stated positive radial mixture. On the other
hand, the Euclidean transition density at \(y\in S^3\) is
proportional to \(\exp(-|x-y|^2/(2t))\), hence to
\(\exp(\beta x\cdot y)\). This is precisely the original
normalized convolution with respect to \(SU(2)\) Haar.

## Uniform estimates on the conditioned clock

There are constants \(c,C>0\) for \(\beta\ge1\) such that
\[
 c/\beta\le \mathbb E[A\mid R_t=1]\le C/\beta,\qquad
 \mathbb P(A\ge c/\beta\mid R_t=1)\ge c .
 \tag{2}
\]
Condition further on endpoint \(y\in S^3\). At time \(s\) the
Euclidean bridge is Gaussian with mean
\(m_s=(1-s/t)x+(s/t)y\) and coordinate variance
\(\sigma_s^2=s(t-s)/t\). The elementary four-dimensional
inverse-square Gaussian identity is
\[
 \mathbb E\|m+\sigma Z\|^{-2}
 =\frac{1-e^{-\|m\|^2/(2\sigma^2)}}{\|m\|^2},
\]
with limit \(1/(2\sigma^2)\) at \(m=0\), for standard Gaussian \(Z\).
It follows by integrating
\(\mathbb E e^{-u\|m+\sigma Z\|^2}\) in \(u\) and changing variables
\(v=u/(1+2\sigma^2u)\). When \(\|x-y\|\le1/2\), the mean norm is
at least \(1/2\) throughout, so the conditional clock expectation
is \(O(t)\). For any other endpoint, the same inverse-square
bound is \(O(1)\) when \(s/t\) is outside \([1/4,3/4]\), because
the mean norm there is again at least \(1/2\).
In the interior the bound \(1/(2\sigma_s^2)=O(1/t)\) holds, so
even this endpoint's total clock expectation is only \(O(1)\).
The angular endpoint probability of \(\|x-y\|>1/2\) is
\(O(t^{-3/2}e^{-1/(8t)})=O(t)\): compare its Gaussian exponent
with the spherical cap of radius \(\sqrt t\), whose Haar
measure is bounded below by \(c t^{3/2}\). This proves the
upper bound on the conditioned clock.

For the lower estimates, uniformly in \(y\) the bridge satisfies
\(\mathbb E[R_s^2\mid y]\le1+t\). Thus with probability at least
one half, \(\int_0^t R_s^2ds\le 2(1+t)t\). Time Cauchy–Schwarz
gives \(A\int_0^t R_s^2ds\ge t^2\), proving the positive
clock event and its mean lower bound. Neither estimate fixes
individual angular histories.

## Consequences for the actual Wilson kinetic operator

Write \(C=-\Delta\). On spherical harmonics of degree \(n=2j\)
its value is \(n(n+2)=4j(j+1)\). The exact normalized Wilson
multiplier in that representation is
\[
 k_j=\frac{I_{2j+1}(\beta)}{I_1(\beta)}
     =\mathbb E e^{-2j(j+1)A}.
\]
The first equality also follows by integrating the class
character \(\sin((2j+1)\vartheta)/\sin\vartheta\) against
\(\sin^2\vartheta e^{\beta\cos\vartheta}d\vartheta\), using the
Bessel recurrence for two successive even-spaced orders.
Mean-clock Jensen yields \(-\log k_j\le C_1 j(j+1)/\beta\)
for all \(j\), not only the low angular momenta.
Using the event in (2) gives the complementary saturated bounds
\[
 c_1\min\{j(j+1)/\beta,1\}\le 1-k_j
 \le C_1\min\{j(j+1)/\beta,1\}.
\]
For a tensor product on the lattice this supplies, as quadratic
forms,
\[
 c_1\sum_e \min\{j_e(j_e+1)/\beta,1\}
   \ \preceq\ -\log K\ \preceq\
 C_1\sum_e j_e(j_e+1)/\beta .
\]
They restrict to the physical gauge space since all these link
central operators commute with gauge transformations. The two
bounds are genuine spectral comparisons, but they cannot be
subtracted before and after conjugation by an odd probe to
bound a signed energy **difference**: the missing first-order
term need not have a sign.

The product representation uses independent clocks on different
links, not one global common time. It also does not assert that
\(K^{1/2}\) is the same type of heat-clock mixture. A physical
AP application still needs the Wilson–Majorana \(F\) factor,
its marked commutator, and the original normalized trace. In
particular (1) alone does not prove the desired odd transfer
gap or the physical one-step defect.
