# Complete cubic-endpoint Wick family on the straight split

This is the full bare <E2 Y0>_0 family, on the same 4^3 x 6
straight-split fixture as [the two-mode check](transverse_endpoint_mask_fixture.md).
It uses the trivial-link Feynman gauge covariance, omits the full gauge
zero mode, and fixes the external K=(1,0,0,0) in pi/2 units, the two-step
(+2,+2) transporter and the indicated F13–gluino spectator.
The effective tangent is exp(-iK.x) m_mu T_d after the free gluino
contraction. The common external Fourier factors are stripped.

For m=(0,0,1,i), the sum over all 383 momenta and all four internal
gauge directions, divided by i, is

| Internal polarization | Value |
|:--|--:|
| 1 | 202339/15375360 |
| 2 | 134243/14192640 |
| 3 | 5820173/52715520 |
| 4 | -83118911/738017280 |
| Total | 2150917/105431040 |

The external contraction -i/2 and the internal normalization
1/384 are included. The other row m=(1,i,0,0) vanishes separately
in all four polarization sums. In this fixture reversing axes 3
and 4 leaves the split, K and that row unchanged, leaves the
two-curvature product unchanged, and reverses the sign of the
single external direction-3 gauge leg. The internal waves of
opposite momenta have compensating link-origin phases; the loop
denominator and zero-mode convention also respect the reflection.
This explains the alternate-row null without a numerical tolerance.

## Replay and normalization

Run `node transverse_e2_sweep.js`. Squarefree tagged path coefficients
use integer arithmetic in Z[i][z] with z=exp(i*pi/6) and z^2=1+i z.
Each mask has just one quaternion basis element, the XOR of its
selected color indices. The coefficient is scaled by its gauge-degree
factorial. Translation multiplies each mask by the phase of the sum
of its selected momenta. Thus the rooted clover can be computed once
per plane at the origin and then transported to the complementary
sites. This still differentiates both complementary path factors and
both split path factors. The spin starts on the Q tag; only periodic
effective tangent waves are used after the free spin contraction.

For this path length the signed count in any path coefficient is small
enough for integer-exact binary64 arithmetic: each unweighted monomial
is a signed twelfth root, each complete rooted path term has at most
20 links, and at most 2*20^4 labelled tag assignments. The two weighted
curvatures contribute a total absolute weight at most 1024^2 and the
factorial at most 6, leaving ample headroom for intermediate ring
products. The mode accumulation is BigInt. The two-evaluation formula
9u+6v is used only in the full symmetric internal sum; w at q is v at
-q. The raw polynomial carries H=-R/(524288*6), and the loop
accumulation clears the propagator denominator by 720720. After the
color factor 1/2, the external -i/2 and the box factor, multiply each
raw sum by i/(4*524288*6*384*720720).

In the same conventions the next X2 family, <E1 Y1>_0, has two
nonzero equivalent crossed gauge pairings. The internal pairings
vanish by the antisymmetric SU(2) color tensor. With each differentiated
vertex supplying 1/2!, the aligned representative has factor
+3=2*6/(2!*2!) after color is stripped. The sign uses the original
ordered Majorana contraction, and the Y1 kernel must include its
transport path. No value of that family is asserted here.

This is one Wick family in one specified gauge and one finite-box
kinematic fixture. The remaining families, full Ward sum and
renormalized Q1(bb) contact are not supplied by these numbers.
