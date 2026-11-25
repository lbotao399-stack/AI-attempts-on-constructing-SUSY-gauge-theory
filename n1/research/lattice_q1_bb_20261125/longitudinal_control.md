# Gauge-parameter diagnostic for the bare improved response

This establishes an exact coefficient identity in the nonzero-mode
Gaussian expansion about trivial links, with linear gauge fixing in
the logarithmic link field. It does not compute the transverse loop
sum, normalize the Ward current, or match the continuum product.

## Longitudinal Hessian

Write E=QO for the endpoint variation and X=EY for its response with
the transported spectator. Both E and Y are gauge invariant
separately. All transports in E are varied. The improved free
chiral null gives E_0=0, where subscripts are powers of g.
For an infinitesimal transformation by exp(g epsilon omega_x)
at each site, the coefficient derivations of the log link are

    delta_0^omega A_e = omega_s - omega_t,
    delta_1^omega A_e = [(omega_s + omega_t)/2, A_e],
    delta_0^omega psi = 0,
    delta_1^omega psi = [omega, psi].

Indeed the left tangent is omega_s - exp(g ad_A) omega_t, and
the inverse differential of the exponential multiplies it by
I - (g/2) ad_A to this order. The spin parameter is a gauge singlet.
For either Z=E or Z=X, gauge invariance and Z_0=0 imply

    delta_0^omega Z_1 = 0,
    delta_0^omega Z_2 = -delta_1^omega Z_1.

The first equality holds as a polynomial and makes each polarized
gauge slot of Z_1 transverse. Applying a second constant field
direction delta_0^eta gives a stronger polarized identity:

    delta_0^eta delta_0^omega Z_2 = -partial_(K[omega,eta]) Z_1,
    K[omega,eta]_e = [(omega_s+omega_t)/2, eta_s-eta_t].

Here partial_K differentiates the log link in direction K and leaves
the fermion unchanged. The commutator of the field-space derivations
gives exactly this direction because the spin-slot commutator is
zero. Nothing says the mixed-color Hessian vanishes. If omega and
eta are arbitrary scalar site profiles along the same color generator,
K is zero on every link. Thus contracting even one same-color
longitudinal pair in Z_2 annihilates it before any other Wick
contraction. This holds for the retained periodic modes, since
their longitudinal vectors are Fourier gradients.

## Consequence for the direct endpoint coefficient

Use the [one-loop inventory](one_loop_inventory.md). Every gauge
propagator in the cubic gauge contraction meets X_1 (self-pairs
at the vertex vanish by color); so does the gauge line in the
Majorana cubic contraction. Their longitudinal parts vanish
separately once the full X_1 is formed. The ghost tadpole is zero
by color. Linear gauge fixing in A introduces no gauge-fixing
cubic vertex. The X_2 Wick terms are independent of the gauge
parameter by the same-color Hessian identity. This argument
does not discard or simplify the separate action and spectator
variations in the full Ward identity.

One can localize the cancellation further. The order-two response
is X_2=E_2Y_0+E_1Y_1. E_1 and Y_0 both have zero first longitudinal
derivative; Y_1 has zero same-color longitudinal Hessian by the
same commutator argument applied to delta_0 Y_1=-delta_1 Y_0.
Thus E_1Y_1 has zero same-color longitudinal Hessian on its own.
The Y_1 correction is still required in the transverse value. In
particular the isolated D2 O_0 Y_0 slopes in the two
[thermal fixtures](d2_gauge_control.md), namely 0 and
-i 74612243/1402480759680 per fixed external color in the stated
convention, must be canceled already by the remaining endpoint
terms (D0 O_2+D1 O_1) Y_0. This specific slope is inferred algebraically
from the isolated finite sum, not remeasured in a momentum loop.

## Exact site-space replay

Run `node longitudinal_path_replay.js` (no dependencies). A
seeded SU(2) color field on the 4 x 4 x 4 x 6 site grid is used
to test the polynomial, not the two thermal momentum fixtures.
The chiral spin relations are imposed on the periodic product of
the parameter and gluino at each site, with an independent
transported color vector for the spectator spin projection. Link
products, inverse paths, complementary averages, and the varied
split lines use Gaussian-integer quaternion coordinates and exact
factorial-scaled series. The test covers split paths +2, -2,
(1,3), (3,1) in the positive axis numbering:

* The exact tree null and first-order gradient null hold.
* For each split and each of three colors the same-color mixed
  gradient vanishes, both on E_2 alone and with the spectator.
* The isolated log-link D2 term has a nonzero mixed gradient for
  these test fields, which is canceled in the full E_2.
* A different-color central stencil gives a nonzero mixed
  Hessian on all four paths and matches the commutator direction
  above. This detects a test that would trivially report zero.

These are algebraic checks on the path wiring. There is no Wick
integration or extraction of Q1(bb) in the replay.
