# Localizing the normalization error away from the thermal resonance

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C14 and C18 at B08.5.  Li Botao, human operator.
OpenAI Codex, 16 December 2026.  Input main
`0f28d7f32b6b09ca73ebfbbac58a418bc5c0b546`.

The [toron-safe event](overlap_toron_event_dec16.md) used a global
mean-square comparison with the flat quadratic.  That is stronger than
needed and is poorly adapted to the charged thermal resonance, where the
flat Dirac gap closes.  Here the comparison is required only on the
nonresonant holonomy event.  The result remains under the unrestricted
terminal top law and retains every topological and accidental kernel.

## 1. A one-parameter family of safe torons

Keep `N=32b`, `b=3^i>=3`, the actual terminal top-law probability
`mu`, its quadratic `A(U)`, and the measurable flat representative
`H(U)` of the preceding note.  For the fundamental temporal holonomy
write

$$
 H_0=\operatorname{diag}(e^{i\theta},e^{-i\theta}),\qquad
 0\le\theta\le\pi.
$$

For `0<h<=pi` set

$$
 \begin{aligned}
 \Delta(\theta)
 &=\min_{k\in\mathbb Z,\ q\in\{-1,0,1\}}
       |(2k+1)\pi+2q\theta|,\\
 \mathcal E_h&=\{\Delta(\theta)\ge h\}.
 \end{aligned}                                                     \tag{1}
$$

The adjoint color phases are `0,+2 theta,-2 theta`; therefore (1)
keeps all three colors at thermal phase distance at least `h`.
Spatial flat holonomies are unrestricted.

For the free overlap symbol, the argument of
[the mean-gap note](overlap_mean_gap_dec16.md) gives

$$
 \sigma_{\min}(D_{\rm flat})\ge
 \sin {h\over2N}\ge {h\over\pi N}.
$$

With `alpha=2/(b-1)` and `alpha N<=96`, the exact Schur identity
then gives, uniformly on `E_h`,

$$
 \boxed{\displaystyle
 \sigma_{\min}(A_{\rm flat})\ge
 g_h:={h\over h+96\pi}.}                                        \tag{2}
$$

This bound includes every terminal row and every spatial toron.

## 2. Only the safe-event error is charged

Let `mu_H` be the holonomy marginal of the actual top law and let
`nu` be a reference probability on the flat moduli.  Define only two
errors,

$$
 \begin{aligned}
 \epsilon_h&=|\mu_H(\mathcal E_h)-\nu(\mathcal E_h)|,\\
 \delta_h&=E_\mu\left[
  1_{\mathcal E_h(H(U))}
  \|A(U)-A_{\rm flat}(H(U))\|_{\rm HS}^2\right].
 \end{aligned}                                                     \tag{3}
$$

No comparison of the laws or quadratics is imposed on the resonant
complement.  Weyl and Markov on `E_h` give

$$
 \boxed{\displaystyle
 \Pr_\mu\{\sigma_{\min}(A)\ge g_h/2\}
 \ge \nu(\mathcal E_h)-\epsilon_h-{4\delta_h\over g_h^2}.}    \tag{4}
$$

Indeed the actual safe event has probability at least
`nu(E_h)-epsilon_h`.  On it, failure of the event on the left forces
`||A-A_flat||_op>g_h/2`.  The squared Hilbert--Schmidt error in (3)
pays exactly the last term.

Let `l=3*32^4`.  The one-power prediction identity now gives

$$
 \boxed{\displaystyle
 {Z_b\over Z_0}\le
 \left[
 {g_h^2\over4}
 \left(\nu(\mathcal E_h)-\epsilon_h-
                   {4\delta_h\over g_h^2}\right)
 \right]^{-l}}                                                    \tag{5}
$$

whenever the inner parentheses are positive.  This is a direct uniform
bound in the original massless vacuum units.

## 3. The discarded means and the chiral variance are both present

Let

$$
 M(H)=E_\mu[A\mid H],\qquad
 V(H)=\operatorname{Re}M(H)-M(H)^*M(H).
$$

The circle identity `Re A=A^*A` and conditional orthogonality give
the exact decomposition

$$
 \boxed{\displaystyle
 \delta_h=E_\mu\left[1_{\mathcal E_h(H)}
 \left\{
 \|M(H)-A_{\rm flat}(H)\|_{\rm HS}^2+
 \operatorname{Tr}V(H)
 \right\}\right].}                                             \tag{6}
$$

Thus a calculation through a finer conditioning must include the
variance of the conditional means when that conditioning is discarded.
The second term in (6) is exactly the contracted connected four-gluino
term plus the index covariance of the chiral sum rule.  Equation (6)
uses the supersymmetric chiral structure before blocking; it does not
replace the physical source by a soft probe.

Topological or accidental kernels on the safe event are automatically
expensive in (6): (2) and Weyl force an order-`g_h` discrepancy.  No
kernel sector is conditioned away.

## 4. Explicit Haar benchmark and the translated-gain closure target

Under normalized `SU(2)` Haar measure on the conjugacy angle,
`(2/pi)sin^2(theta)dtheta`, (1) is

$$
 \theta\in\left[0,{\pi-h\over2}\right]
 \cup\left[{\pi+h\over2},\pi\right].
$$

Consequently

$$
 \boxed{\displaystyle
 \nu_{\rm Haar}(\mathcal E_h)
 =1-{h+\sin h\over\pi}.}                                       \tag{7}
$$

At `h=pi/2`, (2), (4) recover `g_h=1/193` and the coefficient
`4/g_h^2=148996`, but now `delta_h` is restricted to the safe set.

For any fixed `0<h<pi` and any reference family with
`inf_N nu(E_h)=p_h>0`, the two estimates

$$
 \epsilon_h\le C_h\beta^{-3/50},\qquad
 \delta_h\le C'_h\beta^{-3/50}                                 \tag{8}
$$

under the actual terminal top law imply (5) eventually.  The Haar law
in (7) is only an explicit benchmark; on a matched thermal trajectory
the natural reference is the complete one-loop flat-holonomy law, whose
safe mass must be checked separately.  The exponent in (8) is exactly
the translated gain already available for physical rows.  A one- or
two-loop construction with bounded remainders need only prove (8) on
`E_h`; it need not be uniform through the thermal resonance.

The extensive clipped-pressure estimate does not imply either scalar
bound in (8).  The first is a constrained flat-holonomy free-energy
remainder.  By (6), the second is a safe-holonomy mean-drift estimate
plus the complete chiral variance, including discarded means.  These
are the remaining proof obligations.  They are not established here,
so C14--C18 and the canonical score are unchanged.

The accompanying exact checks verify the safe interval, Haar integral,
all constants, the event-transfer inequality with arbitrary resonant
mass, and the conditional variance decomposition.

