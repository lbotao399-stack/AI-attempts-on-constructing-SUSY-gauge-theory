# A toron-safe spectral event for unrestricted terminal normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C14 and C18 at B08.5.  Li Botao, human operator.
OpenAI Codex, 16 December 2026.  Input main
`728e5544e03978ff3bf79237e1bb8055f13e04c4`.

The [mean-gap gate](overlap_mean_gap_dec16.md) is exact, but weak
coupling alone need not make its hypotheses true.  Flat torus holonomies
cost no classical plaquette action and remain random as the transverse
coupling goes to zero.  At a resonant temporal holonomy an adjoint color
momentum cancels the antiperiodic spin momentum.  Thus convergence to the
identity-link quadratic, or vanishing of the whole top-law variance, is
not a legitimate perturbative premise.

This note keeps that zero mode and transfers a positive spectral event
from the full flat-holonomy ensemble instead.

## 1. An event-transfer lemma in the physical top law

Keep the terminal width `b=N/32`, the complete gauge law and the actual
top-law quadratic `A(U)`.  After a fixed measurable gauge choice, select
`H(U)` by a measurable nearest-point map from the link field to the
compact moduli of commuting flat connections, with a fixed tie breaker.
Let `A_flat(H)` be the terminal quadratic evaluated on that
flat connection with the same physical rows and source strength.  Let
`mu_H` be the marginal law of `H(U)` under the actual terminal top
law and let `nu` be any reference probability on the flat moduli.
Write

$$
 \delta=E_{\rm top}\|A(U)-A_{\rm flat}(H(U))\|_{\rm HS}^2,
 \qquad \rho=\|\mu_H-\nu\|_{\rm TV}.                         \tag{1}
$$

Here total variation is `sup_B |mu_H(B)-nu(B)|`, equivalently one half
of the `L^1` distance when the two laws have a common dominating measure.

For every fixed `tau>0`, if

$$
 \pi_0=\nu\{\sigma_{\min}(A_{\rm flat})\ge2\tau\},
$$

then

$$
 \boxed{\displaystyle
 \Pr_{\rm top}\{\sigma_{\min}(A)\ge\tau\}
 \ge \pi_0-\rho-\delta/\tau^2.}                               \tag{2}
$$

Indeed the reference event has probability at least `pi_0-rho` under
`mu_H`.  On that event, Weyl's inequality can fail to give the
conclusion only if
`||A-A_flat||_op>tau`.  Markov's inequality and
`||.||_op<=||.||_HS` cost at most `delta/tau^2`.

With `l=3*32^4`, the one-power identity therefore gives

$$
 \boxed{\displaystyle
 {Z_b\over Z_0}\le
 [\tau^2(\pi_0-\rho-\delta/\tau^2)]^{-l}}                     \tag{3}
$$

whenever the bracket is positive.  This is already in the original
massless vacuum units.  No sector is removed, and `A(U)` is not
replaced by a soft probe.

## 2. The flat thermal resonance and a fixed safe event

For a commuting `SU(2)` temporal holonomy write the fundamental total
holonomy as

$$
 \operatorname{diag}(e^{i\theta},e^{-i\theta}),\qquad
 0\le\theta\le\pi.
$$

The adjoint color phases are `0,+2 theta,-2 theta`.  Combining them
with the antiperiodic spin phase, define

$$
 \Delta(\theta)=
 \min_{k\in\mathbb Z,\ q\in\{-1,0,1\}}
 |(2k+1)\pi+2q\theta|.
$$

The minimum is understood after choosing the representative in
`[0,pi]`.  The event

$$
 \mathcal E=\{\Delta(\theta)\ge\pi/2\}
 = [0,\pi/4]\cup[3\pi/4,\pi]                                  \tag{4}
$$

keeps a fixed distance from the charged thermal resonance
`theta=pi/2`.  Spatial flat holonomies may be arbitrary.

The free-overlap argument of the mean-gap note applies with the least
effective temporal momentum `pi/(2N)`.  Hence, uniformly on (4),

$$
 \sigma_{\min}(D_{\rm flat})\ge
 \sin {\pi\over4N}\ge {1\over2N}.
$$

With `alpha=2/(b-1)`, `N=32b`, and `b>=3`,

$$
 \boxed{\displaystyle
 \sigma_{\min}(A_{\rm flat})
 \ge {1+\alpha\over1+2\alpha N}\ge {1\over193}.}             \tag{5}
$$

This includes every spatial toron and every retained terminal row.
The excluded resonance is not declared improbable; its probability is
computed in the reference law.

Normalized `SU(2)` Haar measure on the conjugacy angle has density
`(2/pi) sin^2(theta) d theta`.  Therefore

$$
 \boxed{\displaystyle
 \Pr_{\rm Haar}(\mathcal E)
 ={2\int_0^{\pi/4}\sin^2\theta\,d\theta\over
        \int_0^\pi\sin^2\theta\,d\theta}
 ={1\over2}-{1\over\pi}.}                                      \tag{6}
$$

More generally, suppose the temporal marginal of `nu` has density
`exp(-W(theta))` relative to normalized Haar measure and
`osc W=sup W-inf W<=Omega`.  Then

$$
 \pi_0\ge e^{-\Omega}\left({1\over2}-{1\over\pi}\right)     \tag{7}
$$

at `2 tau=1/193`.  Combining (2), (5) and (7), the entirely explicit
sufficient condition is

$$
 \boxed{\displaystyle
 \rho+148996\,\delta
 <e^{-\Omega}\left({1\over2}-{1\over\pi}\right),\qquad
 \tau={1\over386}.}                                              \tag{8}
$$

Under (8), (3) is a uniform unrestricted terminal normalization bound.
Exact topological kernels, accidental kernels, charged saturation and
the thermal resonance all remain in the actual law.

## 3. The perturbative input is now correctly localized

Take `nu` to be the complete one-loop flat-holonomy law, including the
gauge, ghost and antiperiodic adjoint-Majorana determinants.  Its safe
probability `pi_0` is a finite-dimensional integral.  If its density is
nonzero on the open safe set, then `pi_0>0`; this must be checked with
all gauge zero modes retained as moduli.  The bounded-log hypothesis of
(7) is one convenient quantitative sufficient condition, not an
automatic consequence of continuity.  The one-loop determinant is used
before blocking and does not alter the physical terminal source.

The universal running in the convention `beta=4/g_0^2` is

$$
 {1\over g_b^2}={\beta\over4}-{3\over4\pi^2}\log b+R_b,
$$

with the two-loop matched trajectory

$$
 \beta={3\over\pi^2}\log b+{1\over\pi^2}\log\log b+O(1).
$$

At `beta=4 log N`, the terminal transverse coupling tends to zero.
Unlike convergence to identity links, it is coherent to seek

$$
 \delta\le C_1g_b^2,\qquad
 \rho\le C_2g_b^2                                                   \tag{9}
$$

with cutoff-independent constants and bounded remainders, because the
order-one toron fluctuations have been retained in `nu`.  Chiral
identities enter by controlling the connected transverse variance and
index covariance of the actual quadratic; they do not erase the flat
holonomy.

Equations (8)--(9) identify the remaining nonperturbative obligation.
An extensive clipped-pressure bound cannot imply either estimate for a
single terminal quartet, and a formal one-loop potential without a
uniform remainder cannot be substituted for `rho`.  No such remainder
is proved here.  Thus C14--C18 and the canonical score remain unchanged.

The accompanying check verifies (2), the exact Haar fraction, every
constant in (5) and (8), and mixtures with an atom at the resonant
kernel.  It does not integrate the physical gauge law.

