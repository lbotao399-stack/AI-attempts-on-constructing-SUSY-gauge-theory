# A Lipschitz toron test and a deterministic cyclic-growth threshold

> **Superseded comparator.**  The temporal-only comparator below sets the
> spatial links to one.  Its implication remains correct, but its weighted
> Hilbert--Schmidt hypothesis fails already on safe flat fields with spatial
> torons.  Use the four-holonomy comparator and operator-event estimate in
> [`overlap_normalization_comparator_repair_dec16.md`](overlap_normalization_comparator_repair_dec16.md).

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C14 and C18 at B08.5.  Li Botao, human operator.
OpenAI Codex, 16 December 2026.  Input main
`dc54614e432a3e5e52fd6bff7c129c508f4dfd9a`.

The [localized toron event](overlap_toron_localized_event_dec16.md)
reduced normalization to one sharp holonomy probability and one
safe-event quadratic error.  A sharp indicator is unnecessarily hard
for a loop expansion.  Here it is replaced by a Lipschitz class
function whose Fourier coefficients are explicit.  This turns the
holonomy supplier into adjoint Polyakov moments and shows why the
translated gain requires cyclic control through order
`beta^(3/50)`.

## 1. A cutoff supported away from resonance

Keep the unrestricted terminal top law `mu` and the actual quadratic
`A(U)`.  Fix the spatial base point of the terminal source.  Let `P(U)`
be the **physical temporal Polyakov loop of the original field** at that
base point.  Choose its conjugacy angle `theta` in `[0,pi]`, diagonalize
it by a fixed measurable gauge convention, and let `H(U)` be the flat
connection with spatial links equal to one and constant temporal link
whose `N`th power is that diagonal representative.  Degenerate
diagonalizations use a fixed tie breaker.  Let `A_flat(H(U))` be the
terminal quadratic in the same retained frame.  All spatial torons,
nonflatness and base-point variation are retained in the error (3).
Thus, unlike a nearest-flat projection, the temporal conjugacy class of
`H(U)` is exactly that of a specified physical Polyakov loop.
This makes the still-unproved bound on `delta_{h,H}` stronger than the
nearest-flat version; no estimate for that strengthened error is assumed.
Write

$$
 \Delta(\theta)=
 \min_{k\in\mathbb Z,\ q\in\{-1,0,1\}}
 |(2k+1)\pi+2q\theta|=|\pi-2\theta|,
 \qquad 0\le\theta\le\pi.
$$

Fix `0<h<H<pi` and define

$$
 f_{h,H}(\theta)=
 \begin{cases}
 0,&\Delta(\theta)\le h,\\
 (\Delta(\theta)-h)/(H-h),&h<\Delta(\theta)<H,\\
 1,&\Delta(\theta)\ge H.
 \end{cases}                                                       \tag{1}
$$

Thus `0<=f<=1`, its support lies in the safe event
`E_h`, and it equals one on `E_H`.  On its support the flat
terminal quadratic has

$$
 \sigma_{\min}(A_{\rm flat})\ge
 g_h={h\over h+96\pi}.                                           \tag{2}
$$

Let `nu` be any flat-holonomy reference law and put

$$
 \eta_{h,H}=|E_\mu f_{h,H}-E_\nu f_{h,H}|,\qquad
 \delta_{h,H}=E_\mu\left[
 f_{h,H}\|A-A_{\rm flat}\|_{\rm HS}^2\right].                 \tag{3}
$$

Then

$$
 \boxed{\displaystyle
 \Pr_\mu\{\sigma_{\min}(A)\ge g_h/2\}
 \ge E_\nu f_{h,H}-\eta_{h,H}
                    -{4\delta_{h,H}\over g_h^2}.}                \tag{4}
$$

Indeed the probability on the left is at least
`E_mu[f 1_success]`.  On the support of `f`, failure forces
`||A-A_flat||_op>g_h/2`; Markov pays the last term.  With
`l=3*32^4`, the one-power prediction identity gives

$$
 \boxed{\displaystyle
 {Z_b\over Z_0}\le
 \left[
 {g_h^2\over4}
 \left(E_\nu f_{h,H}-\eta_{h,H}
                    -{4\delta_{h,H}\over g_h^2}\right)
 \right]^{-l}}.                                                   \tag{5}
$$

No estimate is made on the resonant complement.

## 2. The chiral variance and discarded means remain exact

For `M(H)=E_mu[A|H]` and
`V(H)=Re M(H)-M(H)^*M(H)`, conditional orthogonality and
`Re A=A^*A` give

$$
 \boxed{\displaystyle
 \delta_{h,H}=E_\mu f_{h,H}(H)
 \left[
 \|M(H)-A_{\rm flat}(H)\|_{\rm HS}^2+
 \operatorname{Tr}V(H)
 \right].}                                                        \tag{6}
$$

If a loop calculation first conditions on finer gauge data, the law of
total variance inserts the variance of the discarded conditional means
into `V(H)`.  The second term is the connected four-gluino contraction
plus index covariance of the chiral sum rule.  Every physical source and
every saturated kernel sector is retained.

## 3. Exact adjoint-Polyakov expansion

Put `phi=pi-2theta`, represented in `[-pi,pi]`, and write
`f(phi)` for (1).  Its cosine series is

$$
 f(\phi)={a_0\over2}+\sum_{n=1}^{\infty}a_n\cos(n\phi),
$$

with the exact coefficients

$$
 \boxed{\displaystyle
 a_0=2-{H+h\over\pi},\qquad
 a_n={2[\cos(nH)-\cos(nh)]\over
             \pi(H-h)n^2}.}                                      \tag{7}
$$

This follows by one integration by parts, since
`f'=1/(H-h)` on `(h,H)` and is zero elsewhere.  In particular

$$
 |a_n|\le {4\over\pi(H-h)n^2},\qquad
 \left\|f-{a_0\over2}-\sum_{n=1}^K a_n\cos(n\phi)
 \right\|_\infty
 \le {4\over\pi(H-h)K}.                                        \tag{8}
$$

For the fundamental temporal holonomy `P`,

$$
 \cos(n\phi)=(-1)^n\cos(2n\theta)
 ={(-1)^n\over2}\,[\operatorname{Tr}_{\rm adj}P^n-1].          \tag{9}
$$

Thus `eta_{h,H}` is controlled by finitely many physical adjoint
Polyakov moments at the specified base point plus twice the tail (8).
Explicitly, for any `K>=1`,

$$
 \boxed{\displaystyle
 \eta_{h,H}\le
 {1\over2}\sum_{n=1}^K |a_n|
 \left|E_\mu\operatorname{Tr}_{\rm adj}P^n
       -E_\nu\operatorname{Tr}_{\rm adj}P^n\right|
 +{8\over\pi(H-h)K}.}                                           \tag{10}
$$

This is a source-preserving perturbative interface: only a bounded
class function of the physical temporal holonomy is inserted before
blocking.

## 4. Moment truncation requires the power `beta^(3/50)`

Within the deterministic Fourier-tail estimate (8)--(10), to make the
tail no larger than the available translated gain `beta^(-3/50)`, one
must take

$$
 \boxed{\displaystyle
 K\ge {8\over\pi(H-h)}\,\beta^{3/50}.}                         \tag{11}
$$

A fixed collection of winding moments leaves a fixed worst-case tail in
this route and cannot close (5) at that scale without additional
analytic information.  This is not a universal lower bound on every
possible method for evaluating the full Lipschitz expectation.
Conversely, if a one- or two-loop
background-field expansion with bounded remainders proves

$$
 \sum_{n=1}^{K_\beta}|a_n|
 \left|E_\mu\operatorname{Tr}_{\rm adj}P^n
       -E_\nu\operatorname{Tr}_{\rm adj}P^n\right|
 \le C\beta^{-3/50},\qquad
 \delta_{h,H}\le C'\beta^{-3/50},                               \tag{12}
$$

for `K_beta` satisfying (11), and
`inf_N E_nu f_{h,H}>0`, then (5) follows eventually.
This is the precise cyclic-growth version of the persistent-noncontact
obstruction.

For a numerical benchmark take `h=pi/3`, `H=pi/2`.  Then
`g_h=1/289`, while normalized Haar measure obeys

$$
 E_{\rm Haar}f_{h,H}\ge
 \Pr_{\rm Haar}(\mathcal E_H)
 ={1\over2}-{1\over\pi}.                                       \tag{13}
$$

On a matched thermal trajectory the natural `nu` is the complete
one-loop flat-holonomy law, not Haar; its positive value in (12) must
be established with its zero modes treated as moduli.

Equations (11)--(12) do not prove the required moment or quadratic
estimates.  The extensive clipped pressure error does not imply them.
Thus C14--C18 and the canonical score are unchanged.  The accompanying
checks verify (4), (6), the exact Fourier coefficients and tails, the
adjoint character identity and all displayed benchmark constants.

