# The two auxiliary equations on the actual fine lattice

[Signed Ward identity](LATTICEWARD.md) · [Clover](CLOVER.md) · [Equation signs](ADAPTER.md) · [Wilson force](FORCE.md) · [Quadratic action](WHITNEY.md) · [Centered equations](CENTERED.md) · [Transport](TRANSPORT.md) · [Mixing](MIXING.md) · [Verification](VERIFY.md)

These are finite-volume results in `ChargeLimit.Equation` for the
[article's gauge field, ordered letters and integral](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Target.lean).
They cover the auxiliary change of **variation** in the
[Step 25 source discussion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bda7ea8b776786ac8ea654d938eb7bdda11b9c3a/n1/research/native_referee_source_packet111_20261230).
The auxiliary equations are separate. Each has exactly zero signed
pairing with separated external words, with no estimate on a
fermion inverse. The finite contact calculation also sharpens the
support statement for the incoming link.

## Which link is turned

Write $s_x=2x+1$, $V_{xi}=U_{s_x,i}U_{s_x+e_i,i}$,
$g_a(t)=\exp(it\sigma_a)$ and
$Y_{i,a}=(\gamma_i\lambda^a(x))_\alpha$. For each $i,a$ use two
rooted turns.

| Direction | Fine link and turn | Effect on the positive coarse link | Spin coefficient |
|---|---|---|---|
| $+i$ | $U_{s_x,i}\mapsto g_a U_{s_x,i}$ | $V_{xi}\mapsto g_a V_{xi}$ | $Y_{i,a}$ |
| $-i$ | $U_{s_x-e_i,i}\mapsto U_{s_x-e_i,i}g_a^{-1}$ | $V_{x-e_i,i}\mapsto V_{x-e_i,i}g_a^{-1}$ | $-Y_{i,a}$ |

[`transport` and `oriented`](ChargeLimit/EquationSegment.lean)
prove that the oriented coarse link turns on the left in both rows.
In the second row the minus from differentiating $g_a^{-1}$ cancels
the spin sign, giving the [positive right derivative](ChargeLimit/EquationAdjoint.lean).
All periods are included. The gluino stays at the root.

Let $D_r$ be the indicated oriented derivative before the spin sign,
$M=C D_{\rm ov}(V)$ and $w$ the gauge density. For the link variation
$D_r O\,Y_r$ the action insertion on the right is
\[
 -\big[(D_r\log w)\,1 + {\rm form}(D_r M)\big]Y_r,\qquad
 {\rm form}(A)=\tfrac12\sum_{jk}A_{jk}\lambda_j\lambda_k .
\]
Sum over $i,a$ and average the two directions to obtain $L$ and
its response $E_L$. The spin variation $H$ uses
\[
 h_{sa}=-(\beta/2)\sum_{\rho,\sigma} F^c_{\rho\sigma,a}(x)
    (\gamma_\rho\gamma_\sigma C)_{\alpha s},\qquad
 H O=\sum_{s,a}h_{sa}\partial^R_{xsa}O,\qquad
 E_H=-\sum_{s,a}h_{sa}\,{\rm slopeForm}(M)_{xsa}.
\]
The curvature $F^c$ is the [oriented fine clover](CLOVER.md).
The external letters retain their single plaquettes and the
bilinear subtraction $-6$.

## Why the integrations by parts apply

* The incoming flow is a conjugate of the outgoing Haar flow by
  [pointwise group inversion](ChargeLimit/EquationTurn.lean).
  The [hopping derivative](ChargeLimit/EquationHopping.lean) retains
  the actual seam sign. The [projector chain rule](ChargeLimit/EquationOverlap.lean)
  gives the overlap derivative on an admitted path. On the support
  where $w\ne0$, [`kernel_skew`](ChargeLimit/EquationForce.lean)
  differentiates the skew relation. The outgoing force agrees
  exactly with `Paper.linkForce`.
* The nonnegative density has zero first derivative at a zero.
  Thus [`undivided`](ChargeLimit/EquationDensity.lean) proves
  $wD_r\log w=D_rw$ everywhere with the article's total derivative
  convention. A bounded masked Gaussian times the vanishing density
  is [flat to first order](ChargeLimit/EquationJet.lean) there.
  The [weighted force is tame](ChargeLimit/EquationMass.lean).
  [`coefficient`](ChargeLimit/EquationIBP.lean) proves integration
  by parts for **every** Grassmann coefficient.
* [`fixed_shift`](ChargeLimit/EquationShift.lean) uses Berezin
  integration by parts at each gauge field. [`link_rule`](ChargeLimit/EquationLink.lean)
  keeps the spin factor on the right of the observable. Both rules
  include integrability, so their finite linear combinations can be
  [split under the integral](ChargeLimit/EquationRule.lean).
  Equality after dividing by the same partition function is a total
  division identity. The physical normalized interpretation requires
  a nonzero denominator, which [Step 3 supplies](ChargeLimit/CutoffPartition.lean)
  at every legal Wilson cutoff. The [joint coarse action](PUSHDOWN.md)
  has exactly this denominator.

## The sharper contact statement

The tail of a last fine link in direction $i$ has its only even
coordinate in position $i$. The forward square based at any $s_y$
uses links with all-odd tails or, on the two displaced edges, with
an even coordinate **transverse** to the edge. Equal directions
give an identity loop. Thus [`square_fixed`](ChargeLimit/EquationParity.lean)
holds even at coincidence, across a seam and at period one. For an
ordered product $O$ of arbitrary mixed target letters this gives
\[
    \omega(O E_{\rm incoming})=0,\qquad
    L O=\tfrac12\,{\rm Paper.variation}(0,x,\alpha,O)
\]
[including repeated sites](ChargeLimit/EquationLiteral.lean).
This fact uses the forward external stencil. It is not a support
claim about arbitrary clover or extended marks.

If $x$ differs from every external site, both $L O$ and $H O$ vanish.
[`separate`](ChargeLimit/EquationErase.lean) proves
$\omega(O E_L)=\omega(O E_H)=0$. No distance threshold, grading
of the mixing matrix or mutual separation of spectators is needed.

## Consequence for the construction tests

For $u,v\in\mathbb C$ and a tame current $J$, define
\[
 B^{u,v}_J=u E_L+v E_H-(\beta/4)\operatorname{div}^-J .
\]
[`profile`](ChargeLimit/EquationAux.lean) gives the finite Ward
identity with contact $uL O+vH O$ against every profile.
At fixed $J$ the [difference from Step 24](ChargeLimit/EquationCompare.lean)
is precisely the difference of the contact readings. At separated
profiles the difference vanishes. The current itself can then be
changed by the [known divergence term](CLOVER.md).

[`reading_eq` and `limit`](ChargeLimit/EquationLimit.lean) apply
at every order and slot of an ordered joint test with the full
$(4/\beta)a^{4k+3}$ normalization. The two equation coefficients
may run without any boundedness or convergence hypothesis.
[`signal_eq`](ChargeLimit/EquationSignal.lean) gives exact equality
of the corresponding finite one-sided reflected readings.
[`fitted_orders`](ChargeLimit/EquationFitted.lean) allows the actual
fitted clover current, with separate chiral equation coefficients, in
the [projective two-point criterion](MIXING.md).

These equalities identify the measurements to which an estimate
must apply. They do not imply smallness of the current divergence.
The calibration, signed limits, activity and comparison of the two
chiral ratios in the fitted criterion remain hypotheses.
