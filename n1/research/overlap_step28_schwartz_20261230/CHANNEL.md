# Exact low readings in the supercurrent channel

[Construction](CONSTRUCTION.md) · [Current space](CURRENTS.md) · [Scope and sources](CHANNELPLAN.md) · [Quadratic action](WHITNEY.md) · [Transport](TRANSPORT.md) · [Verification](VERIFY.md) · [Finite overlap modes](DISPERSION.md)

For either output chirality, the five slots of Lemma 2 of the original
[supercurrent calculation](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md)
have complex multiplicities **0, 2, 2, 1, 0** in the opposite-input
channel. The calculation takes place on local linearized fields. It
includes the quotient by the Bianchi identity, the singlet conditions
for the actual Pauli adjoint and an explicit inverse from the allowed
coefficients to the five readings. One can do the tests at any fixed
nonzero step. The two tree symbols have readings
\[
 (0,0;1,0,1),\qquad (0,0;0,0,1).
\]
These numbers use the original normalization of the classical fields.
The generator, curvature and action factors for the two-link regulator
must still be applied.

All declarations below are in `ChargeLimit.Channel` unless qualified.
The following statements give different ways to check the result.

| What is given | Lean conclusion |
|---|---|
| Allowed tensors, including the lower and cubic coefficients | [`five`](ChargeLimit/ChannelFive.lean) |
| Three retained tensors in canonical form | [`readings`](ChargeLimit/ChannelEquiv.lean), an explicit linear isomorphism |
| Values of the linearized expression on affine and quadratic tests | [`unique_bare`](ChargeLimit/ChannelIdentify.lean), one set of stencil coefficients at every spacing |
| The two explicit matrix symbols | [`dirac`, `maxwell` and `bare_injective`](ChargeLimit/ChannelPivot.lean) |
| Periodic profile and current tables, with fifth coefficient zero | [`physical`](ChargeLimit/ChannelPhysical.lean) and [`error_bound`](ChargeLimit/ChannelError.lean) |

## Which coefficients are counted

Take one output projector $P_c$ and the six proper signed turns of the
[current-space calculation](CURRENTS.md). For a spinor $X$ let the
input projection be $P_{\bar c}$ in this channel. The assumptions on
the coefficient list are explicit. In particular, the three-body
coefficient is local, with alternating simultaneous spin and color
slots. The field list and the exact polarizations of the projected
interacting return have to come from the localization argument.

| Slot | Condition and calculation | Dimension |
|---|---|---:|
| $FX$ | [`Lowest.classify`](ChargeLimit/ChannelLower.lean) and [`Lowest.wrong`](ChargeLimit/ChannelWedge.lean) | 0 |
| $(\partial_\mu f)FX$ | [`Cube.dimension`](ChargeLimit/CubeRank.lean) | 2 |
| $fF\nabla_\mu X$ | [`opposite`](ChargeLimit/ChannelLowSpace.lean) and `Cube.dimension` | 2 |
| $f(\nabla_\mu F)X$ | [`Weak.unique`](ChargeLimit/ChannelCanonical.lean) and [`closed_dim`](ChargeLimit/ChannelJet.lean) | 1 |
| $fXXX$ | [`Color.colored_zero`](ChargeLimit/ChannelColored.lean) | 0 |

For the first row, multiplication by $\gamma_\mu$ gives a pure
gamma-trace current with flipped output. Undoing this multiplication
leaves exactly the chiral wedge. Its input has the same chirality as
the original output, so the opposite projection annihilates it. With
the same input chirality the lower space has dimension one, as needed
for the [reflected pair](REFLECTED.md). The two-current space already
has opposite input chirality, by `opposite`.

### Singlets and the cubic slot

The representation used here is `Paper.adjoint`. The
[infinitesimal generators](ChargeLimit/ChannelColor.lean) of
`Paper.arc` are twice the elementary skew matrices in the three
cyclic planes. Differentiating the invariant contraction in each
[slot](ChargeLimit/ChannelColumn.lean) therefore gives a linear
constraint on every coordinate plane. On a single index this
annihilates the coefficient. On two indices it forces the tensor
to be $z\delta_{ab}$, which is invariant by the column identity
[`Color.invariant₂_iff`](ChargeLimit/ChannelSinglet.lean).
These scalar statements can be used entry by entry before writing a
color dot product.

For three indices the same calculation gives
[`Invariant₃.plane_zero`](ChargeLimit/ChannelVariation.lean).
For distinct $a,b$, acting on $(a,a,d)$ in the $b,d$ plane with
$d$ different from both kills $F_{aab}$. The other placements and
then the fully diagonal case vanish. Acting on $(b,b,c)$ in the
$a,b$ plane for three distinct indices gives $F_{abc}+F_{bac}=0$.
[Both adjacent swaps](ChargeLimit/ChannelAlternating.lean) now
cancel the Grassmann sign. Thus each fixed color tensor has symmetric
spin inputs.

With $D=1+\gamma_i\gamma_j$ the cubic equation is
$U(D\cdot,D\cdot,D\cdot)=2DU$. The 2 compensates for the two
extra factors of $\sqrt2$ on the input side. The two diagonal turns
01 and 23 leave only permutations of
$(\alpha,j,\operatorname{peer}(j))$, where $\alpha$ is the output
and the involution exchanges 0 with 1 and 2 with 3. The finite
[pattern proof](ChargeLimit/ChannelPatterns.lean) uses ordinary
kernel reduction. Evaluating the [02 turn](ChargeLimit/ChannelMix.lean)
at entries already forced to vanish kills the remaining coefficients
[including repeated spin indices](ChargeLimit/ChannelCubicZero.lean).
No chirality assumption is required in this last calculation.

## Bianchi reduction and the change of basis

Let $A_{\mu rs}$ be skew in $r,s$ with values in complex spin matrices.
The testing is bilinear and sums over all ordered indices. A scalar
test $D_{\mu rs}$ is closed if
$D_{\mu rs}+D_{rs\mu}+D_{s\mu r}=0$. Define
\[
 \mathsf t A_{\mu rs}=A_{\mu rs}
 -\tfrac13(A_{\mu rs}+A_{rs\mu}+A_{s\mu r}).
\]
Cyclic averaging is [self-transpose](ChargeLimit/ChannelDual.lean).
Testing on the projections of elementary skew spikes proves
[`quotient` and `annihilator`](ChargeLimit/ChannelQuotient.lean).
Two skew coefficients agree on every skew closed test exactly when
their trims agree, equivalently when the difference is cyclic.
Thus one may impose chirality and rotation covariance only on the
tests. [`weak_iff`](ChargeLimit/ChannelWeak.lean) proves they then
hold as coefficient equalities for $\mathsf t A$.

Let $S,T$ denote the **ordered** gamma products in Step 25. Use
$B,C$ below for the currents in the original schedule. With all
ordered curvature indices summed, [the exact conversion](ChargeLimit/ChannelBasis.lean)
and [the force contraction](ChargeLimit/ChannelContract.lean) give
\[
 B=S/2,\qquad C=(T-S)/4,\qquad
 C_\mu(F)=\sum_s F_{\mu s}P_c\gamma_s,
\]
\[
 uB+vC=(u/2-v/4)S+(v/4)T,\qquad
 (u,v)=(2(z+y),4y)\quad\text{for }zS+yT.
\]
The [cyclic identity](ChargeLimit/ChannelCycle.lean) is
$\mathsf t(B+C)=0$ and $\mathsf t C=C$. Thus the canonical
derivative-curvature part of $uB+vC$ is $(v-u)C$. Its coefficient
is unique because $C\ne0$.

In order $(v_1,v_2;x_1,x_2,x_3)$ the [forward map](ChargeLimit/ChannelRead.lean)
to the profile, spinor derivative and curvature derivative slots is
\[
 P=v_1B+v_2C,\qquad Q=x_1B+x_2C,\qquad R=(x_2-x_1+x_3)C.
\]
Apply the current inverse to each of $P,Q$. Subtract $x_2-x_1$
from the coefficient of $R$ to recover $x_3$. For a weakly
covariant representative use $\mathsf t R$ first. Both composites
are the identity. [`jet_dim`](ChargeLimit/ChannelJet.lean) gives
dimension five independently by the product formula.

## Tests actually realizing the coefficients

Use scalar profiles $f,g$ for the test and the spinor amplitude, and
one potential component $A_s$ for each direction, at one color. The
answer is a matrix in the spin indices. Write $a=f(0)$, $b=g(0)$,
$u=\partial f$, $v=\partial g$, $F_{rs}=\partial_r A_s-\partial_s A_r$
and $H_{\mu rs}=\partial_\mu\partial_r A_s$ at zero. All derivatives
in this test are centered divided differences with the same nonzero
step $t$. Then $D_{\mu rs}=H_{\mu rs}-H_{\mu sr}$ by
[`curl_second`](ChargeLimit/ChannelStencil.lean). A row evaluates to
\[
 b\,P[u\otimes F] + a\,Q[v\otimes F] + ab\,R[D].
\]
There are three checks on the independence of these tests.

* For any skew closed $D$, the choice
  $H_{\mu rs}=(D_{\mu rs}+D_{r\mu s})/3$ is symmetric in the
  derivative indices and has curl $D$
  [`curl_primitive`](ChargeLimit/ChannelHessian.lean).
* For arbitrary alternating $F$ and symmetric $H$, take
  \[
    A_s(x)=\tfrac12\sum_r F_{rs}x_r+
           \tfrac12\sum_{\mu,r}H_{\mu rs}x_\mu x_r.
  \]
  Both data are prescribed independently at zero
  [`field_zero` and `second_zero`](ChargeLimit/ChannelPotential.lean).
  Take $f,g$ affine with the desired values and gradients.
* Taking $a=0,b=1$ and $a=1,b=0$ separately detects $P$ and $Q$
  on decomposable [coordinate probes](ChargeLimit/ChannelProbe.lean).
  Taking $a=b=1$ with zero gradients detects precisely the class
  of $R$. This proves [`detect`](ChargeLimit/ChannelMeasure.lean)
  in both directions.

The [bare stencil](ChargeLimit/ChannelBare.lean) uses the centered
derivative of the product $gF$ on the $x_1,x_2$ columns. On these
tests the two factors are affine, so [`product_jet`](ChargeLimit/ChannelCentered.lean)
is exact. For general inputs, the statement about the linearized
symbol and the statement about the product stencil are distinct.
The proof uses complexified local polynomials. It does not require
their periodic continuation or a uniform estimate on changing
fields outside the stencil.

## Tree pivot and profile sign

The matrix values are proved with `Paper.gamma`
[here](ChargeLimit/ChannelMatrices.lean). Put
$\gamma(F)=\tfrac12\sum F_{rs}\gamma_r\gamma_s$ and
$\not v=\sum v_\mu\gamma_\mu$. In the Dirac row the matrix
$aP_c\gamma(F)\not v$ has $Q=B,R=0$. In the Maxwell row
$ab\,P_c\sum_s(\sum_\mu D_{\mu\mu s})\gamma_s$ has $Q=0,R=C$.
Thus the last coordinates are both 1. Equivalently, the Dirac
symbol is the first total derivative plus the curvature-force
stencil. The two equalities on the actual tests and their joint
uniqueness are [explicit](ChargeLimit/ChannelPivot.lean).

Finally write $\delta_\mu f(x)=(f(x+e_\mu)-f(x-e_\mu))/2$ on
`Paper.Lattice N`. Denote the sampled derivative by $d_\mu$ and
the two scalar current tables by $J,K$ after any fixed probe.
[Periodic summation](ChargeLimit/ChannelParts.lean) moves the
difference onto the profiles with a minus sign. For $x_3=0$ the two
total-derivative weights are therefore
$(x_1-v_1,x_2-v_2)$. The exact remainder is
\[
  \sum_{\mu,x}(d_\mu(x)-\delta_\mu f(x))
           (v_1J_\mu(x)+v_2K_\mu(x)).
\]
It vanishes when the profile uses the same centered difference.
For $d_\mu=h\partial_\mu f$, [`Compatible`](ChargeLimit/ChannelError.lean)
requires a $C^3$ line profile with the correct values at $-h,0,h$
on each segment, including at the period seam. If its third derivative
is bounded by $M$ there, [`profile_cost`](ChargeLimit/ChannelCost.lean)
and `error_bound` give
\[
 \tfrac12 M h^3 (|v_1|\|J\|_1+|v_2|\|K\|_1).
\]
The norms sum over all sites and directions. They still have to be
estimated to take limits.

## Boundary of this calculation

The local tensor problem is solved for the stated slots and
symmetries. Applying the theorem to the interacting arrays requires
a derivation of that slot list at the relevant grading, covariance
after localization and an estimate on the remaining array. The two
tree identities apply **after** the generator, field and source
conventions have been synchronized. The [finite sign calculation](ADAPTER.md)
uses the literal response and the original positive Ward derivatives. The [constrained real quadratic action](WHITNEY.md)
has the required principal force with a uniform fourth-difference
error. Passing to the interacting two-link pushdown and bounding
nonlinear corrections to the measured tree values need further work. The finite-dimensional
calculation by itself gives no estimate on the transported leakage
or the separated signed correlations.
