# From the original Majorana form to the measured link equation

Fix real $\beta,m$ and hold them fixed along the orbit. Let
$Z_m=m I+(1-m)D$, $A=CZ_m$, $d=(1-m)\dot D$, and let $W_m$ denote
`centeredSea`, the finite Gaussian with matrix $A$ applied to the fixed
twist of the exterior test. The empty coefficient is included.
Let $w$ be the gauge density. We use the [row convention](order.md).

## The insertion before any sources move

For the original uncentered functional $G_A$ and fixed exterior $y$ the response is
$$
 \partial_A G_A(y)[C d]=
 \frac12 \sum_{a,b}(C d)_{ab}\,G_A\big(y\,\xi_a\xi_b\big).
$$
[WardGaussian](WardGaussian.lean) and [WardGaussianPath](WardGaussianPath.lean)
derive this from the actual finite exterior polynomial. An inserted pair is
even and commutes with the test. The proof keeps the ordered slot permutation
and the top-coefficient calibration. There is no inverse of $A$. At the
level of the uncentered polynomial the direction may come from an arbitrary
differentiable massive path. For the link derivative with fixed mass it
is precisely $C d$.

Write $Z(u)=-P(u)+A_{\rm del}(u)$, using $A_{\rm del}$ for the deletion
operator denoted $A$ in [order.md](order.md). The actual centered insertion is
$$
 L=-\tfrac12\sum_{a,b}(C d)_{ab} Z(e_a)Z(e_b).
$$
The two twists give the minus sign which cancels the minus in this coefficient.
[WardTwist](WardTwist.lean) and [WardChange](WardChange.lean) prove that
applying $W_m$ to $Lx$ gives exactly the uncentered pair insertion on the
twisted $x$. In particular the half-sum is over **all ordered pairs**.
It is not a sum over unordered pairs with the same half factor.
On the live gauge collar $A^T=-A$ along the orbit, so uniqueness of
entry derivatives gives $(C d)^T=-C d$. This is the skew input to the
algebraic spin relation. At $m=1$ the matrix derivative and $L$ vanish,
while $\dot w$ can survive.

## The moving test

Let $x=x(U)$ have the derivative $\dot x$ in the sense of
[WardCarried](WardCarried.lean). This means the word is in the local
span, and the product rule holds against each moving linear functional
in the `Moving` test. This formulation needs no norm on an exterior
algebra. Constants, products and deletions by differentiable test rows
are handled by [WardCarriedOps](WardCarriedOps.lean). The regularity
hypotheses apply on the open Wilson ball. Elsewhere the weighted read
is locally zero.

Let $B_l$ be the ordered packet with data $f_i,v_i,b_{ij}$ and let
$\dot B_l x+B_l\dot x$ denote its full ordinary tangent. The jet
[WardExternal](WardExternal.lean) differentiates every occurrence,
including all scalar pair entries. Moving $L$ from the front of the
packet to the argument then gives
$$
  (\dot B_l)x+B_l\dot x+L B_l x
   =B_l(\dot x+Lx)+I_l(x).
$$
Here $I_l$ is the signed shuffle of the unchanged packet with **one**
variation. For one selected position use
$$
  -P(\dot v_i+f_i d)+A_{\rm del}(\dot f_i+\dot v_i+f_i d).
$$
For two selected positions $i,j$ in list order use the scalar
$$
 k(\dot f_i,v_j)-k(\dot f_j,v_i)+\dot b_{ij}-k(f_i d,f_j).
$$
The signs come from the graded shuffle, retaining the relative order of
the other positions. The last term is skew by $(C d)^T=-C d$. It
cannot be obtained by differentiating the old scalar $b_{ij}$ alone.
The row drift $f_i d$ acts on the equation row. These facts are
[WardSpinAction](WardSpinAction.lean) and [WardLinkAction](WardLinkAction.lean).

## The integrated equation

The previous two steps and the actual derivative of $w$ yield
$$
 \frac{d}{dt}\bigg|_0
    \left[\epsilon_l w(U_t) W_{m,U_t}(B_{l,U_t} x(U_t))\right]
 =
 \epsilon_l\left\{\dot w\,W_m(B_lx)
        +w\,W_m\big(B_l(\dot x+Lx)+I_l(x)\big)\right\}.
$$
[WardDivergence](WardDivergence.lean) identifies this with the derivative
of the whole read, proves continuity and integrability, and integrates
it to zero. At a gauge zero the identity after multiplication follows
without any assertion about skewness away from the collar.

At massless tuning, [WardOriginal](WardOriginal.lean) identifies this
functional with the literal occupied source using `phi_source` and the
original nonzero global denominator $\mathcal Z$. The normalized
derivative is the displayed expression divided by $\mathcal Z$.
If there is a moving scalar $c$, insert $cx$ and
$c\dot x+\dot c x$ for $x,\dot x$. This is [`rate_equation`](WardMeasuredPath.lean).
In particular the coefficient of a joint gauge observation is
differentiated once, including when it multiplies a pair.
