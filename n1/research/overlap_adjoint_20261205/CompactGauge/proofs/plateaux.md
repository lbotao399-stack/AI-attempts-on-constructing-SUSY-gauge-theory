# Nested actions on completed words

## The local rule and the common derivative

Use [the incident maps](reduction.md) in the
four-space limit of [the pressure selection](selection.md).
Choose nested point representatives centered at the
product reference. All scalars are retained as
coefficients of the unit. We may test identities
on the reference with separated polynomial exteriors
for uniqueness, because every one of these local
coefficients, including the numbers, is the same
on the projected law. In particular the reference
also obeys [the exterior identities](surface.md)
by its own zero energy and the same proof there.
If a field has a different physical mean, its
difference from the reference mean is a functional
on these representatives invariant under all
single-field actions, by (3) there applied on
both laws.

For an action $X$ equal to $Q_\alpha,\bar Q_{\dot\alpha}$
or $p_\nu$ put $s_X=1/2,1/2,1$, respectively.
Use the intermediate charges until restoring the
physical factor. For a list of fields $F_I$ with
joint profile $\Phi$ and product $T$ let $X$
be represented by a plateau enclosing its support.
There are unique one-subset rules
$$
 X T(F_I)(\Phi)=
 \sum_{\substack{\varnothing\ne A\subseteq I\\\mathrm{incident\ sets}}}
 \epsilon_A T(R_X(F_A),F_{I\setminus A})(\Phi),\qquad
       \Delta_{\rm out}+k\le w_A+s_X .                            \tag{1}
$$
Here $\epsilon_A$ moves $A$ to the front in
its order, $k$ is the number of normal test
derivatives, and $\Delta_{\rm out}$ is zero for
a numerical output. Indeed take the divergence
on the plateau as position 0 of top $4+s_X$.
This position is a null against separated
spectators. For the incident set use the weighted
common point $y$ of $A$ and its normal coordinates
as in [the reduction](reduction.md), with the
additional normal $x_0-y$. Its derivative is
$\partial_0$, and the total derivative is
$\partial_0+D_A$. Only degree zero in this
additional derivative survives. The degree bound
follows from the sum of the excesses. In general
local tests keep **all** the derivatives including
on the distinguished profile. For uniqueness
subtract the proper-subset terms successively
and test the final merger with the detectors
there. This proves the rule also beside every
allowed exterior, with a positive margin from
the supports and the shell.

Let $D_{I,\nu}$ be the common test derivative
along axis $\nu$. Then
$$
                  p_\nu T(F_I)(\Phi)=-T(F_I)(D_{I,\nu}\Phi).       \tag{2}
$$
Pair on the reference with a separated product
of single representatives. By (3) of
[the surface estimate](surface.md) the exterior
action is its ordinary derivative, and translation
invariance of [the original words](translations.md)
transfers that derivative with opposite sign.
To see that this detects (2) as a **rule**, apply
the derivative on the right one position at a
time. The field with the extra test derivative
is a sum of a representative, a number and a
null through its original top plus one. Keep
the first two on that singleton and apply the
incident formula to the null, leaving all other
positions unchanged. Move the position first in
its incident set with its graded sign. Numerical
inputs give zero by integration. Thus this side
also has the form (1). Uniqueness proves (2)
coefficientwise, including the constant and
normal terms. There is no differentiation of
an exterior Borel function in this argument.

## Odd compositions and the signs

Take three disjoint nested shell supports from
inside out with plateaux $f_2,f,f_1$. The difference
of the outer and inner plateaux acts only on
the current paired with the gradient of $f$.
Moving one odd shell past this current gives
the **sum** of the two orders without passing
it through the enclosed word. On that current
use (1) of [the two improvements](multiplet.md)
as an actual insertion by the single-field
part of [the surface estimate](surface.md).
In the two mixed orders $C^1/2+C^3/4$ and
$-C^1/2+C^3/4$ give zero on the gradient by
commuting the two derivatives. In the equal
orders the antisymmetric improvement on a
charged scalar kills the symmetric Hessian.
Equivalently the contraction of the two
$t$ matrices with a symmetric derivative
is alternating in the two uncontracted dotted
indices, so that the two terms in the charged
formula cancel. The free central formula gives
the same statement in intermediate units.
Cross-copy hits vanish by the product reference.
Thus as actions on the entire word,
$$
 \{Q_\alpha,\bar Q_{\dot\beta}\}=t^\nu_{\alpha\dot\beta}p_\nu,
 \qquad
 \{Q_\alpha,Q_\beta\}=0,\qquad
 \{\bar Q_{\dot\alpha},\bar Q_{\dot\beta}\}=0 .                    \tag{3}
$$
The first formula uses the vector contraction
of [the spin actions](line.md). A translation
of the middle current gives zero after integration
against the same gradient, since $\partial_\nu f$
vanishes near the enclosed supports. Therefore
translations commute with both actions.

For the corresponding coefficient on one entire
set $A$ in $XY$ take
$$
 K_{XY}(F_A)=
 \sum_{\substack{\varnothing\ne B\subseteq A\\\mathrm{inner\ hits}}}
 \epsilon(B,A\setminus B)
 R_X(R_Y(F_B),F_{A\setminus B}).
$$
An inner number has zero action. The normal
derivatives add by the weighted identities
of [the reduction](reduction.md), with
$\Delta_{\rm out}+k\le w_A+1$ for two odd
operations. On disjoint sets $B,C$ with original
parities $b,c$, relative to order $C,B$ and the
original shuffle the two exponents are
$bc+c(b+1)$ and $b(c+1)+(b+1)(c+1)$.
They differ by one modulo two. Thus the disjoint
terms cancel even for numerical hits, and
uniqueness proves (3) for the one-block sums
$K_{XY}+K_{YX}$ with (2). This is the
[overlapping plateau calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/nested.md)
with all central and component incidences.
Two independently varying divergence profiles
still require their full normal jets in (1).
