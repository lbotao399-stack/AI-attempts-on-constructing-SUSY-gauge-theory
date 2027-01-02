# Two separately normalized actions on measured arguments

OpenAI Codex, 2027-01-01. E08, E10, E12. Use
[the shift calculation §§1–4](../../research/overlap_adjoint_20261205/overlap_marked_shift_dec29.md),
[the clover calibration §§1–5](../../research/overlap_adjoint_20261205/overlap_marked_clover_dec29.md)
and [equation mixing §§1–3](../../research/overlap_adjoint_20261205/overlap_equation_compensation_dec29.md).
We use **local subtraction on the lifted incidence**
as in [edgejets](edgejets.md), with two specified
finite parts. This gives an alternative to estimating
separate long transport responses without a subtraction.
We fix the degree-one elementary contacts here before
making any choice on higher physical markings.

## 1. Exact raw terms

Keep the actual microscopic coefficient of [assignments](assignments.md).
Use $E,Y$ for a corrected equation and ordinary
of births and $H_p$ for its extra even clover
of plane $p=(\rho,\sigma)$ on the six runs.
Write
\[
 f=\epsilon^t C,\quad B_p=\gamma_\rho\gamma_\sigma P_+,\quad
 d_N=Z g_0\sqrt a/(h_N t_N),\quad \kappa_F=\text{tiles (9)} .
\]
Use the indicated spin row for the plus output
and the entire reflected prescription on the
other. By bareflux (1), $d_\infty=\sqrt c/2$
in the unrescaled orientation. At a vertex
of the pulled back word use the two original
velocities of marked §2, denoted $b\partial_\lambda$
and $v_e(\lambda)\mathcal X_e$ per link direction.
For a joint Borel reading use one weak derivative
on its coefficient with all identical arguments
moving. First hold that factor outside the
following polynomial calculation.

For an equation stack $F$ as in births put
$s=-C^{-1}F^t\xi$, $K=CD$, $S(u)=u^t K u/2$.
The equation exponential with its one square
is exactly $\exp(S(\lambda+s)-S(\lambda))$.
Thus in the actual Berezin integral its insertion
on the rest $O$ gives $W=O(\lambda-s)$.
All other odd sources are still attached.
On a specified ordinary factor or clover take
the shift followed by this translation. For a
link derivative of such a factor the resulting
expression is $(v-v(s))(\mathcal X_e O)(\lambda-s)$.
The contribution with $-v(s)$ is the direct
equation hit at the velocity. Birth terms
differentiate through every coefficient of
their shared covariance.

For marked equations set $s=r+t$ with $r$ the
marked part. Use the factored difference as in
marked (3) on the equation exponential. After
translation the letter term is $b^t K r W$.
For a link derivative with dot on coefficients
it is
\[
 (v-v(s))\left\{\lambda^t\dot K r-\tfrac12 r^t\dot K r
       +\dot t^t K r+\dot r^\ell\partial_\ell S(\lambda)\right\} W .
                                                                    \tag{1}
\]
Indeed the two translated arguments in the
difference are $\lambda$ and $\lambda-r$.
In the last term integration by parts gives
$-v\dot r^\ell\partial_\ell W
-(\partial_\ell v)\dot r^\ell W+
v(s)\dot r^\ell\partial_\ell W$ under the integral.
The derivative of $v$ and the **positive** last
term are both needed. This proves the joint
hit on the full square, even when both positions
are marked. It uses the original signed density,
including every zero-mode minor. Equivalently
use incidences §§1–2 on the centered word with
the opposite sign for the transposed measurement
commutator. Under a normal product conversion
one must differentiate the conversion as well,
by expanding (1) in births and the mixed
terms of births (3) before setting any source
to zero.

## 2. Independent two-site calibration

The unaltered letter shift on a six-run ordinary
$Y_j$ with row $b_j$ is
\[
 -2d_N D_Y Y_j,\qquad
 D_Y Y_j=\sum_p H_p(fB_p C^{-1} b_j^t) .                           \tag{2}
\]
Keep the test of $j$, its corner and its spin
transitions in each summand, and evaluate $f$
at its site. This follows by transposing
$\gamma(F)^t C=-C\gamma(F)$ and using $a^{5/2}$
on $Y_j$. Test against one $H_p$ at the same
site with the same corner. Contract the two
corner indices by $\delta/8$ and sum with
$a^4$ quadrature, dividing this weight out
of the two coefficients just for this
calculation. Only the unmarked vacuum is
needed for the calibration. The response is
$-2d_N(\kappa_F+O(y^{-1/60})) fB_p C^{-1}b_j^t$
by moments (1), including the off-plane error
in the spin matrix norm. The corner transports
cancel in this test.

On $H_p$ take the gauge variation of its
**leaves**, keeping its external transport.
The coefficient per endpoint before the
clover divisor is $d_N a^{3/2}/2$. With
the same $Y_j$ and contraction we obtain
\[
  d_N G fB_p C^{-1} b_j^t + O(y^{-1/16}),\quad
 G=\int\frac{\cos^2(k_\rho/2)\cos^2(k_\sigma/2)(u_\rho+u_\sigma)}
                  {\omega-1+U/2}\,\frac{d^4k}{(2\pi)^4},          \tag{3}
\]
on the zone of tiles (9), $u_l=4\sin^2(k_l/2)$,
$U=\sum u_l$, $\omega^2=1+\sum_{l<m}u_lu_m/2$.

To prove (3) condition first on a successful
box of radius $5R$, $R=\lceil y^{1/32}\rceil$,
as an indicator in the integral. In its radial
gauge use bonds §2 at the varied endpoint.
Its replacement pair at offset $z$ from the
site is $-G_{\rm free}(z) C^{-1}$ in raw field
order. The near row of $1-G_R D$ and the
two far slots have total cost at most
\[
 C y^{2\varepsilon}
       (R^3\tau(y)+e^{-c'R}+R^{-3+2\varepsilon}+a)
\]
by retained (2), $\varepsilon=10^{-9}$.
Indeed the near envelope and the far bounded
row sum are those of bonds §2, and a far pair
has no self contraction and both distances
at least $R/8$ up to a fixed shift. The
success predicate is independent of the
gluino derivative. No external letter is
being varied in this calibration except the
test partner. Replacing the leaf matrices
and the transported endpoint by identity
costs $C R^2\tau(y)$ per factor and moving
$f$ to the site costs $C a$. The complementary
integral of both expressions is bounded by
a polynomial times $R^4 e^{-S_y^{3/2}}$
by the first-flag estimate of retained.
Since $\tau(y)\le C S_y y^{-1/2}$, this proves
the error used in (3). The estimate is for
the integrated signed coefficient.

On each occurrence $\Pi_0$ fixes the traceless
generator at identity, with factor $1/4$
and the orientation of the leaf. Thus the four
$\sigma$-links with their two endpoints give
$(1+e^{-ik_\rho})(1+e^{-ik_\sigma})
(e^{ik_\rho}-1)(1+e^{ik_\sigma})/4
=2i\sin k_\rho\cos^2(k_\sigma/2)$, counting
the near and far sides with opposite signs.
Use the negative exchanged expression for
$\rho$. The constant part of the inverse
multiplier drops out by reflection. The
remaining term $-i\gamma\cdot\sin k/(\omega-1+U/2)$
gives (3) by anticommutation and the minus of
the raw contraction. The identity on the
octet has trace eight, canceling the divisor.
Since $\omega\ge1$ with strict inequality on
the set with two nonzero $u_l$, (9) of tiles
gives $0<G<2\kappa_F$. In particular both
separate local tests are nonzero for suitable
polarizations. With only the mark on $H$ the
letter action is zero. With only the mark on
$Y$ the letter response is nonzero. This gives
two independent marked readings.

## 3. Subtraction at a specified position

At the clover use the odd replacement
\[
                 D_H H_p=E(fB_p)
\]
at its actual six-run site with its original
corner data. This means the $a^{3/2}$ column
before $D$ in the **whole** equation stack.
Give the other arguments the same births and
masks as for an ordinary unvaried reading.
The matched pair against $Y_j$ has spin matrix
$-f B_p C^{-1} b_j^t$, with the same $a^4$
and connector as (2). Thus the local projection
of the gauge hit fixed by (3) is $-d_N G D_H$.
The only additional finite multiple of this
row making the sum of the two active hits
vanish in the calibrated velocity is, to
leading order,
\[
                 d_N(G-2\kappa_F/q)D_H .                           \tag{4}
\]
We take this exact choice. Indeed use $-1,-q$
on (2) and on the gauge row respectively,
and the nonzero spin test of §2. This fixes
the limit within the one-parameter mixing.

Here is our precise cutoff prescription.
For each lifted hit subtract its incidence
value on the smooth **variation** argument.
Use the actual differentiated coefficient
of §1 for this value, with all the original
contractions. Keep as finite parts (2) for
a six-run ordinary and $-2d_N\kappa_F D_H/q$
for a six-run clover. Elsewhere take zero
finite part for elementary hits. In particular
this includes the hit of a transport, any
of the 21 local placements, or a joint hard
graph coefficient. Take the two positions in
(1) with the factored restriction of §1.
For the six-run ordinary one can simply keep
its original gluino shift using (2) and the
common incidence prescription on the resulting
word. No variations are added to an unmarked
position. In field order place $(-1)^b$ at
a mark after $b$ odd positions. For an odd
velocity moved back to the left this sign
cancels.

We specify locality and accuracy of this rule.
Before a limit one can use the exact endpoint
test on a link mark, with the respective
transport for each end, and the exact site
test for the gluino derivative. This removes
the raw contact at its support. A site hit
of $K$ or a mark of $\dot K$ in (1) has the
exponentially local chain with the specified
site or bond. For a prescription supported
on a shrinking tube in the smooth profile
use instead $P_{x,z}$ of edgejets §3, centered
on the measured site for a short kernel, on
the actual midpoint for a transport, gauge
or graph derivative and on the clover site
for its leaves. A new equation hit at a
velocity uses the velocity endpoint. Keep
the tails outside $y^2$ in the original
reading. Sum the two endpoint expressions
in the original order, including every
earlier scalar pair and the tangents on
that pair. Put the weight of each assignment
on its original addresses. In particular
the diagonal test of §2 may be evaluated
before summing any sites. No replacement of
a whole path by a measurement at its endpoint
is being made.

The difference from exact lifted subtraction
is $O_{d,h,\rho}(M^{-h})$ for every fixed
$h$ in variation on the measured graph on
the physical reading. At fixed cutoff the
absolute cost is polynomial in $M$ by hard
and edgejets (2). The physical terms are the
original stencils with bound multiple (6),
with the forces kept in their one weight.
Only one link derivative occurs. One weak
transpose onto that density differentiates
a fixed number of stencils and possibly one
singular frame. For an absolute estimate with
a force on a differentiated frame window
use hard (1) with its smooth majorant
on each affected face, as justified below
for products. Thus the tube bound of hard §2
applies. The profiles before any mask
differ by every inverse power in every
required fixed derivative by edgejets §3.
The marked chain tail gains $e^{-c' y^2}$
as there. This proves the assertion for
each retained summand, also after summing
placements. For an independent open history
one can simply use exact lifted subtraction
before the weak transpose, as in marked (1).

The following version of the majorization
keeps the original collar exactly. On the
positive set let $u(V)=b(V)b(V^{-1}U)$
in the convolution of finite §1, with the
arguments translated according to its
convention. For each fixed derivative
bound the integrand by $C u^{1-\delta}$,
$\delta$ arbitrarily small. In the
probability measure $u\,dV/\int u$ use
Hölder on the product of $j$ logarithmic
factors, obtaining at most the expectation
of $C u^{-j\delta}$. Multiplying back by
$w$ gives $C\int u^{1-j\delta}\le
C\int u^{1/2}$ when $j\delta\le1/2$.
This applies also after a further fixed
number of derivatives by expanding the
quotient rule first. Hence hard's smooth
comparison weight with exactly the same
support suffices directly.

These are finite definitions of the measured
contacts. They permit substantial incidence
subtractions even at the interior bonds of
long measured paths. We do not infer a
separate small bound on their unsubtracted
derivatives. All changes can be undone by
restoring the recorded original hits and
removing the finite parts. In particular
they change no microscopic velocity away
from the designated measurement incidences.
