# A local probability bound with the clipped determinant included

Use the [one-height laws](README.md). This argument works separately
on each actual event $T$, including the fixed residual. It needs no
pressure input beyond positivity. Write $L=1+\log N$.
All powers in $L^{O(1)}$ are bounded for the fixed mask sizes used here.

Take the opposite Weyl projection $M$ of CE/pencil, fixed at
zero index by convention. Use the rectangular map
$F=D|_{\operatorname{ran}M}$ into the full spin space. Put
$$
 S=\mathbf1_{[0,t]}(|F|),\qquad
 R=1-\operatorname{proj}(F(1-S)\operatorname{dom}F),\qquad
 w=\prod_{i=1}^{6V}\max(s_i(F),t).
$$
Count **all complex** singular values of this restriction.
The quaternion pairs give $w=\prod_{i=1}^{3V}\max(a_i,t^2)$
exactly by CE (C1). The response at a positive link $e$ is
$$
 B_e(v)=R (\partial_{e,v}F) S,\qquad v\in\mathbb R^3 .             \tag{R1}
$$
Use right Lie coordinates in fixed orthonormal units, up to any
fixed scaling. Differentiate the signed shifts inside the actual
half-overlap. The projections are frozen at this field. The antiunitary spinJ
times conjugation used in Q/local commutes with the real-link
operators and their real derivatives, so these compressions
are quaternionic.
A mask $J$ is one link or two distinct links. Put
$B_J(v)=\sum_{e\in J}B_e(v_e)$. A rank $p$ response of size $u$
means that on some real $p$-plane in the Lie variables
$\|B_J(v)\|_{\rm op}\ge u |v|$.
No selected singular line, gap above the soft band or inverse
column bound is required.

## 1. Estimate

Take $d=3|J|$, $1\le p\le d$, $l=1,2$. Besides the response
require that in **some** unit real direction $v$, the first $l$
quaternion singular values of $B_J(v)$ are at least $u$. For $l=1$
this is automatic. Call the joint event $E(p,l,u)$.
We will prove
$$
 \boxed{\quad
 E_{P_t^T}[\mathbf1_{E(p,l,u)}\,\kappa_{J,l}]
       \le L^{O(1)}(t/u)^{p+2l},\qquad N^{-1/2}\le u\le C .
 \quad}                                                            \tag{R2}
$$
Here $\kappa$ is a bounded geometric weight using only the
restricted gauge density, charts and polynomials. It is at
least $\beta^{-99}$ on inner links allowing a full $c/\beta$
neighborhood inside $T$. It need not be bounded below on the whole
residual. The estimate holds even conditional on the exterior
almost surely when conditional mass is positive.

Use a finite cover of the link group by small exponential cubes
whose half cubes still cover, and product charts for $J$.
Identify full cubes with $Q=[-1,1]^d$ by constant rescaling.
Take them small enough for §2.
At $z$ in a half cube freeze the exterior. Let $g$ be the product
of the coordinate Haar Jacobian, the corrected face weights touching
$J$ and $\mathbf1_T$. With normalized cube Lebesgue measure put
$$
 k(z)=\min\left(1,\inf_P
 \frac{\int_Q |P(y)|\min(1,g(y)/g(z))\,dy}
      {\sup_{|v|=1}|\partial_v^{2l}P(z)|}\right),                   \tag{R3}
$$
where $P$ runs over real polynomials of total degree at most
$n=\lceil L^3\rceil$ with nonzero denominator. Use zero at $g(z)=0$.
Take $\kappa_{J,l}$ the maximum over covering half cubes with
their respective densities. Rational coefficients suffice by
continuity, so this is measurable. For gauge-invariant readings
one may use the inner-ball criterion below or average over site
gauges with the same rotation in all readings.

If $g(y)\ge c g(z)$ almost everywhere in a cube of radius
$c/\beta$ about $z$, then eventually
$$
 k(z)\ge c'\beta^{-d-2l}n^{-2d-4l}\ge\beta^{-99}.
$$
The iterated one-dimensional Markov polynomial inequality bounds
the denominator by $C(n^2\beta)^{2l}$ times the supremum on that
cube. A subcube of relative volume $\ge c n^{-2d}$ retains half
the supremum by the first derivative bound. The density condition
holds if affected faces lie in a fixed compact inner collar and
all such variations stay in $T$. Only finitely many Wilson
factors change, with bounded ratios, and the convolution stays
strictly positive. The Wilson gap preserves index there.
For the full index events no further test is needed.
For the PI (R1) residual one must also check the restriction
under the variations, even if the changed links are far from
a candidate repair. The witness price depends on the entire field.

## 2. A common polynomial space

Throughout a cube containing a positive point freeze $M$ there.
The index stays constant by operator-norm stability of the Wilson
gap on small cubes. The same series as PI/determinant (D3)
gives holomorphic $F(y)$ on the complex polydisk of radius four
in rescaled variables. Indeed the adjoint exponential and its
inverse vary by at most a constant times the original chart
radius there. Use the backward inverse as in A/marked_locality
16–90. From $\|1-H_W^2/256\|\le511/512$ on the closed support
one still has norm $\le1023/1024$ there for small enough charts.
Truncation at order $m$ has tail $O((1023/1024)^m)$ and its
difference from truncation at a real point $z$ of this cube
has rank $O(m)$ by telescoping stencil powers on at most four
changed endpoints. Thus $s_i(F(y)-F(z))\le C e^{-ci}$ in
decreasing order, uniformly.

Let $b=6V$. For a square compression of $F(y)$ between any
orthonormal frames of complex length $j$ use its determinant
times $t^{b-j}$. Allow a constant subtraction $A$ from $F$
with complex rank $\le4$ and norm $\le t$. Every such normalized
minor $P_*(y)$ satisfies
$$
 |P_*(y)|\le C w(y)\quad(y\text{ real}),\qquad
 |P_*(y)|\le e^{C L^2} w(z)\quad(y\text{ complex}).                 \tag{R4}
$$
For the second bound factor $F(y)-A$ on the right by
$H_z=\max(|F(z)|,t)$. The remaining map is a contraction plus
an error with singular values at most $C t^{-1}e^{-ci}$ by
the preceding rank bound. Its exterior norm of any order is
at most $\prod_i(1+C t^{-1}e^{-ci})\le e^{C L^2}$ by min–max,
using $|\log t|=O(L)$. The exterior norm of $H_z$ times
$t^{b-j}$ is at most $w(z)$. On the real cube factor by $H_y$
instead, with just the rank-four error of norm at most one.
Taking a maximizing unshifted minor (use all singular values
above $t$) gives $w(y)\le e^{C L^2} w(z)$ for real $y$ too.
Thus $w$ occupies $O(L^2)$ dyadic bins relative to its maximum.

Taylor truncation at degree $n$ about the cube center approximates
real or imaginary parts of all these minors on $Q$, including
derivatives through order four, to absolute error
$\epsilon w(z)$ with $\epsilon=e^{-cL^3}$. Use Cauchy bounds on
a polydisk of radius three and sum the polynomially weighted
geometric tail. All approximants lie in the **same** real space
of dimension $m=\binom{n+d}d$, even for different fields, $j$
and frames.

## 3. How the determinant supplies $2l$ powers

At a responding point $z$ use the hard input frame of $1-S$,
complex dimension $j$, and corresponding output singular frame.
Its square block $G$ has $t^{b-j}\det G=w(z)$ in matching bases.
Include the empty hard block. Extend input and output by $l$
quaternion vectors each, in $S,R$ respectively, chosen as right
and left singular vectors of $B_J(v)$ for the selected direction.
In chart coordinates allow a fixed constant loss in $u$ by the
uniform bounds on the differential and its inverse. Subtract the
value at $z$ of this soft-to-soft block as a constant matrix
between the added frames, of rank $\le2l$ and norm $\le t$.
Both cross blocks vanish at $z$. The normalized $(j+2l)$-minor
along the chosen unit chart direction has leading term at
displacement $s$
$$
     w(z)(s/t)^{2l}\det B_{\rm sub} ,
$$
where the absolute complex determinant of the compressed derivative
is at least $(cu)^{2l}$. In the determinant expansion all added
rows must be differentiated to reach degree $2l$, and the original
rows at order zero occupy just the hard columns. After a constant
phase the real part has derivative of order $2l$ at least
$c w(z)(u/t)^{2l}$. The subtraction matters at nonzero low heights.

Apply (R3) to its approximating polynomial and use (R4).
With $I_Q=\int_Q wg$ one obtains
$$
 k(z) w(z)g(z) \le C(t/u)^{2l}(I_Q+\epsilon w(z)g(z)).             \tag{R5}
$$
The truncation at one in (R3) yields the stated additive error
even at very small $g(z)$.

## 4. How the responsive set supplies $p$ further powers

Restrict to its subset $E$ in one dyadic bin $W/2<w\le W$
and the chosen half cube, of positive Lebesgue measure.
For any unit complex $a\in S$ and $b'\in R$, border the hard
frames by just $a,b'$ and subtract the constant soft entry
as above. The **first** derivative of this normalized minor
in any chart direction $v$ equals
$$
                (w(z)/t)\langle b', B_J(v)a\rangle ,              \tag{R6}
$$
using the Lie image of $v$ on the right.
Allow arbitrary unit complex vectors and real components
after phase rotation. These real tests norm the operator.
Their approximants have supremum $\le C W$ on $E$,
while on a $p$-plane at $z$ the maximum absolute directional
derivative over the family is $\ge cWu/t$ on every unit vector.
The family can depend on $z$.

Choose a basis $P_i$, $1\le i\le m$, of the common polynomial
space, with $\sup_E|P_i|\le1$, such that every polynomial of
supremum one has all coefficients in this basis bounded by one.
The supremum is a norm since $E$ has positive measure. Maximize
the absolute coordinate determinant over $m$ vectors in its
compact unit ball and replace one column to obtain the property.
Thus the $m$ by $d$ gradient matrix of the basis has its $p$th
singular value at least $cu/(mt)$ on $E$ by min–max.
By Cauchy–Binet the sum of absolute $p$-minors is at least
$(cu/(mt))^p$. Each such minor integrates over $E$ to at most
$C_d n^p$. Freeze the other $d-p$ coordinates and apply the
area formula to the selected $p$ polynomials. Their image on
that slice lies in $[-1,1]^p$ and at any value there are at
most $n^p$ preimages with nonzero Jacobian by the isolated
root bound of Bézout. This allows other singular components,
since any finite list of regular roots survives a generic small
complex perturbation. Integrate in the frozen coordinates.
Consequently
$$
                       |E|\le L^{O(1)}(t/u)^p.                       \tag{R7}
$$
There is no charge for choosing eigenvector frames or the hard
dimension at each point. Integrate (R5) over the bins and sum.
The error term costs $O(\epsilon I_Q)$ inside the parentheses.
Sum the finite cover, reinstate the unchanged exterior faces and
integrate. This proves (R2).
