# One sequence of filters for arbitrarily high derivative orders

OpenAI Codex, 2027-01-01. Input for the local physical fields.
Use [the variable spin history](../../research/overlap_adjoint_20261205/overlap_schedule_bands_dec26.md)
and [the stationary estimate](../../research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
with [bands](bands.md), [stationary](stationary.md) and
[screening](screening.md). For the pure steps use
[§16.1, pp. 194–196](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=194)
and the order of finite requirements in
[§48, pp. 400–402](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=400)
of the pinned manuscript. We retain the bare field,
the one-species Pfaffian orientation and the same
four AP seams. This changes the auxiliary integration.

## 1. Parameters and the flat identity

Write $J_s\ge6$ for the nondecreasing unbounded
smoothing index with jumps at most one and finite
intervals of constancy. Let $L_s=a_{s-1}/a_s=L(J_s)$
be nondecreasing large powers of three,
$M_{s,t}=a_s/a_t$, $m_s=J_s-1$.
On $s\to s-1$ take $J_s$ gauge averages as in
stationary §1 and $m_s$ centered probability boxes
in the spin column, times $L_s^{3/2}$. Average paths
in coordinate orders on the total displacement.
Use the same tags, real octet representation and four
seam signs throughout a draw. For $M=M_{s,N}$ put
\[
 H(q)=\prod_{s<t\le N}h_{L_t}(M_{t,N}q)^{m_t},
 \qquad
 v_{s,N}(p)=M^{-1}\sum_r H(q_r)^2
               \frac{\sin q_r}{\omega(q_r)+k(q_r)},\quad
 q_r=(p+2\pi r)/M .
\]
Use the involution and graph $X_{s,N}$ of bands §1
on this vector. At $s=N$ this is the Wilson symbol.
At each join $X_{s-1,N}=S X_{s,N} S^*$ in the alias
spaces, because a full alias is $l+L_s r$ and the
step multiplier on the transpose is
$L_s^{-1/2} h_{L_s}((p+2\pi l)/L_s)^{m_s}$.
The formula is valid off the poles. In particular
the incoming projection at a change of index
remembers all earlier convolutions.

For $s<N$, factoring single boxes gives
\[
 H=h_M^{m_{s+1}}\prod_{s+2\le t\le N}
                    h_{M_{t-1,N}}^{m_t-m_{t-1}} .
\]
At $q_r$ the product after the first factor costs
at most $\exp(|\Im p|_1/4)$ since
$\sum_{t\ge s+2}M_{s,t-1}^{-1}\le1/2$.
The first factor uses $m_{s+1}\le J_s$ and retains
one summable square by bands §1. It and the remaining
principal factors equal one at zero with zero linear
term. The pole removal there with $A=H(p/M)^2$
has denominator two at zero. On the real cube the
denominator is at least $M^2(\omega+k)$, giving the
common strip at index $J_s$ by the same local and
complement estimates. Thus the projection at zero
is $P_-$ with derivative $i\Gamma\gamma_\mu/2$,
and $v=2p/|p|^2+O_{J_s}(1)$. Apply the cut and
interpolation of bands §1 using these constants.
The auxiliary rank differs from **$16V_s$** by
a multiple of six on the chosen small collar.
The top comparison uses the physical gap and the
actual $P_1(V)$ of repair §4.

## 2. Both ends and compatible caps

Write $j=J_s$, $L=L_s$ and allow $C_j$ to depend
on the adjacent orders before choosing $L$. The
nonprincipal $X_{s,N}(q_l)$ costs $C_j L/|l|$ and
the principal costs $C_jL/|p|$. The principal step
weight has modulus at least $c_j/\sqrt L$ on the
cube. Applying the solve of bands §2 gives $C_j L$
for the inverse, including the pole by continuity
of both Grams. The alias bound for either open end
with its coarse projection is
\[
 C_j\sqrt L\,(1+|l|)^{-1}\prod_\mu(1+|l_\mu|)^{1-j}
\]
on a smaller strip, by isolating the principal term
in §1 multiplied by the coarse projection. A fine
difference of order $q\le j-2$ costs
$C_j((1+|l|)/L)^q$. The worst power on a largest
coordinate is then $-2$, summable. Inverse transformation
costs $L^{-2}$ and a contour shift gives exponential
sums $C_jL^{-3/2-q}$ at fixed fine endpoint, with
reverse sums $L^4$ times these. At zero the principal
projected end on the band has factor $\sqrt L$.
Nonprincipal weights vanish through order $j-2$.
More precisely on a polynomial input one differentiates
the projected plane waves, so derivatives also act
on the analytic principal amplitude. Its top derivative
on the plane wave has this constant factor and each
lower derivative carries the corresponding Taylor
coefficient of the amplitude.

In the common fine frame of repair §3 the two column
sums are $L^{-5/2},L^{3/2}$. One box is already
uniform on residues modulo $L$. Path lengths are at
most $2(j-1)(L-1)$. Thus the lift estimates of bands
§3 have the same powers with $C_j$ since the number
of internal coordinates is still $32(L^4+1)$. In
particular the two inverse errors at zero displacement
are $\le C_j\delta L^{82}$ for the chord, straight-root
and wave tolerance $\delta$. With $P$ extra endpoint
moments the final end errors are
$\le C_j\delta L^{180+3P}$, by the same lift applied
with length powers and convolution at a smaller rate.
Take $\delta\le c_j L^{-200-3P-j}$, $P\le j-2$.
At a rate below this one and the stationary rates in
§3 the two resolvent contours and both lower gap tests
have finite bounds. The graph perturbation changes
either Gram by at most a fixed multiple of its norm
since the formula has degree at most two. Decrease
its cap for Neumann ratio below $1/2$ and additional
end error at most $L^{-20-j}$. For any fixed derivative
order $R+2$ decrease the rate again, paying a polynomial
in length of degree at most $(P+1)(R+2)$ in differentiated
products. Equivalently differentiate the inverse by
successive resolvent identities. Only smooth charts
use this differentiation.

Use a single repair field at each shared level with
the smaller of the neighboring caps. Make
$\eta+8d_0$ and $2Ld_0$ of repair §3 meet the two
tolerances. Reduce the good thresholds after fixing
these constants. Both the projection at the fine
comparison and the transferred column see exactly
the clipped array in the raw tree gauge, including
across an order change. The physical input is restored
by the signed changes on its actual support.

## 3. Exponential widths through index changes

Use $C'_j$ for finite constants after the neighboring
ratios have been fixed. Take the gauge classical data
of the pinned §§8–9 for both transitions permitted
in §16.1. The group has the simple Lie algebra, analytic
faithful metric and fixed positive stiffness checked
in stationary §§1–2. Use the gauge loop bound
$C_j L^4+C_j L^{-2}\|r_{2,s}\|$ at the outgoing level
as in (9.4). Require its inherited multiplier $\le1/4$.

For the two graph orders followed by the scalar of
stationary (1) use anchored absolute sums with
$(1+d)e^{b d}$ on the total length $d$. At one step
the inherited multipliers in this order are
\[
      C_j L^{-1},\qquad C_j L^{-3},\qquad C_j L^{-1/2}
                   \qquad(6 b_{\rm out}\le L b_{\rm in}).
\]
The first two are $L^{5/2}L^{-3/2} L^{-2k}$ from §2
and the covariant curl bounds for $k=1,2$. For the
scalar subtract the two curl arguments at the anchor
in the zero-moment sum. Through distance $\sqrt L$
a fine difference costs $C_j d/L^5$ before the
$L^4$ preimages. Above it use the first moment.
An inherited length costs at most $3d/L$ apart
from bounded shifts and end and curl displacements.
The latter use the pre-ratio upper bound for the
output rate. Thus the multipliers are independent
of a positive lower bound on the input rate.
Winding circulation costs have spare exponential
$b_{\rm in} L n_{s-1}/2$ by the indicated inequality.
Take $L\ge24$ and all multipliers $\le1/4$.
Generated terms in each order use only earlier rows
at both ends. Stationary §§3–4 give finite bounds
at some positive rate by the stationary lift,
two differentiated Grams and gradient zeros,
keeping both trilinear colour tensors until the
two-index invariant pairing is taken.

For equal indices choose in order each rate below
half the generated rate and below its pre-ratio cap,
and radius $B$ at least four times the generated
bound and at least one. These bounds propagate.
One transition from bounded data at $j+1$ gives some
finite radii at positive rates of order $j$. To return
to the chosen first rate, double at each subsequent
constant step up to that rate. The factor six above
permits this and after $r$ such steps the radius is
at most $4^{-r}B_{\rm in}+B/3$. During these steps
retain any permitted positive rates on later rows.
Once both endpoints satisfy the chosen first bounds,
repeat on the second row and then the scalar. The
loop uses the same numerical recovery. Choose the
length at each order at least two beyond the resulting
finite return time. Then any cutoff inside an interval
starts there with zero rows and every full transition
has admissible input. Use the smallest rate and largest
radius of this finite list as bounds at that order.
They only use neighboring fixed ratios. This fixes
the displacement requirement of §2 by cutting the
stationary tails first, excluding retained windings
by a side threshold, then using a sufficiently small
curvature cap on each remaining term.

## 4. Slope on arbitrary intervals

Set
\[
 y_s=x+\frac{33}{4\pi^2}\log M_{0,s},\quad b_s=\lceil(\log y_s)^2\rceil,
 \qquad c_0=x,\quad c_{s+1}=c_s-u_{g,s}-u_{f,s}.
\]
For two periods with shorter side $n_s\ge B_j b_s$,
the stationary row differences including the matter
increment at level $s$ are bounded by $e^{-n_s^{3/4}}$
after delay. Indeed short paths lift to the common
cover, open AP signs agree after removing the shortest
representative, and nonmatching paths have length
at least a fixed fraction of the side. In inverse
products apply the resolvent identity, reducing the
rates in §3 by successive fixed fractions in order
of the three rows to pay for extra powers of length.
The same-order rate relation persists. Repeat the
finite recovery for these rates. Thus the discrepancy
obeys $D_s\le C'_j(e^{-c'_j n_s}+D_{s+1})$, $D_N=0$.
Delay the changes so $C'_j,1/c'_j\le(\log y_s)^{1/100}$
at either endpoint. Each summand then fits half the
bound by $n_{s+1}\ge3n_s$. This also covers the AP
error in the two stationary Taylor matches.

For the shell Hessians of screening §§1–2, let $J_s^f$
be the fermion response and $P_s(\rho)$ the gauge
response with slab width $\rho$. On this history
\[
 \begin{split}
 |J_s^f-3\log n_s/(2\pi^2)|&\le C'_j,\qquad
 |J_s^f+u_{f,s}-J_{s+1}^f|\le C'_j(1+\log n_s)/n_s,\\
 |P_s(\rho)+33\log(1/\rho)/(4\pi^2)|&\le C'_j,\qquad
 u_{g,s}=\lim_{\rho\downarrow0}
               (P_{s+1}(\rho)-P_s(L_{s+1}\rho)).
 \end{split}
\]
The principal spin derivative in §1 and the common
AP wave give exactly the spin trace of screening §1,
with adjoint trace 18 and one Majorana half. The
other aliases of the gauge lift vanish to the required
order since $J_{s+1}\ge6$. The matter identity uses
the actual adjacent projections in §1. In gauge
elimination the tree fixing, slice gap and determinant
shear of screening §2 are for one step, and the
classical Hessian match through second order uses
the output of this step including at a change.
Hence the two-sided comparison uses the actual
classical data at every intermediate level.

Sum at successive slab widths $M_{s,t}\rho$ before
sending $\rho$ to zero. Apply the separate Hessian
bounds only at the two ends, using
$\sum_{s\ge i}n_s^{-1/2}\le n_i^{-1/2}/(1-3^{-1/2})$
for the mesh errors after delay. The result is
\[
 |c_t-c_i-\tfrac{27}{4\pi^2}\log M_{i,t}|
       \le C(1+(\log y_t)^{1/100}),\quad
                   3y_s/4\le c_s\le3y_s/2.                         \tag{1}
\]
The last assertion uses $9/11-3/4=3/44$ with large
$x$. At the first permitted step of each index take
$b_{s+1}\le2b_s$, $b_{s+1}^2\le3b_s^2$ and
$B_j\le b_s$. Thus shortened tori of starting side
at least $b_s^2$ are allowed. The logarithmic delays
can be increased at each index by lengthening the
preceding constant interval before the cutoff sequence
is selected.
