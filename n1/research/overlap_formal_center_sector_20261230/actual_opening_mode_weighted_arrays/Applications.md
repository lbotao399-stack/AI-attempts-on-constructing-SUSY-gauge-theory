# Thin targets, hot patches and two-sided local tests

Use [Tilt](Tilt.md) (M1)–(M13), including its full Haar
and gauge density, with the exact O and Q inputs of [Build](Build.md).
All tests below concern the same $B=0$ gauge fields and the two
undivided products in (M1). The additional two-sided estimate
in §3 uses [ResponseMass](ResponseMass.md), abbreviated RM.
No determinant pressure estimate is needed.

## 1. Adaptive tests at individual marks

A link event $\mathcal A_e$ can use any Borel target for a
plaquette containing $e$ once, depending on every other link but
not on $e$. If its target Haar volume is at most
$\delta\beta^{-3/2}$, then (M8) holds with $q\le C\delta$.
Indeed the map from the inverse displacement to that plaquette
is Haar-preserving before restricting to the displacement ball.
The ball volume is at least $c\beta^{-3/2}$. One can impose
any further measurable conditions, including any global or
mode-dependent thinning of this particular event. The target
itself must satisfy the volume condition at every fixed exterior.
A union over multiple alternative predictions for one link
costs their total volume. Different **links** require no union
loss by (M10).

Examples, using fundamental operator chord, include the following.

* Chord $\le\xi/\sqrt\beta$ costs $q\le C\xi^3$. A match of
  Wilson deficit $1-\operatorname{Tr}(U_f)/2$ to an exterior
  prediction within $\xi/\beta$ on chord $\le A/\sqrt\beta$
  costs $q\le C A\xi$. This follows from radial Haar density
  $(2/\pi)r^2\sqrt{1-r^2/4}$ in chord $r$, with deficit $r^2/2$.
  A neighboring parallel face avoiding $e$ can supply the prediction.
* Let an exterior loop have chord in
  $[b_0/\sqrt\beta,A/\sqrt\beta]$ and be based at the same
  point (or transported there using links excluding $e$).
  A commutator of matrix norm $\le\xi/\beta$ in the additive
  convention, with the tested face cold as above, costs
  $q\le C A\xi^2/b_0^2$ at sufficiently large $\beta$.
  Indeed in unit quaternion coordinates the cross product of
  vector parts has norm at most $\xi/(2\beta)$. The fixed vector
  has length at least $b_0/(2\sqrt\beta)$ and the allowed vector
  lies in a cylinder of length $2A/\sqrt\beta$ and radius
  $\xi/(b_0\sqrt\beta)$, with bounded local Haar density.

Thus the mode-heavy parts of the local repetition and commutation
events of P §4 with $R_e\le L\sqrt\beta$, $D_e^*\le M$ are
absorbable by (M12)–(M13) for small fixed tolerances, down to
one marked site. Neither the cardinality nor geometric complexity
of the selected array enters. The result does not bound an
unweighted search for even one repetition among $O(V)$ trials.

## 2. A hot patch forces a large accessible derivative

The force test $q=1$ of (M12) is useful even for marks with no
thin target. We give an application depending only on local
plaquette sizes and the two spectral costs. Fix an integer
$D\ge1$ and a bound $B\ge1$. Work on $g>0$. Consider any translate of a
closed lattice cube of side $D$ (in lattice units), $N>2D+4$.
Use all its edges, including those on its boundary. Suppose the
maximum internal plaquette chord is
$$
        H/\sqrt\beta\le m\le m_D
$$
and every **outside** plaquette incident to a cube edge has
chord at most $B/\sqrt\beta$. For sufficiently small fixed $m_D$,
$H\ge C_D B$ and large $\beta$,
$$
                 \max_{e\text{ in cube}} F_e\ge c_D H\sqrt\beta.    \tag{A1}
$$
No curvature assumption is made further away.

In a tree gauge inside the cube every internal link is within
$C_D m$ of identity. In fact each fundamental tree loop is
contractible by finitely many plaquette moves within the cube,
with a bound depending only on $D$, and each move costs at
most $m$. Write $A$ for the resulting Lie angle one-cochain
in the convention $-i A\cdot\sigma/2$, and $f$ for the internal
plaquette log angles. Use unweighted Euclidean cochain norms.
Then $\|A\|\le C_D m$, $c m\le\|f\|\le C_D m$ and
$f=d A+O_D(m^2)$ for the ordinary signed coboundary.
If $m_D$ is small,
$$
 c m^2\le\langle f,d A\rangle=\langle d^* f,A\rangle,\qquad
                        \|d^*f\|\ge c_D m .
$$
At the current field take link derivatives **holding the frame
fixed**, including on the tree. The derivative of $f$ in these
coordinates is $d+O_D(m)$ by smoothness of the finite products.
The Wilson term contributes to the internal log gradient
$-(\beta/4)d^*f+O_D(\beta m^2)$, since
$\operatorname{Tr}(U_f)/2=\cos(|f|/2)$. The smooth log collar
term costs $O_D(m)$ by stationarity at identity. Incident
exterior faces contribute $O_D((1+\beta)B/\sqrt\beta)$ even
when their edge frames are large, since transports are isometric.
Taking $m_D$ small and $H/B$ large proves (A1). Norms of link
forces are invariant under the tree frame change. No assumption
is made on the sign of an individual Wilson derivative.

For any Borel collection of these cubes choose in each a maximizing
edge by a fixed tie rule. Retain cubes for which the chosen edge
satisfies $R_e\le L\sqrt\beta$ and $D_e^*\le M$ and take their
union of sites $\mathcal U$. Duplicate edges are counted once.
For $x$ in a retained cube its chosen edge has
$K_e(x)\ge e^{-4\kappa D}$. Hence
$$
 \sum_{e\ {\rm chosen}} a_e^2
           \ge e^{-8\kappa D} \operatorname{Tr}(\mathbf1_{\mathcal U}S).
$$
Thus the event on $\mathcal D_w$ that these sites carry right-line
trace at least $b>0$ has second-deletion cost at most
$$
 C_D L^3(1+M)b^{-5/2}
            e^{-c_D \sqrt b H/L}(z_0+B_2).                         \tag{A2}
$$
This includes a single cube, no matter where chosen. It also
allows arbitrary overlaps. It makes no assertion about a
stationary large-curvature region extending beyond the tested
cube or about proximity to the support boundary.

## 3. A two-sided alternative on stable arrays

For a fixed or stable array we can drop (M6) altogether when
both soft lines have common mass. Here use RM (M3)–(M8),
one mark per positive link, $l_e,u_e,\omega_e$ its three
array weights and $r_e,D_I$ its two-sided costs. In this
section require RM (M3) and the radius convention uniformly
over Lie directions. Use the notation $\alpha_e=a_e b_e$
and $F_e$ for the gauge force of Tilt. The fixed-array case
is automatic on the interior collar. In particular the
radius uses $\delta_e=\|K_e G^{-1}K_e\|$, and terms involving
$W G^{-1} K_e,K_e G^{-1} W$ with $W^2=\sum_f u_f K_f^2$.
No one-sided inverse bound or spectral count is needed. For
any Borel domain $\mathcal A$ in $\mathcal D_w$ satisfying
these conditions, impose (M8) of Tilt and put
$$
 I_0(U)=\{e:l_e>0,\ U\in\mathcal A_e,\ s r_e\le c_2\alpha_e\}.
$$
Then
$$
 \boxed{\displaystyle
 \int_{\mathcal A} r(U)
 \sum_{e\in I_0(U)}
 \frac{l_e\alpha_e}{1+wD_I}
 \left(\frac{\sqrt\beta}{r_e}\right)^3
 e^{c F_e/r_e}\,dU
             \le C q(z_0+B_2) .}                                   \tag{A3}
$$
Here $c_2>0$ is sufficiently small. In particular (A3) does
not require any opening derivative to be nonzero. This makes
it complementary to RM (M5).

**Proof.** For $t\le c_3/r_e$ let $y=\|Y_t\|$ in RM (M7),
where $c_3>0$ is small. Then
$$
 y\le s+C t\alpha_e\le(c_2+C c_3)\alpha_e/r_e,\qquad
 |\det G_t|\ge c H_2 .
$$
Equation (M4) of Tilt thus holds by the same exterior power
argument. We need an endpoint weight $\tilde b_e$ with
$\sum_e\tilde b_e\le1$ and
$$
          \tilde b_e(U')\ge c\,l_e\alpha_e/(1+yD_I).               \tag{A4}
$$
When $y>0$, use RM (M12). In the initial frame RM (M7)–(M8)
give the rank-two graph term plus $X_t$. At mark $e$ this
graph term between $K_e$ multipliers has norm at least
$c\alpha_e/y$ by the equal paired singular values. The
$X_t$ term costs at most $C\delta_e$, absorbed by smallness of
$y\delta_e/\alpha_e$. Conjugated parallel transport preserves
these bounds up to constants as in RM §4. For the denominator
the weighted sum over $X_t$ costs $C(D_I+t A_e B_e)$ and the
graph contribution costs $C/y$ by the weighted graph bounds of
that section. Here $A_e,B_e$ are RM (M4)'s two-sided terms.
Indeed
$$
 y\, t A_e B_e\le C \alpha_e A_e B_e/r_e^2\le C
$$
since $r_e\ge a_e A_e+b_e B_e$. Thus the same allocation
works even if the Schur column is small relative to $t\alpha_e$.
The stable weights in RM (M3) give (A4).

When $y=0$ the endpoint has precisely one right and one left
quaternionic kernel line by invertibility of $G_t$. In RM
(M12) replace $Z_f$ by
$\|K_f S'\|_{\rm HS}\|K_f T'\|_{\rm HS}$ for the actual endpoint
kernel projections. Define zero weights on other singular strata
and whenever the sum vanishes. For these two lines use the graph
maps $S_t,T_t$ transported to the endpoint. Normalizing each graph
divides by a single positive scalar common to all $f$, by quaternionic
pairing. These scalars cancel in the allocation. The unnormalized
active product is at least $c\alpha_e$, and the sum with endpoint
weights at most $C$ by the bounds on $\|W S_t\|_{\rm HS}$ and
$\|W T_t\|_{\rm HS}$ of RM §4. This proves (A4) also at zero.
Every weight is defined from the endpoint alone.

Since $\max(w^2,y^2)/(1+yD_I)\ge w^2/(1+wD_I)$ for $y\ge0$,
(A4) bounds $\tilde b_e p(U')$ from below by
$c w^2 g(U')H_2(U) l_e\alpha_e/(1+wD_I)$. Use the same
favorable cone and fixed-ball comparison as in Tilt §4 with
radius $c_3/r_e$ and sum the cap one. This proves (A3), with
the radial Haar volume accounting for the third power.

In particular suppose $wD_I\le C_0$ and for some $L\ge1$ the
marks with $l_e>0$, $U\in\mathcal A_e$, $r_e\le L\sqrt\beta$
have $\sum l_e\alpha_e\ge b>0$. If on those same marks
$w\sum l_e r_e\le c_2 b/2$, at least $b/2$ survives in $I_0$,
since $s\le w$. Their event has $\mathcal L_2$ cost at most
$C(1+C_0) L^3 q(z_0+B_2)/b$. This is absorbable for sufficiently
small $q$ by (M13) of Tilt. It pays for thin targets with common
mass even if the first response vanishes, under two-sided
local costs and array stability. It makes no assertion about
where the right line has mass and the left line has none.
The separate estimate of Tilt uses the right-line trace there,
with different inverse and competitor costs.

## 4. Summing all competitors on a stable array

There is a right-line alternative to (A3). We keep the local
radius of Tilt on the selected marks. We can replace the entire
test (M6) of Tilt by **one localized trace**, without a logarithm
in $1/w$. This allows an arbitrarily crowded spectrum away from the
array, with the leakage measured by the actual exponential tails.

Use the three Borel masks $l,u,\omega$ of RM (M3), this time
requiring the two comparisons for the full balls
$t\le\lambda_e$ of Tilt at the selected marks $e$ with $l_e>0$.
Use one mark per positive link. For a prescribed set $I$ take all
three masks equal to its indicator. Another example uses Borel
scores $q_f(U)$ changing by at most $\delta$ along those moves,
simultaneously for all $f$. Take the indicators of scores at
least $h+\delta,h-\delta,h$ respectively. This works for uniformly
Lipschitz functions of finitely many plaquette chords, with
$\delta=C c_*/\sqrt\beta$ for fixed-size loops. The masks need
not agree with the thin targets. Thin targets can be imposed at
the starter only.

Put $W^2=\sum_f u_f K_f^2$. Write $v_i$ for an orthonormal right
singular basis of the hard block $G$ and $x_i>0$ for its heights,
counted with complex multiplicity. Define
$$
 \mathcal T=\sum_i\|W v_i\|^2\min(1,w^2/x_i^2)
                   \le w^2\sum_f u_f\|K_f G^{-1}\|_{\rm HS}^2 .     \tag{A5}
$$
The inverse acts from the hard left space to the hard right space
and is extended by zero. No spectral slot in the density is
replaced by the minimum in (A5). Let $I(U)$ be any Borel selected
set of allowed marks satisfying (M8) of Tilt and the mask
conditions on a Borel domain $\mathcal A\subseteq\mathcal D_w$.
More precisely require $U\in\mathcal A_e$ for these marks, with
the family of events obeying (M8). Then
$$
 \boxed{\displaystyle
 \int_{\mathcal A} r\,\frac{\sum_{e\in I(U)}
       l_e a_e^2(d_e^*)^3 e^{c d_e^* F_e/\sqrt\beta}}
       {1+\mathcal T}\,dU\le C q(z_0+B_2).}                       \tag{A6}
$$

**Proof.** Compute the endpoint allocation on positive index-zero
fields, zero elsewhere, by
$$
 J'_f=\omega_f(U')\sum_{k=0}^{J}4^{-k}X_{f,k},\qquad
                 b'_f=J'_f/(1+\sum_j J'_j).
$$
The sum of allocations is at most one globally. At an endpoint
reached from a selected mark with $l_e>0$, (M5) of Tilt gives
$$
 \sum_f J'_f
 \le C+C\sum_i\|W v_i\|^2\sum_{k:x_i\in I_k^+}4^{-k}
 \le C(1+\mathcal T).
$$
Indeed the squared error sums to $O(1)$ in each bin and the
geometric series is bounded. For height $x>0$, membership in
any widened window requires $x\le 4\cdot2^k w$, including
$k=0$. Thus the inner sum is at most
$(4/3)\min(1,16w^2/x^2)$ even with closed endpoints and ties.
All the actual widened windows are used here. At the producing
bin the numerator $J'_e$ retains at least $c l_e4^{-k}a_e^2$
by the other half of (M5). Now (M4) and
$4^{-k}\max(w^2,y^2)\ge w^2/4$ give (M7) with factor
$c l_e/(1+\mathcal T)$. Integrate over the favorable cone as in
Tilt §4. The denominator on the left of (A6) uses **starter**
data only. At the inverse change of variables the allocation
uses only endpoint data, so the reverse occupancy still costs $q$.
This proves (A6).

For $R_e\le L\sqrt\beta$ on selected marks, use the balance
argument of Tilt §5 with $m=\sum_{I(U)}l_e a_e^2$. On
$\{m\ge b,\ \mathcal T\le T_0,\ F_e\ge H\sqrt\beta
\text{ on selected marks}\}$ within this domain one obtains
(Tilt M12) with $1+T_0$ replacing $1+M$. In particular a
sufficient condition for $T_0=O(1)$ is
$$
 \sum_f u_f\le C/(\beta w^2),\qquad
 \|K_fG^{-1}\|_{\rm HS}\le C\sqrt\beta
                       \quad (u_f>0).                             \tag{A7}
$$
At fixed physical side, for $w=a$ the allowed size is of order $N^2/\beta$.
For $w=a(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$ it is of
order $N^2/[\beta^{5/6}(1+\log\beta)^2]$.
Only the first bound of (A7) on mask size would be insufficient
for this deduction. The clipped trace in (A5) also permits a
bounded number of arbitrarily small hard heights, as regards this
trace alone. They can still enlarge the selected radii $R_e$.
For a single prescribed mark $\mathcal T\le\operatorname{Tr}K_e^2
\le C$ unconditionally. Searching over all individual marks uses
Tilt's global allocation or an actual stable mask, and does not
follow by treating the winning mark as prescribed.

### 4.1. Cold arrays at the first possible concentration scale

Let each upper-mask mark have the curvature bound of
[Localize](Localize.md) (LZ3) at radius $R$.
There is a second sufficient estimate for the trace, with no
lower bound on even the smallest hard height,
$$
                 \mathcal T\le C(w^2+R^{-4})\sum_f u_f .           \tag{A8}
$$
Indeed for $0<x\le1$ the clipping function in (A5) equals
$w^2+\int_w^1 2w^2 t^{-3}\mathbf1_{x\le t}\,dt$. Apply the
local hard cumulative trace bound $C(t^4+R^{-4})$ preceding
(LZ11), using $\operatorname{Tr} K_f^2\le C$ at the top.
For chord $\le A/\sqrt\beta$ throughout the stated balls,
$R=c_A\beta^{1/4}$ works on the common fit. With $O(\beta)$
upper-mask mass the competition cost is bounded. This is the
first size at which (LZ10) can still allow order-one right mass.

Discard selected marks with $l_e=0$, which cost nothing in (A6).
For the others $u_e>0$ by stability at zero displacement.
On such arrays only heights below $\beta^{-1}$ can cause an
unbounded ratio $R_e/\sqrt\beta$ in Tilt for interior marks.
Indeed on either side the squared inverse Hilbert–Schmidt
contribution from heights $\ge\beta^{-1}$ is at most
$C(1+R^{-4}\beta^2)\le C_A\beta$ by the same integral from
$\beta^{-1}$ with multiplier $2t^{-3}$. Thus it suffices to
test the two remaining sums
$$
  \sum_{i:x_i<\beta^{-1}}\frac{\|K_e v_i\|^2}{x_i^2},
       \qquad
  \sum_{i:x_i<\beta^{-1}}\frac{\|K_e v_i^{\,L}\|^2}{x_i^2}
$$
against $C\beta$ at the selected marks, using the corresponding
left vectors $v_i^{\,L}$. These are starter tests, with no claim
that this remaining inverse tail is typically small.
Even when one of these tests fails, (A6) remains a weighted
inequality with the original radius.
