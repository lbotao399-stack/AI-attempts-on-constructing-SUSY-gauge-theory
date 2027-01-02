# A local prescription on every finite list

OpenAI Codex, 2027-01-01. Use [jetmaps](jetmaps.md) for the
full SU(3) spaces, [the varying-order product argument](../../research/overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
and [the distinguished estimate §§2–3](../../research/overlap_adjoint_20261205/overlap_order_marks_dec26.md).
Here we construct extensions at the cutoffs and give the estimates
to be used in both limits. The scheme includes a further scalar
choice to recover translations.

## 1. Units and recursion

Keep a fixed set of physical units from common §1. For each
nonidentity field of weight $w$ put $r_w=\min\{s:J_s\ge\lceil w\rceil\}$.
At $r=r_w$ the conversion per physical volume of its radial
component with $n$ curvatures and $k$ spinors is
\[
                     a_r^{-w} t_r^n h_r^k .
\]
This follows by undoing the factors on the stencil of jets §2
and assigning one power of inverse spacing to each derivative.
Expand all commutators first. Keep all numerical and coupling
coefficients, in particular use $g_*=\sqrt{6/x_*}$ in the current
$a_r^{-7/2} t_r h_r/g_*$. The expression at the microscopic end
can equivalently be put in the units of columns §3 with the
actual $g_0=\sqrt{6/(\beta_N-6\kappa)}$. An identity is an
ordinary numerical insertion.

For a nonempty set $I$ with dimensions $\Delta_i$ put
\[
 w_I=4+\sum_{i\in I}(\Delta_i-4),\qquad
 r_I=\min\{s:J_s\ge\max(|I|,5,4+\lceil
                  \sum_{i\in I}(\Delta_i-4)_+\rceil)\}.
\]
For singletons use $r_{\Delta_i}$. Subsets have no later
reference. For estimates on groups of size at most $p$ and
dimension at most $\Delta$ take $D=\max(5,4+\lceil p(\Delta-4)_+\rceil)$
and the norm of jetmaps §1 with $D+1$ derivatives at each
argument. Test a subset first through its own required orders
then restrict to the smaller unit ball. This does not change
the maps.

Take $T=N$ or a retained start $t<N$ above all references.
All coefficients are taken at fixed unmarked parameters on
the integral of common §4. Use the label order of profiles §1,
square-zero sources with the parity of their fields and the
single sign $(-1)^{b(b-1)/2}$ on conversion for $b$ odd labels.
Let $\mathcal T_s$ denote the sum over children of the marked
linear map after scalar extraction. Let $\mathcal N_s$ be the
nonlinear part on the same ordered connected lists. Use
$\mathcal U_s,\mathcal V_s$ for the respective new scalar
increments. For a singleton with physical vector $v$ in
$(w,0)$ expressed in the reading units above, define
\[
              G_s^o=a_r^4\mathcal D_s^o \mathcal L_{s,r}v
                            \quad(s\ge r).
\]
The ordered inverse returns it by $\mathcal T_s$ at the parent,
since $L^{-4}$ cancels the child count.

For $|I|\ge2$ construct all proper subsets first. At $s\ge r_I$
use top $\bar w=w_I$, omitting the coefficient operations on an
empty space. Start downward at $Q_T=0$. With the indicated
parent and child frames take
\[
 \begin{split}
 A_s&=\mathcal T_s Q_{s+1}+[\mathcal N_s(G_{s+1})]_I,\quad
 z_s=(\mathcal P\mathcal D_s)^{-1}\mathcal P A_s,\quad
 Q_s=A_s-\mathcal D_s z_s,\\
 v_{r_I}&=0,\qquad v_{s+1}^u=L^{-4}\mathcal M_s^{-1}(v_s^o-z_s^o),
 \qquad G_s(I)=Q_s+\mathcal D_s v_s .                              \tag{1}
 \end{split}
\]
Below the reference iterate the full
$\mathcal T_s G_{s+1}(I)+[\mathcal N_s(G_{s+1})]_I$, also for
a singleton. This is exact above the reference too. Indeed
the lifted children return $\mathcal D_s(v_s-z_s)$ by jetmaps
(4). The bare counterterm for $I$ is precisely $\mathcal D_T v_T$.
Its arguments coincide and it carries at most $w_I-w$ profile
derivatives on a stencil of weight $w$. All types are allowed
in the relevant character. For example two weight-three pairs
of charge two have $w_I=2$, below the pair threshold, while
two higher charged insertions can return the charge $-2$
channel. No new mass reflection is imposed.

The coefficients of these starting stencils are identical
in their respective root frames. Indeed translation of the
parent translates the full set of preimages at all finer
levels. The lower products transform by induction and the
relative Taylor monomials agree. At a seam the signed test
and the reading acquire the same sign. This proves covariance
of $Q_s,z_s$ by descent from zero, and of $v_s$ by ascent
from zero. Scalar placements are treated separately below.

## 2. Bounds through arbitrary but fixed degree

Write $m_s=M_{0,s}$ in this note. For each $0<\epsilon\le1/10$,
uniformly in the starting level, period and root,
\[
 |G_s(I)|+|Q_s|+|z_s|+|v_s|+|W_s(I)|
           \le C_{\epsilon,I} m_s^{w_I-4+\epsilon},               \tag{2}
\]
where $W_s=\mathcal U_s G_{s+1}+\mathcal V_s(G_{s+1})$ and
only defined terms are included. Changes from $N$ to $t$ for
$s<t$ satisfy this with a further $\omega_s=M_{s,t-1}^{-1/20}$.

The absolute multilinear cost from $q\ge2$ disjoint incident
parts, including the scalar, is at most
$p_s^{q-1}\prod_l|G_{s+1}(I_l)|$ with the polynomials of
orderstep §1. Apply the product bound of jetmaps §1 and
convert to hits at cost $C(1+b_{s+1})^4(1+n)^4$ for cover $n$.
Use the two tree sums of profiles §3 with each nonzero input
of cost $d_l$ scaled by $c'_j/[q d_l(1+b_{s+1}+S_{y_{s+1}})^{C'_j}]$.
Take both geometric ratios below $1/2$ including restoration.
Undo the scaling with $q^q/q!\le e^q$ from the exponential
divisor. At a fixed list size count partitions with its finite
constant. In the evaluated sum over arbitrary numbers of
separated groups keep the divisor and use the geometric bound.
The bare multiplicity estimate of jets §2 was made before
relaxing any disjointness, including for zero-slot stencils.

Any fixed product of these local factors, including fixed
powers of $L_{s+1}$, costs $C_\eta m_s^\eta$ for every
$\eta>0$ by orderstep (1) and orders §4. Use this only
on forcing and endpoints. For a singleton use jetmaps (5)
with $\epsilon/2$ and the endpoint estimate there. For a
larger list take $\epsilon/(8p)$ on proper subsets. The
sum of their exponents before losses is
$\sum_l(w_{I_l}-4)=w_I-4$, so the forcing costs
$C_{\epsilon,I}m_s^{w_I-4+\epsilon/4}$, including the
local factors and the one-step scale change. Telescope one
factor for the difference, absorbing also
$\omega_{s+1}/\omega_s=L^{1/20}$. At $s=t-1$ use separate bounds.

For $Q$ the homogeneous term after either projection costs
$C_j L^{4-\max(w_I+1,w_0)}$ by jetmaps (1) and the child count.
In units $m_s^{w_I-4+\epsilon/2}$ require
$C_j L^{-1+1/10+1/20}\le1/4$, including the difference loss.
The change of the output projection costs $C_j\omega_s$
times the unchanged input, controlled first with $\epsilon/4$
instead of $\epsilon/2$ to absorb local factors. This proves
both downward bounds with $\epsilon/2$ by a geometric sum.
On the ancestor chain
$v_s=-\sum_{r_I\le i<s}\mathcal L_{s,i} z_i$.
Using jetmaps (5) with $\epsilon/4$ gives the sum
$\sum_{i<s} M_{i,s}^{-\epsilon/4}\le1/(3^{\epsilon/4}-1)$
in the same units. The difference has $\omega_i\le\omega_s$
on a changed $z_i$ and $\omega_s$ on a changed ordered inverse.
The endpoint lift and its difference use the remaining allowance.
Apply the result for $G$ with smaller exponent to the full
scalar increment and the same product estimate. The earlier
steps below each reference are finite and use the actual
orders of those steps. This proves (2).

## 3. Scalar subtraction

For one label subtract every $W_s$ in full. They act only
at original argument sites with their prescribed derivatives.
Odd lists have zero scalar. For even $|I|\ge2$ with integer
$w_I\ge0$ take $W_s^{\rm loc}(\Phi)=W_s(\mathsf T_{w_I,z}\Phi)$
on the short lift, the total Taylor polynomial with all arguments
at the root's central site $z$. Use the geometric lift criterion
of collisions §2 on the full recorded support. On failed lifts
or for $w_I<0$ take zero. Even total parity makes a common
sheet change harmless. On unit $C^{D+1}$ tests in a fixed box
$B$ the remainder on a lifted entry costs at most
$C_I(1+n)^{w_I+1}\rho_s^{w_I+1}$ by Taylor through total
order $w_I$, using the weights directly on higher derivatives.
On a failed lift $(1+n)\rho_s$ has a positive lower bound,
giving the same estimate. There are at most
$C_B a_s^{-4}(1+n)^4$ contributing roots. Use spare cover for
these polynomials. For $\epsilon=1/20$ in (2) the summed
remainder per step costs at most
\[
 C_{I,B}m_s^{-19/20}b_s^{2(w_I+1)}\le C'_{I,B}m_s^{-9/10}
\]
when $w_I\ge0$. Otherwise $w_I+1/20\le-19/20$ suffices.
Over the common levels use the same lifts for the difference,
giving $\omega_s=m_s^{1/20}\omega_0$. The sum of these
differences and the omitted tail $s\ge t$ is therefore
$\le C_{I,B}m_{t-1}^{-1/20}$.

At $T$ take the coefficient of the exponential of the initial
arrays summed over sites minus all these scalar subtractions.
Keep the full common source algebra of occupied §1. The
coefficient of a sublist is independent of spectators by (1).
Every partition of the labels contributes with its graded
sign. The empty coefficient stays one after the single vacuum
division. Every multi-label counterterm vanishes when the
closed supports have empty intersection, since at each common
position one factor and all its derivatives vanish. Thus the
finite ordered products factor across separated groups as
operators in the shared integral.

## 4. Separated groups and localization

Suppose the closed supports of distinct groups have separation
at least $2\delta>0$. On a sublist meeting $m\ge2$ groups
every diagonal profile lift vanishes under evaluation. Thus
the evaluated recursion is just the full downward one with
zero initial joint term. It agrees even if only the individual
group references are used. For a fixed list this gives
\[
   |G_s(I)|+|W_s(I)|\le C e^{-c(m-1) m_s^{19/20}}
\]
with an additional $\omega_s$ on the common-level difference.
Indeed the lifted ancestors of a contributing entry contain
a point from each group. A traversal through their cover
costs at most $C n b_s a_s$ in physical length, and for
large $s$ needs at least $2\delta(m-1)$. Spend two units
of output exponent to pay the linear factor $\le C_j L$,
the product forcing on proper subsets by (2), and the
difference cost $L^{1/20}$. The remaining exponential gives
the assertion by induction downwards, from separate bounds
at $t-1$ for the difference. Constants here may depend on
the list.

For a measured start include all gauge and spin instructions,
the raw trees and the dependence range of repair §1 in the
finite widths before delay. One step adds at most $b_{l-1}$
child sites after dilation of its reads. Integrate unused
normalized choices. The full radius pulled back from $t$ is
at most
\[
     C_I b_t a_t+\sum_{l>t} b_{l-1}a_l\le (C_I+1)b_t a_t
\]
by $b_{l+1}\le2b_l$, $L_l\ge3$. Joint dependence on shared
arguments remains. On a fixed period the operator before
compensation costs at most $C(V_t m_t^C)^C\le e^{C' V_t}$.
Indeed the local Taylor polynomials cost only powers of cover
and each scalar step costs $C V_s m_s^C$ before subtraction.
The retained stencils have their good tests, unit-norm raw
letters and bounded clover coefficients. A nilpotent word of
fixed degree has boundedly many factors. These estimates will
be used before passing to reflected half spaces.
