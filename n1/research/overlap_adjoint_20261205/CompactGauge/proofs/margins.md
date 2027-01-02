# Power bounds in a thin time interval

## Separate simple fields

Use the open frame and the normalization of
[the completed space](full_cone.md). First restrict
to separated singleton labels in the simple product,
before adjoining central fields. Include derivatives
of total order allowed by the top $\Delta$ and the
identity separately. Put
$$
 w=(\Delta-4)_+,\quad D=\max(5,4+\lceil w\rceil),
 \quad j_0=D+1+\lceil\Delta\rceil,\qquad K=3(w+11).
$$
For $n$ singleton tests with supports at mutual
periodic distance $\ge\delta$, $0<\delta\le1$,
on the selected side $D_0$, the cutoff-limit
absolute bound in the sector reference units is
$$
 e^{C D_0^4}
      \prod_{\substack{i\\\mathrm{positions}}}
            C\delta^{-K}|V_i|\|f_i\|_{C^{j_0}} .                   \tag{1}
$$
Here $V_i$ is the finite single-field vector.
Use this for the cells of fixed bounded size below.
The constant is independent of $n,\delta,D_0$.
The only numerical corrections needed before
this estimate are the original singleton removals.

We give the [separation dependence](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/energy.md).
Start with unit test costs and let $l_0$ be the
first level with $H_{l_0}\ge C_1\delta^{-2}$,
above the needed singleton references. Increasing
$C_1$ once suffices. Since $L_{l+1},b_l,p_l\le
C_\eta H_l^\eta$ for every $\eta>0$ by the delays,
$H_{l_0}\le C_2\delta^{-3}$. For $l\ge l_0$ use
radii $r_l=r_* H_l^{-w-1/10}$. A singleton costs
at most $C r_* H_l^{-1/20}$ in the evaluated
rooted sums by [the field bound](collisions.md)
with loss $1/40$. Use also [the winding
estimate](sectors.md) on each cover. Every
candidate at cover $b$ has a support point
within $C(1+b)b_l a_l$ of the root. Packing
these separated points costs $C(1+b)^4$,
paid with one spare unit. An entry on $k\ge2$
labels costs at least $c(k-1)H_l^{9/20}$ in
cover by the tour of the [filled array proof](tiled_jets.md),
since $\delta\ge(C_1/H_l)^{1/2}$ and
$b_l\le C H_l^{1/20}$. There is no starting
diagonal across these supports. In (2) there
one can replace $19/20$ by $9/20$. Indeed
$$
 2(w+1/10)\log H_{l+1}+
 \log(8(1+C_j L_{l+1})(1+p_l))
                       \le c H_l^{9/20}
$$
by the choice of $C_1$. The radius restoration
is paid even on an emitted number since
$k\le2(k-1)$. Summing the labels inside the
rooted supremum before the tree bound therefore
gives $C r_* e^{-c' H_l^{9/20}}$ on all
nonsingletons together, for small $r_*$.

Below $l_0$ use $r=H_{l_0}^{-10} r_{l_0}$.
The total nonempty cost $u_l$ per root starts
at most $C r_* H_{l_0}^{-10}$ there. At
$L=L_{l+1},j=J_{l+1}$ it obeys
$$
 u_l\le C_j L u_{l+1}+
  \sum_{\substack{k\ge2\\\mathrm{incident\ parts}}}
                   p_l^{k-1}u_{l+1}^k\le L^2 u_{l+1}.
$$
This uses $L^4$ children and weight three for
a nonempty simple entry before any additional
zero. The same bound includes the scalar emission.
Use $p_l\le C H_{l_0}$ so that $p_l u_{l+1}\le1/4$
closes by $u_l\le C r_* H_{l_0}^{-8}$ and
the ratio choices. Finitely many early constants
are allowed by decreasing $r_*$. The remaining
summed scalar price after singleton removal is
bounded by
$$
 C D_0^4 a_0^{-4}\left(
   \sum_{\substack{l\ge l_0\\\mathrm{levels}}}H_l^4 e^{-c'H_l^{9/20}}
   + H_{l_0}^{-8}
          \sum_{\substack{l<l_0\\\mathrm{levels}}}H_l^4\right)
                                                  \le C' D_0^4 .
$$
The other exponential, packing and vacuum bounds
are those of the filled estimate. Recover all
labels at price $r^{-n}$ with $r^{-1}\le C\delta^{-K}$.
All comparisons were at fixed side and list first.
This proves (1).

## The operator estimate on the separate spaces

Take the closed spans in the frame space of
separated pure simple lists and of separated pure
central lists, each including $\Omega$. They
reduce heat and spatial shifts by symmetry and
the adjoints. A pure slab insertion from its own
family, on a single field, preserves the respective
space by the gap. The current paragraph uses
only these restrictions. Take cell side $1/2$,
permitted since $n_0/2$ is integral, there are
$2D_0$ cells per axis, and only physical positions
are observed. Equivalently use any fixed allowed
larger cell side, subdividing its time into a
multiple of the number of intervals below. For
$\epsilon=1/(2m)$, $m$ a positive integer, take
$f$ supported in the middle half of $(0,\epsilon)$
with spatial projection in a cube of side $1/8$.
Then the single insertion of [the slab calculation](slabs.md)
satisfies
$$
 \|A_\epsilon(V;f)\|\le C\epsilon^{-K}|V|\|f\|_{C^{j_0}}             \tag{2}
$$
on the simple space. In fact repeat its (2) with
$n$ a multiple of $m$. The time offset can be
taken below $\epsilon/8$ and the spatial margin
at least $1/16$. The interior type contains only
separated insertions. Use (1) with $\delta=\epsilon/8$
on the array filled with that type. The volume
root leaves a constant per occupied cell and
the displayed cost per label. Singleton centering
and the translation correction cost a constant
per label by [the scalar identity](translations.md)
on its fixed cube. For the exterior endpoint cells
use their own constants by the type martingales.
They may depend on $\epsilon$ as they disappear
when $n$ increases. This proves (2).

For the central space a direct Wick estimate gives
(2) with, for example,
$K=(1+\lceil\Delta\rceil)(4+2\lceil\Delta\rceil)$.
Use separated compact products at the two endpoints
of the moment test. Every central generator is an
ordinary Wick polynomial on separated supports by
[the central comparison](factors.md). Same-vertex
edges are absent. At separation $h$ an edge with
$j$ derivatives costs $C_j h^{-3-j}$ or $C_j h^{-4-j}$.
Between interior labels at interval distance
$k\ge1$ the cost is at most
$C\epsilon^{-4-2\lceil\Delta\rceil}k^{-3}$, by
their time margins. Each label has at most
$1+\lceil\Delta\rceil$ legs. Sum matchings with
endpoint legs first, as in (3) of the slab
proof, using their own endpoint margins and
orders. At fixed $\epsilon$ their costs are
independent of $n$, by the convergent time sum.
Every remaining leg costs at most
$C\epsilon^{-4-2\lceil\Delta\rceil}$ when its
partner is summed. Integration costs bounded
volume per test. This proves (2) on the dense
separated products, hence on their closure.
A fixed spatial partition extends both estimates
to arbitrary compact spatial supports at cost
the sum of the indicated norms over translated
unit cubes.

## A point between arbitrary heat factors

On each of the two spaces put
$B(f)=e^{-\epsilon H}A_\epsilon(V;f)e^{-\epsilon H}$.
Translation of the insertion by small time $s$
changes the two exterior heats to lengths
$\epsilon+s,\epsilon-s$. Spatial translation by
$y$ acts by conjugation with $e^{-iy\cdot\mathbf P}$.
Consequently a derivative on the **test** under
$B$ acts by the commutator with $H$ or $iP_j$.
The cone gives operator norm differentiation
with both heat margins and cost
$C_\alpha\epsilon^{-|\alpha|}$ times (2) on the
undifferentiated test.

At $(\epsilon/2,0)$ take in each coordinate
a smooth cutoff $\eta$ of width $\epsilon/16$
equal to one on its middle half, with scaled
derivative bounds. For $t$ in the middle quarter,
$J=j_0+3$, write
$$
 \begin{aligned}
 k_t(u)&=(u-t)_+^{J-1}/(J-1)!,\\
 \delta_t&=\partial_u^J(\eta k_t)-
       \sum_{\substack{1\le l\le J\\\mathrm{product\ rule}}}
                 \binom Jl\eta^{(l)} k_t^{(J-l)} .
 \end{aligned}
$$
The first inner test is $C^{j_0+1}$ with scaled
norm at most $C\epsilon^{J-1}$, the remaining
sum is smooth with scaled norm $C\epsilon^{-1}$.
Each actual derivative costs one extra inverse
length. Take the tensor product in four coordinates,
using the commutator bounds for the exterior
derivatives. The result is a continuous operator
density of norm at most $C\epsilon^{-N}|V|$
with $N=\lceil K\rceil+4+j_0$, since the original
$j_0$ is a total order. Integrating against a
smooth test reproduces $B(f)$ by this product
identity and Fubini, first with smooth approximants
to the truncated powers. Increasing $J$ gives
all fixed derivatives by the same argument and
uniqueness of continuous densities.

Write the centre density as
$e^{-3\epsilon H/2}\Phi_V e^{-3\epsilon H/2}$
on the range of this heat operator. It defines
a form there by injectivity. For two widths,
add the difference of the heat margins to the
smaller one on both sides. On compact positive
classes translation of the single insertion in
the same gap gives equality of the tested
densities by continuity. Density gives equality
of the bounded operators. Thus the forms agree
on the smaller range. Adding arbitrary excess
heat and using that successive widths have
ratios at most two gives
$$
 \|e^{-uH}\Phi_V e^{-vH}\|\le
             C|V|\min(1,u,v)^{-N},\qquad u,v>0 .                  \tag{3}
$$
This form inserts the original field at a point
of any strict slab gap, with its translated
spatial action. The reflected label gives its
form adjoint. The identity acts as the constant.
