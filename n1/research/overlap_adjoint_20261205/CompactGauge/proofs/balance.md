# The sign of the two-current flux

## Limits used in the sign test

Work with the intermediate units of [the two actions](line.md).
Use either a single A reference or the sum of the
currents on a component orbit in the physical law.
Take four-space limits with bounded A deficits,
allowing varying displacements in a compact real
interval. For the reference allow also arbitrary
added initial stretches. The cutoff limit is taken
at each fixed side first. Write $J,\bar J$ for the
current and its mirror, summing before reflection
in the orbit case. Write $m$ for the coefficient
of $t^\mu$ in the inward mean on one $J_\mu$ as
in [the periodic comparison](periodic.md). Set
$e=-m$. In the orbit case this is the energy
of the **sum**, with no division by orbit size.
The tensor form follows from signed symmetry of
the full sum, and the coefficient is real by the
reflected order and the equality of the two orders.

We specify the uniformity needed if the boxes use
different subsequences. The absolute bounds on
separated low fields in [the radius proof](all_scales.md)
give countable compactness at fixed lower reference,
with the ten-derivative bound per position there.
On this family the scaled error at $a_q$ for each
of the first six separated inputs tends to zero
uniformly for the A reading. For the physical sum
use the unshifted schedule, first passing to the
period limit at fixed $q$ on bounded-deficit
sequences. The local algebra and its representatives
are obtained on A at each side. They hold with the
same coefficients and numbers in the unnormalized
returns by [the incident identities](reduction.md).
In particular foreign tensor shells have zero
action on a current from another copy, by testing
on the product reference. We may use the sum of
partial stress tensors on this orbit alone when
differentiating its currents.

Here are the quantitative bounds on the choices
of representatives. Take the detecting systems
of [the rank calculation](rank.md) through four
and $9/2$. The free complement can be detected
by a finite number of **two**-field tests. Indeed
the free half Gram detects each nonzero class,
and the finite-dimensional intersection of its
kernels is attained on a finite subfamily.
At any fixed side equality of the two ranks was
proved by [the equation projection](equations.md)
and the interior comparison after the extra stretch.
The uniform two-field estimate thus gives an inverse
bounded on a fixed complement for all sufficiently
large $q$, uniformly on bounded deficits. Any
accumulation of unit null vectors in scaled
coordinates is a free null vector by these same
tests. This also gives uniformly bounded projection
onto the complement along the null plane.
Center the representatives by their A means.
For centered even tensors the corresponding
estimates hold by expanding the subtraction on
each sublist. The bound on a single scalar correction
uses its own translate in (3) there.

Test the divergence and the mixed mass bracket
as in [the current determination](line.md).
In scaled coordinates a unit conserved direction
therefore tends to the $S$ line. The two nested
annuli on one scaled mass and its detector, divided
by the squared scaled size of the current, give
$8l$ times its derivative up to a uniformly
vanishing error. Here one can take the mass **sum**
as it is an eigenline for every change of level.
The actual mixed coefficient on this mass is one.
It follows that the normalized scaled currents are
bounded above and away from zero. Solve next on
the two-field detecting systems with one extra
annulus for the mixed coefficients. The antisymmetric
improvements are removed using the two independent
scaled curls of [the tensor proof](multiplet.md),
so the symmetric class too has bounded scaled
coordinates. At one sufficiently large **fixed**
$q$ change back to the reference by the finite
products with bounded inverse. This supplies bounded
representatives there, up to centering. Pass to
a subsequence of them, their annular means,
their coefficients, and their separated products.
At every later $q$ one may still use their bounded
scaled representatives for separated testing since
the differences from the chosen reference lifts
are centered nulls. No limit for all the high
order completions of an infinite stretch is used.

For the unshifted physical family a centered
representative here has the same A subtraction,
which may differ from its physical mean. The
transfer just proved uses the centered null with
that same subtraction. Thus its separated test
bounds follow also for the projected law, by the
sector version of [the small-box proof](short.md).
Equations on a current, including the derivative
action with further exterior tensor shells, have
no possible numerical correction by parity.
The limit has inversion, translation, half positivity
and separated conservation. On scaled profiles at
$a_{q+1}<r\le a_q$ any fixed number of these fields
of weights $w=7/2,4$ has the bound
$$
     C P_q^C\prod_{\substack{j\\\mathrm{positions}}}
           r^{4-w_j}\|f_j\|_{C^{10}},
                                                                    \tag{1}
$$
for fixed disjoint support charts in $r$ units.
Indeed restore the factors $a_q^{4-w}$, with
$L_{q+1}^C$ and the changes to flat units absorbed
in $P_q^C$. Only the estimate on the single classes
used a comparison to the free law. The bound on
arbitrarily many annuli uses only the first assertion
of [the radius proof](all_scales.md).

## Pointwise bounds away from the diagonal

For a difference $z=x-y$ let
$G_{\nu\mu;\alpha\dot\beta}(z)$ denote the
ordered kernel $\omega(\bar J_{\nu\dot\beta}(x)
J_{\mu\alpha}(y))$. Use the [spatial sign argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/sign.md)
with (1). Localize both positions in disjoint
balls at distance comparable to the smaller of
one and $|z|$, with smooth cutoffs equal to
one on inner balls. Denote that smaller quantity
by $r$. Take Fourier coefficients on the scaled
chart. At maximum frequency $P$ use $k$ integrations
by parts on its realizing coordinate. On the field
every derivative is represented by a stress shell,
using $k$ successively larger disjoint annuli before
reaching the other support. The derivative conversion
$r$ cancels the plateau gradient $1/r$. Derivatives
on either chart cutoff cost constants depending
on $k$. There remain just two oscillatory profiles.
Including the inverse two-position Jacobian, (1)
gives
$$
 C_k r^{-7}P_q^{C_k}(1+P)^{20-k}
$$
for small $r$. At fixed lower distance use the
uniform translated test bounds with fixed radii.
Summing on the eight-dimensional frequency lattice
with $k>28+l$ proves smoothness at separation and
$$
             |\partial^l G(z)|
               \le C_{l,\epsilon}\min(1,|z|)^{-7-l-\epsilon}.       \tag{2}
$$
The allowance $\epsilon>0$ absorbs any fixed power
of $P_q$ since $\log P_q=o(\log H_q)$. In particular
no equal-time evaluation at coincidence is required.

## Balancing the spatial integral

Contract $G_{\nu4}$ with the two-spin matrix
$(C\gamma_4)_{+\,-}$ in the fixed orthonormal
spin frames, writing $g_\nu$ for the result.
The reflection of $J_4$ is minus this matrix
on the opposite current. This follows for $S,T$
from $\overline{\gamma_j}C\gamma_4
=\epsilon_j C\gamma_4\gamma_j$ and the same
axis signs on the curvature. Inversion gives
$g_\nu(-z)=-g_\nu(z)$ since the vector signs
cancel and the chiralities are opposite.
Since $t^4=(C\gamma_4)_{+\,-}$, with squared
matrix norm two, the outward flux on any enclosing
surface is $-2m=2e$. Smooth the indicator of the
enclosed domain and use (2) to recover that surface
integral from the inward plateau.

Take real compact smooth $\phi$ in the spatial
unit ball with $\int\phi^2=1$, and
$\chi_R(\mathbf z)=(\phi*\phi(-\,\cdot))(\mathbf z/R)$,
$R\ge1$. For time $t>0$ put
$$
 A_R(t)=\int\chi_R(\mathbf z)g_4(t,\mathbf z)\,d^3\mathbf z .
$$
These are the two reflected squared norms summed
on the positive spin block with spatial test
$R^{-3/2}\phi(\cdot/R)$ at $t/2$. Inversion
cancels the minus sign of the vector reflection.
Approximate the time by smooth tests using (2).
Thus $A_R\ge0$ and
$A_R((s+t)/2)^2\le A_R(s)A_R(t)$ by the two
unequal-time vectors. At fixed $R$ it is bounded
for $t\ge1$ by (2). Iterating on equally spaced
times rules out any strict increase, including
from zero. Hence $A_R'\le0$.

Put $h(t)=\int\mathbf g(t,\mathbf z)\cdot
\nabla\chi_R(\mathbf z)\,d^3\mathbf z$ and use
$h_f$ for its restriction to $|\mathbf z|>1$.
Then $h$ is even and $h(t)=A_R'(t)$ for $t>0$
by conservation. Remove $|s|\le1,|\mathbf z|\le1$
from the slab between $\pm t$, $t>1$. The divergence
theorem for $\chi_R g$ gives
$$
 2 A_R(t)-2e=2\int_0^1 h_f(s)\,ds
                +2\int_1^t h(s)\,ds+O(R^{-2}).
$$
Indeed on the cylinder $\chi_R=1+O(R^{-2})$.
Using $|\nabla\chi_R|\le C|\mathbf z|/R^2$
and (2) on the omitted spatial ball gives
$h_f(s)\le C_\epsilon R^{-2}s^{-3-\epsilon}$
for $0<s\le1$, by $h(s)\le0$. On the exterior
$h_f$ is smooth even at zero and
$|h_f''|\le C R^2$ by (2) and the integral of
the absolute gradient. Bound the interval
$[0,s_1]$ by its value at $s_1$ plus $C R^2s_1^2$
and integrate the earlier upper bound on
$[s_1,1]$. With $s_1=R^{-4/5}$ the two expenses
are $C_\epsilon R^{-2}s_1^{-2-\epsilon}$
and $C R^2s_1^3$. This proves
$$
       0\le A_R(t)\le e+C_\epsilon R^{-2/5+\epsilon}
                     \quad(t\ge1),\qquad e\ge0 .                   \tag{3}
$$

Consequently on a fixed bounded-deficit set the
negative parts of the finite-side energies go to
zero uniformly as $i\to\infty$. Otherwise select
a violating sequence and apply the compactness of
the first section. Its fixed annular means converge
to precisely the flux just measured. This conclusion
uses half positivity only for the reference or for
the complete projected sum.
