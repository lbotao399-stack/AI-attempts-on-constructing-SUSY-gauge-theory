# The physical representation at a vacuum coordinate

## Graph domains and spectrum

For each point $y$ of [the compressed spectrum](central_slabs.md)
and the word algebra there set
$$
       (A,B)_y=c_{A^*B}(y),\qquad
       \int_X(A,B)_y\,d\nu(y)=\langle A\Omega,B\Omega\rangle .       \tag{1}
$$
The form is positive by compression of $A^*A$ and
positivity of characters. Its null space is a left
ideal by Schwarz applied to $(A,B^*B A)_y$ for null $A$.
Complete the quotient to $\mathcal H_y$ with vacuum
$\Omega_y=[1]_y$ and the left actions on the common
word span. Every identity on the original smooth
space descends. Also
$$
 \|BA v\|\le C\|R^k A v\|\quad(v\in\mathcal D_\infty)
       \quad\Longrightarrow\quad
       \|[BA]_y\|\le C\|[R^k A]_y\|                               \tag{2}
$$
by compression of the positive difference, for integer
$k\ge0$. The same argument applies with graph powers
on the output. All points use the actual constants.

In particular real translations act strongly continuously
by $\|(U(x)-1)v\|\le C|x|\|Rv\|$. The second-order
difference bound $C|x|^2\|R^2v\|$ identifies the actions
of $H,\mathbf P$ with their generators on this span.
For a Schwartz multiplier supported off the closed
forward cone the translation integral is zero on the
original representation. Cut off the integrable tail
and approximate by finite sums from order one to zero
using the first difference bound. By (2) the integral
is zero also on this span, giving the same spectral
inclusion at $y$. The heat agrees with the spectral
function by the identical approximation with the
integrable Fourier density of $e^{-t|E|}$ in energy
$E$, and $R^{-1}$ by integration of the heat with
$e^{-t}dt$. Positive heat leaves the span invariant,
making it a core for every energy power by smoothing
before approximation. Write $H_y,\mathbf P_y$ for
these generators.

Consequently the product bounds, commutators and all
[local field estimates](operators.md) on the span
extend to the common smooth space. Compact tests
approximate Schwartz tests in those bounds. For the
two spinor rows transfer the form identity and (2)
of [the cone proof](full_cone.md). Both candidate
adjoints commute with heat on the span. An adjoint
vector smoothed by heat belongs to both closures,
and its adjoint value is smoothed by the same heat
by testing against the span. Decreasing the smoothing
time proves equality of the adjoints, and the same
proof applies to the Hermitian combinations. The
closed graphs reduce both heat and spatial translations,
so bounded energy cuts give (3) of that proof. The
relations on $D(H_y)$ and all higher estimates persist.
All this concerns the enclosing actions, before any
claim on convergence of local current integrals.

## One simultaneous set of points

The countable word data of [the continuous coordinates](central_slabs.md)
are total in every fibre by the norm estimate on
$c_{(A-B)^*(A-B)}$. For each such word approximate
its original vacuum vector by a sequence of real-time
local vectors with summable squared errors. By (1)
the fibre errors tend to zero almost everywhere. Do
this also with the ordered Euclidean separated slab
vectors in every box of a countable positive open
base, using [their density](central_slabs.md). On
the common conull Borel set all these spans are total.
The local real-time span is a core for every power
by time translation and Fourier uniqueness as in
[the boundary argument](locality.md). The ordered
vectors in the full positive half are cores by heat.

The connected Poincaré group acts on real-time words
by the transformations there. In fact (2) of
[the vacuum projection](invariant_space.md) gives
$c_{A'}=c_A$ after a common motion of the local word
and likewise on every $A^*B$. These transformations
act isometrically with inverse, the group laws and
strong continuity by (2), and agree on translations
with the generators just obtained. The cone and
covariance preserve all energy graph domains. Locality
and covariance pass to these domains from the local
cores. The charge law follows by moving each row
through this polynomial core to the invariant vector,
using the one-field transformation of
[the spinor calculation](boosts.md), then the form
bound. A full turn gives parity.

For the spacelike translation means $T_L$ of
[the projection proof](invariant_space.md), with
their actions understood in each space, one has
$$
 \int_X\|T_L[A]_y-c_A(y)\Omega_y\|^2d\nu(y)
                =\|T_L A\Omega\|^2-\|E A\Omega\|^2\longrightarrow0.
                                                                    \tag{3}
$$
Indeed the mean has vacuum coefficient $c_A(y)$ and
$E A\Omega=c_A\Omega$. Use Riemann sums in (1).
The spectral multipliers tend strongly to the
invariant projection on each fibre. Fatou on integer
$L$ and the countable total set give, simultaneously
almost everywhere,
$$
                         \ker H_y=\mathbb C\Omega_y .
$$
All sets can be taken Borel by countable operations
on continuous pairings. Intersect their translates
under the finite component group.

## Recovery of all Euclidean products

For compact $T$ use $\omega_y(T)=c_{A_\tau(T)}(y)$
after moving into the interval $(0,\tau)$. Extra empty
intervals insert heat against invariants, so neither
the interval nor the shift matters. Spatial translations
drop out. Slab composition and reversal give in a
common width on positive inputs
$$
 \omega_y((\vartheta T)W)
            =\langle[A_\tau(T)]_y,[A_\tau(W)]_y\rangle .
$$
The completion is all of $\mathcal H_y$ on the preceding
set. Between positive margins a single insertion is
the continued real-time field. Indeed with $a,b>2u>0$
as heat lengths, the real-time delta approximation
of radius $\eta$ costs at most
$C\eta\,\min(1,u)^{-N}/u$ after both heats, by (2)
of [the point form](operators.md) and
$\|(U(x)-1)e^{-uH}\|\le C|x|/u$. The same bound applies
after (2) here. Integrate by Riemann sums. For a common
Euclidean rotation of completed products, (1) of
[the projection proof](invariant_space.md) gives
$E[T']=E[T]$ after shifting both into the positive
half. These vectors are the continuous compression
functions applied to $\Omega$. Full support gives
equality everywhere, with the original coordinate
conversion of [the motion law](covariance.md). Thus
separated configurations use the continued fields
by rotating neighbourhoods into ordered times.
At coincidence the original slab, including all
numerical terms, is retained.

For uniform temperedness put $p$ translated compact
boxes of bounded side $b$ into time groups by joining
gaps at most one. Each group fits in a slab of width
$s\le p(b+1)+1$ with margins $1/4$. Split at the
larger gaps and use empty heat. In a single group
choose fixed allowed $\ell$ so large that with
$m=\lceil\ell/s\rceil$ one has $s-\ell/m<1/8$
for all these widths. For fixed small $\delta>0$
take $\ell/a_0>p((b+2\delta)/a_0+2)$. Among the grid
offsets in each spatial direction at most the latter
number are forbidden to leave margin $\delta$ for all
boxes. Use endpoint vectors in small boxes as above.
There are at most $p$ occupied spatial cells in any
time layer and a bounded number of labels per cell.
In (3) of [the repetition proof](slabs.md) use the
same time difference bound also for different spatial
cells at arbitrary displacement, since equal or
neighbouring layers still have the spatial or time
margin. At fixed displacements take the period larger
than twice the whole diameter before this estimate.
The sum at each step of the matching proof increases
by at most the fixed factor $p$. Maximizing over
finitely many $m$ proves an operator bound uniform
in the translates. For separate order $r$ the joint
Fourier sum at $(r+4)p+2$ is absolute. Summing over
translated unit boxes uses the weight
$(1+|x|)^{4p+2}$ on the joint positions $x$. This
gives uniform Schwartz continuity and continuity
of the reading in $y$ by uniform approximation.

This construction uses the [continuous fibre argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/phase.md)
with the connected singlets kept in one frame throughout.
A change of that frame can send $y$ to a different
point. No unbroken internal symmetry at a point is
assumed.
