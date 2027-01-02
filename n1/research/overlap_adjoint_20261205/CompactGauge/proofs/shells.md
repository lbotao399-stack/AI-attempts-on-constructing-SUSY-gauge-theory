# Central legs inside an interacting insertion

## Smooth fields made on the same lattice

Write $K$ for either of the two continuum kernels in
[the central calculation](free.md), including the tensor
indices and the positive-exponent spin sign. First work
on the surviving central summand at fixed $D_0$.
The curvature is periodic with harmonic component zero,
the spin is antiperiodic in all directions. In particular

$$
 -\partial^2 G_{\rm per}=\delta-D_0^{-4},\qquad
 -\partial^2 G_{\rm AP}=\delta_{\rm AP}.
$$

Here $G$ is the scalar inverse of the indicated
positive Laplacian, omitting the constant in the first
case. Use its two exterior derivatives, one at each
end, for the exact two-form projector, and
$\gamma\cdot\partial G_{\rm AP}\,C^{-1}$ for the spin.
Thus every component of $K$ is harmonic away from zero.
This includes the zero-mode correction because the
derivatives remove a constant. The two end exterior
derivatives give closed two-forms in both arguments.

Take a fixed smooth real radial function $\phi$ on
four-space with integral one, supported in $|x|<1/16$.
At level $l$ convolve each end with
$\phi_l(x)=a_l^{-4}\phi(x/a_l)$, continuing the
corresponding sections across the seams. Denote this
covariance by $K^{[l]}$. For the two starts
$T=N,t$ use the **same** smoothing level $t$ with
$t$ the moving stop in [the variation bound](variation.md).
In formulas at $l>t$ set $K^{[l]}=K^{[t]}$.
For a central leg use its actual dimension $d$, equal
to $2$ on curvature and $3/2$ on spin. With
$E_l=K^{[l+1]}-K^{[l]}$ one has, for every fixed $j$,

$$
\begin{aligned}
 \operatorname{supp} E_l &\subset\{|x|\le a_l/8\},&
 \int E_l(x)\,d^4 x&=0,\\
 |\partial^j K^{[l]}(x)|&\le C_j a_l^{-2d-j},&
 |\partial^j E_l(x)|&\le C_j a_{l+1}^{-2d-j}.                       \tag{1}
\end{aligned}
$$

Integrate the difference in its local lift. The support
claim follows twice from harmonic mean value. Near
zero the fundamental solution $1/(4\pi^2 |x|^2)$ and
the torus potential differ by a smooth solution with
constant Laplacian. Its first or second indicated
derivative is harmonic. Thus the difference is exactly
the same as on four-space there. The difference of the
two smoothed fundamental solutions has compact support
by the same mean value property. Its derivatives have
zero integral, proving the second assertion even on
the spin cut. The uniform bounds follow by rescaling
the singular part. Equivalently sum the mode bounds
of [the central rows](free.md) with both rapidly
decreasing multipliers. In the far region use the
same bound or the fixed-box bound away from images.
For the latter, scaling from side one gives the bounds
$C_j\,\operatorname{dist}(x,0)^{-2d-j}$ in the periodic
distance uniformly on increasing sides.

At the original cutoff replace a leg at $x$ by the
physical lattice field paired with $\phi_t(x-\cdot)$.
For spin use $a_N^4$ per site. For each component of
the two-form use a box of height one on its two oriented
cell intervals and a linear hat of height one on each
transverse vertex, the tensor product centered at the
face center. Integrate the bump against this product,
of integral $a_N^4$. This is the cubical Whitney
interpolation of the corrected logarithm divided by
$g_0 a_N^2$. It respects Bianchi exactly. Differentiating
a transverse linear interpolant gives the difference
of its two vertex values divided by $a_N$ on the
corresponding interval. Alternating in the three axes
gives the closed cube sum divided by $g_0 a_N^3$.
There is no jump derivative in a transverse direction.
Convolution preserves this calculation also for
periodic images. Use the parallel component frame
on the stencil and the actual spin transition.
Derivatives act on the bump. Use the physical spin normalization
of [the central rows](free.md), or the centered contact
conversion there. At a rank defect keep the unnormalized
polynomial, including the omitted spin origins. These
are insertions in the original measure. The continuum
$K^{[t]}$ supplies numerical Wick coefficients and an
estimate of their contractions. It changes no action.

Here is a quantitative justification. On surviving
sectors the two smooth covariance kernels on the actual
Gaussian comparison differ from $K^{[t]}$, through any
fixed orders at both ends, by at most

$$
                C_{D_0,j} a_N^{1/4}(1+H_t)^{C_j}.                   \tag{2}
$$

For example restrict to $|p|\le a_N^{-1/4}$.
The centered differences in the curl are
$2i\sin(a_N p_\mu/2)/a_N$, with error bounded by
$C a_N^2 |p|^3$ after removal of the offset phases.
The projector error is at most $C a_N^2 |p|^2$
at nonzero momentum. The interpolation multipliers
are the transforms of the normalized boxes and hats.
Their moduli are at most one and their differences
from one are bounded by $C a_N |p|$ by integrating
the first-order exponential difference. The free overlap inverse differs
from its pole in physical units by at most $C a_N$
there by the removable bounded remainder of the
first-order expansion, including the ordinary contact.
A displacement of a sample of at most $C a_N$ costs
$C a_N |p|$. On each grid the sampled bump transform
is the sum over aliases $p+2\pi k/a_N$ of the continuum
transform with its phase and the derivative powers.
For any $b$ the latter is bounded in modulus by
$C_{j,b}(1+H_t)^{b+j}(1+|p+2\pi k/a_N|)^{-b}$.
Use $b>12+4j$ after each requested differentiation.
The nonzero aliases and the high-frequency tail give
(2) by the shell count. At zero keep exactly zero on
the harmonic curvature. The same bound holds at
continuous $x$, uniformly in the bump's offset.

For each fixed degree use Wick expansion with (2) for
all contracted legs, *after* using the smooth-test
bound on the simple part given below. The difference
at one edge may be treated as an additional smooth
test on its ends, at cost (2) in every required
fixed norm. Equivalently keep it as one extra
covariance at the bottom with the other uncontracted
legs. At the original compact integral the Gaussian
replacement of a fixed list of normalized site fields
costs $C_{D_0} g_0^{1/3}$ times fixed powers of
$a_N^{-1},H_t$ by [the compact return](free_measure.md).
To see that this suffices also at $T=N$, expand the
starting stencils, numbers and lifts at this fixed
degree in the individual lattice positions. By
[the fixed-list bound](collisions.md) and the extension
below, each costs at most a fixed power of $H_N$,
including its derivative orders, $t_N^{-1}$ on a
bad clover and the count of its positions. The
unmarked simple integral with fixed site spin letters
has a polynomial bound at fixed period by
[the site estimate](rows.md) at the moving stop.
The retained-volume factor there has logarithm
$o(\log H_N)$. No inverse $g_0$ remains after taking
the moments of normalized central fields on the
good logarithmic sheet. On an omitted toral sector
the polynomial cost is multiplied by its actual
suppression from [the affine sheets](toral.md),
including all zero-mode saturations. This tends
to zero since $g_0=\exp[-\log^2(1/a_N)]$. The
polynomial site estimate alone would **not** justify
using (2) at $T=N$. For that comparison use the
smooth-test argument.

## The exact polynomial operation

Use Wick order, the polynomial obtained by summing
internal partial matchings with the negative of the
indicated covariance and the exterior permutation sign.
At level $l$ the basis for a single connected entry
is Wick order with $K^{[l]}$. A product of entries
means their ordinary graded product. Identities below
use finite polynomials and keep all central coordinates.
In particular $E_l$ need not be positive.

In a step from $l+1$ to $l$ contract with $E_l$.
A match of two legs of the same incoming Wick block
cancels the corresponding part of its initial
subtraction. The result within that block is Wick
order with $K^{[l]}$. Between distinct incoming blocks
select any matching of $E_l$ edges. Keep the unmatched
legs in the product of the new Wick blocks. Compose
at the same step with the simple connected expansion.
Every selected $E_l$ edge is a connection, including
when it is the only connection. Within **one resulting
connected entry**, rewrite that product as a single
Wick block by summing positive $K^{[l]}$ matchings
between different blocks. No new edge from this last
rewrite connects separate output entries.

For verification, in a fixed matching split each
old subtraction as $-E_l-K^{[l]}$. The choices for
each same-block $E_l$ pair sum to $-1+1=0$. For
the product rewrite the extra internal subtraction
across two different blocks has the same cancellation
with the positive $K^{[l]}$ choice. Performing any
of these disjoint contractions first gives exactly
the full ordering sign since it moves a pair together
and deletes it. The same proof with an arbitrary
additional smooth covariance at the final level
gives the statement after (2). A covariance pairing
inside one connected entry is then allowed, with
precisely that additional kernel.

To see the grouping in the presence of marked hard
terms, retain first the disjointness and all coverage
tests in [the two expansions](step.md). Add the
selected $E_l$ edges to the graph of that selection.
For an edge the two descendant coordinates are
within $a_l/8$. Attach their projected positions
and the intervening segment to the determining
sets, using [the exact flag replacement](marks.md)
on enlarged supports. A regular component with no
assigned flags gives the term in the exponent.
All components with assigned flags remain in the
packing, merging intersecting enlarged exceptional
supports and retaining the old tests. To verify the
exponential reassembly, expand the exponential with
distinct input occurrence labels. For $u$ occurrences
on blocks of sizes $u_1,\ldots,u_q$ the ordered
partitions give $u!/\prod_{\substack{i\\\mathrm{blocks}}} u_i!$ placements and
the divisor $1/q!$ restores unordered components.
The original $1/u!$ thus leaves precisely the
product of internal divisors. The exceptional
components additionally carry their original
disjointness and coverage predicates. Expansion
of the exclusion terms with their original signs
recovers those predicates just as for the unmarked
graph. If no new edge is used the rule is exactly
the original one on entries with additional argument
coordinates. No logarithm of a rank-deficient density
has been introduced.

For $T=t$ this computes the ordinary smooth-field
comparison starting at that level. For $T=N$ it
computes the same central law with no central edges
until reaching $t$. The remaining smooth contractions
at level zero use the actual $K^{[0]}$ with its
periodic and antiperiodic conditions. A simple
numerical output carrying an open central leg is
still a field entry. Only an output with no such
leg can be removed as a number.
