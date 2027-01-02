# Vacuum coordinates for completed slabs

## Passing through a completed insertion

Take the lifted $\widehat z$ of [the vacuum space](invariant_space.md).
For a single field it commutes with a slab of positive
margins. Between smooth vectors pass to a real-time
unit-integral delta sequence in the translated form
of [the point estimate](operators.md). Both translations
are continuous in the required graph norms. Keep the two
heat factors in the slab and integrate. Products give
the claim for strictly ordered slabs.

For separated supports partition each time axis smoothly
with mesh $\eta$ and discard tuples with intersecting
intervals. Use nonnegative partitions of unity. On
a separated positive vector the resulting actions converge
in norm. Indeed on the joint configuration set the
points remain separated, point vector norms are bounded
by [off-diagonal analyticity](locality.md) applied to
their reflected squares, and the discarded strips have
volume tending to zero. The same holds on separated
vectors for the adjoints. Pass the commuting equality
between two such vectors by moving the approximating
adjoint to the other side in one term. Density and
[slab boundedness](slabs.md) suffice. This argument
does not require a bound uniform in the number of time
partitions on arbitrary input vectors.

For collisions we strengthen (1) of
[the shrinking group estimate](density.md). Take all
supports in one fixed tile of side $\ell=2\cdot3^j a_0$
with margins and with bottom at the reflection plane.
The factor two gives even steps for transport between
the faces. The [tile proof](radius.md) still applies:
all faces are level-zero link planes, $n_0 D_0/(2\cdot3^j)$
is even for sufficiently large sides since $32$ divides
$n_0$, and the number of level-$s$ sites per tile is
$(2\cdot3^j H_s)^4$. These are the grid conditions in
the cut, longest-run and filled bounds. Include a fixed
completed exterior $W$ in the same cell at positive
distance from the shrinking group. With the notation
and choices of that estimate,
$$
             \|A_\ell(X_o W)\|\le C_W M^{-v_{I_0}-1/2}.            \tag{1}
$$

Use the repetition of (2) of [the slab proof](slabs.md)
with one slab per time cell. Keep the grid and every
coefficient of $X_o$ fixed. Take endpoints which are
finite sums of ordered smooth separated products in a
single small open box of the next time cell with
positive margins. These and the unit span densely:
an orthogonal vector annihilates the ordered point
vectors in this box by smoothing, then everywhere by
analytic continuation within each strict time ordering.
Their full span is dense by [locality](locality.md).
Thus the endpoints avoid the faces without partitioning
an interior $X_o$.

Here is the estimate before the moment root. Use smooth
central shifts in the whole numerical insertion of each
cell. The weights in the first section of [density](density.md)
pay for every reserved leg in the same bound (1) there,
with its fixed smooth test norm. In particular the leg
shift differentiates the internal sum, including the
subtractions and returns. This follows also by extracting
the external shift parameters after the filled estimate
with those finitely many parameters in a fixed polydisc.
The allowed radii and number of parameters depend on
the initial top and number of legs, uniformly in $q$.
For an edge between time cells $i,j$ the absolute sum
of the products of these norms costs at most
$C(1+|i-j|)^{-3}$ by (3) of the slab proof. The domains
of the shifts have fixed positive gaps independent
of the correcting balls. Pair endpoint legs first,
then successive interior legs as there. With $2n$
interior cells this costs at most $C_{\rm ends} C^{2n}$.
The cut takes the root for each cell's own type
before the summation. Thus the moment is bounded by
$$
              C_{\rm ends}(C_W M^{-v_{I_0}-1/2})^{2n}.
$$
Fixed $q,n$ are kept through both limits. The choices
at a given $q$ use the same coefficient limits for all
these estimates, since there are finitely many original
subsets, each copied by the fixed mirrors. Translations
of the numerical changes on the original coordinates
are inverted on the shrinking group as in the vector
proof. Taking the moment root and using boundedness
at fixed $q$ on the dense endpoint span proves (1).

Now apply the support partition and proper-sublist
induction of the second section of [density](density.md)
in operator norm. Connected tuples cost at most
$C M^4 M^{w_{I_0}-4}M^{-v_{I_0}-1/2}\le C M^{-1/2}$.
Disconnected tuples use the finite already chosen
exteriors. Tensor expansions at fixed $q$ converge in
operator norm by (4) of the slab proof. This proves
commutation for all completed words in such a cell.
For any smaller width $\tau$ enlarge on the right,
using spatial translation for placement and
$A_\ell(T)=A_\tau(T)e^{-(\ell-\tau)H}$. The heat has
dense range. This gives commutation for arbitrary
widths. [Measured words](motion.md) use their given
evaluation, with continuous limits in the declared
two-norm cases.

## Continuous coordinates

Use the unital algebra of words on $\mathcal D_\infty$
in the compact local fields, completed polynomial slabs,
charges and adjoints, $H,\mathbf P$, real translations,
$R^{-1}$ and $e^{-tH}$ for $t>0$, closed under the form
adjoints. Each word acts continuously from sufficiently
high graph order into any fixed order. Its compression
$c_A$ commutes with every $z$ above and hence belongs
to the same maximal abelian algebra. Let $\mathcal C$
be the unital norm-closed algebra generated by all
these compressions. It is separable. Use countable label
bases and dense smooth profiles on rational boxes.
Slabs have the graph bounds of the positive margins.
For a varying width take a slightly smaller common
width containing the support, then a heat factor of
strictly positive time. Translations cost one extra
energy power for norm continuity by the cone. Thus
for each word the rational choices approximate in
norm from sufficiently high order to zero, hence
in compression norm. Rotations, parity and component
changes can be used as transformations. There is no
need for norm continuity in the rotation generators.

By the commutative spectral theorem $\mathcal C=C(X)$
for compact metrizable $X$. The state of $\Omega$
defines a probability $\nu$ of full support since
$\Omega$ is cyclic and separating there. Thus
$\mathcal K=L^2(X,\nu)$, $\Omega=1$, and each $c_A$
has a specified continuous representative. The finite
component group acts on $X$ by homeomorphisms preserving
$\nu$ by conjugation on the compressed words. Invariant
words have invariant $c_A$. This step does not assume
that each point is fixed by the components.
