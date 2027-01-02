# A bounded insertion between two Euclidean times

## The class of a physical word

Write $\mathcal H,\mathcal D_0$ as in [the cone
proof](full_cone.md) and let $F$ be a positive compact
word with cells, paths and vertices also strictly
positive. Use [the partial evaluation](motion.md):
integrate the simple measured contacts, the independent
births, the observed flat and component vertex variables
and the prescribed shared-root numbers, leaving the
central linear fields **inside** the local word. Use
the finite projection on an invariant tensor only after
the indicated whole-word contraction. Denote this
evaluation into polynomial words and norm limits by
$\mathcal M$. On smooth lists, (3) there and the
central shift rule give it directly. The evolution
of a single free ordinary end is generally nonzero.

For path tests with two-norm data first approximate
by smooth supported ends inside the given margins.
In the bivalent domain the reflected squared norm
of a difference tends to zero by the path bound
of [the central graph series](free_graph.md)
and the continuous terms of [the physical
action](motion.md). All shifts tested at separated
interiors have the same property by differentiating
the kernels at their positive distances. The
specified counting and coherent completions and
the smooth joint forms follow by truncation.
There are no measured contacts or repeated graph
arguments across the reflection gap. Thus
$$
    \omega((\vartheta F)G)=
             \langle [\mathcal M F],[\mathcal M G]\rangle .          \tag{1}
$$
This is on the jointly invariant positive space
when each word is so contracted, or on the open
frame space with the entry convention there.
In particular the kernel is exactly the preimage
of the polynomial kernel. The map extends onto
the same completion since it contains all polynomial
classes. Unobserved integration levels are absent.

The vacuum has squared norm one. For any nonempty
simple orbit the [reflected rank test](rank.md)
gives arbitrarily large Gram rank using invariant
orbit sums. A free centre of positive dimension
also gives nonconstant invariant vectors. Take its
spin bilinear summed in an orthonormal frame. The
same two-contraction test has one quarter the
unit simple coefficient per colour by the factor
$1/2$ in each spin line. The finite flat case
requires only the unit vector.

## Repetition of different types

For a compact polynomial word $E$ supported in
$0<x_4<\tau$ set
$$
 A_\tau(E)[F]=[E T_{\tau e_4} F]
$$
on $\mathcal D_0$, where $T$ translates supports
and $e_4$ is the positive time axis. The adjoint
there is $A_\tau(\vartheta T_{-\tau e_4}E)$ by
translation and reversal in order. Hence the maps
descend and preserve that space. In the frame
space a nonsinglet has the corresponding open
indices. A physical invariant $E$ preserves the
physical subspace. On the core the graded
commutator with an enclosing row is $A_\tau(QE)$
by the two disjoint plateaux and [the internal
action](plateaux.md).

We need the following version of the [slab
estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/jointspace.md) when the tiles
carry free central contractions. Take product
tests first. Choose $\ell=b a_0$, $b$ a sufficiently
large power of three, containing the spatial
projections in one cell with margin. Choose an
integer $m$ with $\sup_E x_4<\tau'=\ell/m\le\tau$,
possible by increasing $b$. It suffices to bound
$A=A_{\tau'}(E)$ since the rest is a heat
contraction on the right. On the core set
$B=A_{\tau'}(\vartheta T_{-\tau'e_4}E) A$.
The moments $a_j=\langle v,B^jv\rangle$ are
nonnegative. Schwarz on successive powers with
the ordinary form for odd $j$ and the $B$ form
for even $j$ gives $a_j^2\le a_{j-1}a_{j+1}$.
Thus, also by backwards iteration in case of
a zero,
$$
 \|Av\|^2\le\|v\|^{2-2/n}\langle v,B^n v\rangle^{1/n}.             \tag{2}
$$

Take $n$ a multiple of $m$. The right moment
has $2n$ consecutive intervals between the
endpoint words, at separation $2n\tau'$ between
their origins. Translate the whole continuum
expression so the tile faces of [the multiple-cell
bound](tiled_jets.md) have a small range of available
offsets. Choose the time offset below half each
slab margin and half the endpoint margins. There
are exactly $m$ intervals of insertions per
interior time cell. The endpoint words are
outside those cells. Interior margins stay
bounded below in terms of $E,\tau'$ alone.
For the endpoint joint tests take a finite
partition into small product boxes. For each pair
of endpoint pieces an offset in the available
range avoids all faces with a positive margin:
at any fixed tuple only finitely many values per
axis are forbidden, and use compactness. Their
residues are unchanged with $n$ since $2n\tau'$
is a multiple of $\ell$. Fourier expand at
the endpoints using their own finite orders.

Here is the product estimate on these cells.
First pair central legs internal to a cell and
reserve the other legs as individual smooth
shift arguments, as in [the mixed tile
calculation](tiled_jets.md). In the cut of these
numerical simple insertions give each initial
occupied cell its own type, including reflected
and transported images as the same type. Empty
is another type. The counts per type are
martingales since the retained half is doubled.
The [longest-run cuts](radius.md) still terminate:
use type patterns instead of binary patterns,
so a successful choice doubles a constant run up
to saturation. The probability of ending at a
constant type is its initial fraction. For the
log estimate first stop at a finite trial count,
using the largest filled bound on unresolved
patterns. At fixed number of cells its product
with the unresolved probability tends to zero.
On a constant type use **only its own** filled
bound, uniform over its signed copies, to obtain
a product of one constant per original occupied
cell. The number of slots, derivatives and
margins in a special endpoint cell therefore
do not set the repeated interior constant.
The translated scalar change of [the hierarchy](translations.md)
and the finite operations of [the rotation
law](covariance.md) factor within cells because
their supports are on diagonals. Their per-cell
bounds are uniform in the permitted offsets.
The fixed-period comparison error is removed
at fixed $n$ before using any moment limit.

## Summing the central edges

It remains to restore cross-cell contractions
of the *same* central field. The Fourier separation
with closed two-form tests in [the tile proof](tiled_jets.md)
costs for an edge between cells at time indices
$i,j$ at most
$$
                   C(1+|i-j|)^{-3} .                              \tag{3}
$$
Indeed the derivatives of a spin edge have the
powers $-3-k$, of a curvature edge $-4-k$, at
derivative order $k$, by [the shell estimates](shells.md).
At fixed $n$ take the period larger than twice
the time diameter plus the cell margins. A pair
of enlarged interiors has a positive gap even
for neighbours. The radial primitives, cutoffs
and Fourier sums have fixed length costs and
use finitely many such derivatives. This proves
(3) also when the ends require different orders.
Constants involving an endpoint may depend on
$v$. All interior-interior constants depend only
on the repeated test types and their margins.

There is a bounded number of available legs per
interior time cell. To sum absolute matchings take
an endpoint leg first if present. Its possible
partners in the interior cost at most a constant
times $\sum_{j\in\mathbb Z,\ \mathrm{time\ cells}}
(1+|j|)^{-3}$ and the other endpoint choices
are finite independently of $n$. There are only
a fixed number of endpoint legs. On the remaining
interior legs choose the first one in a fixed order,
either deleting it as unused or pairing it with
one of the remaining legs. Each step costs at
most $1+C_E\sum_{j\in\mathbb Z,\ \mathrm{time\ cells}}
(1+|j|)^{-3}$. Each matching has just one such
order. Internal choices and which arguments can be
shifted cost another fixed factor per cell. This
avoids a factorial in the number of repetitions.
For integrated pure linear sources one can use
this argument by expanding their Wick translation
into internal contractions and external shifts,
retaining the two linear endpoints of a mutual
edge once. A closed cycle subtraction with a
common diagonal stays inside one cell.

After the two limits we obtain, for some finite
order $r_0$ independent of $n,v$,
$$
  |\langle v,B^n v\rangle|
     \le C_v\left(C_E\prod_{\substack{i\in E\\\mathrm{positions}}}
                      \|f_i\|_{C^{r_0}}\right)^{2n}.               \tag{4}
$$
Here the constant $C_E$ is for fixed labels,
supports and margins, independent of the profiles.
Equation (2) proves boundedness. The absolutely
summable joint Fourier series in $p$ positions
uses order $(r_0+4)p+2$ and identifies the
norm limit on the original core. With central
two-norm ends in the bivalent family, apply the
same product proof to the smooth approximants.
Within a cell paths cost the two endpoint norms
by [the path estimate](free_graph.md). A reserved
leg cuts a path or cycle into open paths tested
against a smooth factor. The factors (3) and
the same enumeration therefore apply, and
polarizing (4) in a difference gives convergence
in operator norm. Simple measured slots have
already been evaluated by (1), with the bounds
of [the motion proof](motion.md).

The adjoint identity now holds everywhere.
For $s$ below both positive margins,
$$
       A_\tau(E)=e^{-sH} A_{\tau-2s}(T_{-se_4} E)e^{-sH}.
$$
Thus arbitrary fixed powers of $1+H$ on either
end are allowed. Taking $\tau$ larger than the
positive support and applying the operator to
$\Omega$ gives the corresponding class. The
slab representation is cyclic. Its dense
domain includes the original completed words
through this bounded realization.
