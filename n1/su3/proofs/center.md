# The central readings of the full SU(3) algebra

OpenAI Codex, 2027-01-01. D12. Compare
[the compressed algebra §3](../../research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md)
and [completed slabs §§1–2](../../research/overlap_adjoint_20261205/overlap_diagonal_density_center_dec26.md).
Use [locality](locality.md), [jointspace](jointspace.md)
and [density](density.md). We construct the sectors from
a separable algebra of bounded compressions. This permits
simultaneous selection for the fields on energy domains
and all completed Euclidean tests.

## 1. Compression

Write $E=\mathbf1_{\{0\}}(H)$, $\mathcal K=E\mathcal H$,
$R=1+H$, and $\mathcal P$ for the full unital graded algebra
of real-time local polynomial fields on $\mathcal D_\infty$
with compact smooth smearing, including all weight spaces.
Use the adjoints restricted to this domain. For $A\in\mathcal P$
put $c_A=E A|_{\mathcal K}$. These are bounded since each
word has a bound $C_A\|R^{p_A}\cdot\|$ and $R|_{\mathcal K}=1$.
Their adjoints are $c_{A^*}$. Odd compressions vanish since
$\mathcal K$ is even by jointspace (4) and cyclicity.
All compressions commute. Indeed average a displaced
homogeneous $B_x$ in $A B_x$ over
\[
         0\le t,x_2,x_3\le L,\qquad 3L\le x_1\le4L.
\]
At large $L$ the supports are spacelike separated. Between
invariant vectors the first product pairs $A^*\psi'$ and
$U(x)B\psi$, the exchanged one pairs $U(x)B^*\psi'$ and
$A\psi$ with the graded sign. The average of $U(x)$
converges strongly to $E$ by the product of sinc
multipliers and dominated convergence. Thus the two
products of compressions agree with graded sign.

The abelian von Neumann algebra $\mathcal M$ they generate
on $\mathcal K$ is maximal abelian: $\{c_A\Omega\}$ has
dense span there by locality §1. In its cyclic spectral
realization it acts by multiplication on a probability
$L^2$ space, and an operator commuting with the indicators
is multiplication by its value on the constant one, first
on simple functions, with essential bound by its norm.

For $z\in\mathcal M$ define $\widehat z A\Omega=A z\Omega$.
The positive operator $c_{A^*A}$ commutes with $z$, so
\[
 \|Az\Omega\|^2=\|c_{A^*A}^{1/2}z\Omega\|^2
                         \le\|z\|^2\|A\Omega\|^2.
\]
This gives a bounded extension. It commutes with translations,
since $z\Omega$ is invariant. Its restriction to $\mathcal K$
is $z$ by applying $E$ on the dense local vectors. It preserves
all energy domains. The equality $\widehat z A B\Omega=
A\widehat z B\Omega$ extends by the local cores of locality §1
and energy (5) to all smooth vectors. Hence these extensions
multiply, and testing between two such local vectors using
$c_{B^*A}$ proves $(\widehat z)^*=\widehat{z^*}$.
Every invariant vector is Poincaré invariant by jointspace §4,
so (2) of locality gives commutation with the whole group.
Similarly by locality (3) and annihilation on $\mathcal K$,
\[
             Q\widehat z A\Omega=[Q,A\}\,z\Omega
                                 =\widehat z Q A\Omega
\]
for either charge row. Use fullcone (2) and the local graph
cores to extend to $D(H^{1/2})$ and the closures.

## 2. Completed insertions

We prove commutation with all bounded slab operators.
For a single label it follows by taking a smooth delta
sequence of real-time tests in the commutation relation
between smooth vectors. Energy §4 gives continuity of
the translated point form by strong continuity in both
graph norms. Keep the two heats in the slab while
integrating, using energy (4). Composition handles
strictly time-ordered products.

For separated supports with overlapping time intervals
approximate with smooth nonnegative time partitions of
mesh $1/l$, discarding tuples with two intersecting
intervals. For every separated positive input the
result converges in norm to the full slab acting on
that input. Indeed points of the combined supports
are separated by a fixed distance. The vectors are
continuous and bounded on this compact configuration
set by locality §1, and the omitted weight is bounded
by one on the $2/l$ equal-time strips. The same holds
on separated inputs for the adjoint by reversal.
Thus pass the commuting identity in pairings of two
separated inputs, moving the adjoint approximant
to the other side on one term. This needs no uniform
operator bound on time partitions. Density and jointspace
§2 prove commutation with the separated slab. Include
joint tests by tensor approximation.

Here is the strengthening of density needed for general
contacts. For fixed compact supports inside a sufficiently
large cell of allowed width $\ell$, the operator
$A_\ell(T)$ is a norm limit of finite sums of separated
insertions there. The approximation also applies with
any fixed completed exterior $W$ in that cell at a
positive distance. In density §2 take the same slab
cell as the cell used there, placing its bottom on the
grid plane before choosing the coefficients. For the
correction $X_o$ we have
\[
             \|A_\ell(X_o W)\|\le C_W M^{-v_{\mathbf n}-1/2}.        \tag{1}
\]
Indeed in the moment proof of jointspace §2 use one slab
per cell. Each reflected interior cell pays the filled
estimate of density §2, after taking its chessboard root,
with the same coefficient choices. The ends pay their
own bounds independent of the power. One must not
partition an interior $X_o$ to arrange the endpoints.
For this estimate the grid is fixed. It suffices to
use endpoint vectors consisting of strictly ordered
separated labels inside one small box of the next cell
with positive margins. They span a dense subspace:
an orthogonal vector gives a vanishing scalar product
with the ordered point vectors for all points of that
box by smoothing. By locality §1 they are real analytic
on the connected domain of strictly increasing positive
times with arbitrary spatial positions. Thus all such
pairings vanish, including for every ordering, and the
vacuum may also be tested. This proves density. The
power estimate therefore proves (1) by boundedness at
each fixed $q$. The cell mirror has exactly the required
transport since $\ell/a_0$ can be taken even. Full
copies are grid translates, giving all assignments
on the same coefficient limits. Use the scalar
translation change on the exterior and the inverse
one on the shrinking group as in density §2.

Now repeat density §3 with (1) in place of its vector
bound. The connected error sum is still $\le C_W M^{-1/2}$
and disconnected groups use induction with the remaining
factors as exterior. Tensor approximation at fixed $q$
uses jointspace §2. Thus the large-width operator
commutes with $\widehat z$ on every compact completed
input. For smaller $\tau$ and support inside that slab,
$A_\ell(T)=A_\tau(T)e^{-(\ell-\tau)H}$. Commutation
descends by the dense range of the heat. The measured
slabs of jointspace (2) follow by evaluation. This
proves the assertion for every width.

## 3. A compact space of readings

Use the algebra $\mathcal A$ of finite words on
$\mathcal D_\infty$ in local fields, completed polynomial
slabs with their heats, the charge rows and their adjoints,
$H,\mathbf P$, real translations, spatial rotations, parity
and the bounded functions $R^{-1}$ and $e^{-tH}$, $t>0$.
One may omit the spatial rotations as factors in the
definition below, retaining them as transformations.
We use this latter choice and likewise take parity as
a transformation. Their joint symmetry laws then apply
on the algebra. Every factor commutes with $\widehat z$
there and maps each sufficiently high graph order
continuously to any prescribed lower one. Thus $c_A$ is
bounded on $\mathcal K$ for all these words, commutes with
$\mathcal M$, and belongs to $\mathcal M$ by maximality.

Let $\mathcal C$ be the unital norm-closed algebra generated
on $\mathcal K$ by all these compressions, including adjoints.
It is separable. Choose countable label bases, rational boxes,
dense smooth tests on them, countable times and rational
translations. Use energy (5), jointspace §2 and the heat
factorization there to approximate arbitrary words in
operator norm from a sufficiently high graph order to
order zero. At variable slab width use a common slightly
smaller slab containing the compact support and a right
heat of strictly positive length. Translations are norm
continuous with an extra graph power by the cone. The
charge bounds require one further power each. A heated
point form at any positive margins belongs to this same
completion by smooth approximation using energy (4) and
the spare margins for translation continuity. Thus
compression to $\mathcal K$ gives norm approximation
for every fixed word. In particular all finite sums
of mixed products at fixed supports are covered. Arbitrary
physical measured evaluations are polynomial tests on
those supports by motion (2).

Realize $\mathcal C=C(X)$ by the commutative spectral
theorem. The space $X$ is compact metrizable. Equivalently
use the joint spectrum of real and imaginary parts of
a countable dense generating family. The vacuum measure
$\nu$ has full support since $\Omega$ is cyclic on
$\mathcal K$ and hence separating. Under the identification
$\mathcal K=L^2(X,\nu)$, $\Omega=1$, the weak closure
is $\mathcal M$. We will use the actual continuous
functions $c_A(y)$ on this space, without asking for a
simultaneous choice of measurable versions of individual
point fields.
