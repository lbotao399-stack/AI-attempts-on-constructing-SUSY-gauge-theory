# The positive cone and the common hierarchy

## Inserting an entire half

Take any fixed finite list of smooth physical
words $P_i$ in the positive open half-space,
in a compact lifted box, with the spin and
profile orders of [the common limit](source_limit.md).
First take an axis normal with a level-zero link
plane, and the opposite plane half a period away.
The latter stays outside the box and its reflection
on all sufficiently large periods. Use $\Theta$
for [the antilinear reversal](block.md).
The following argument works also with the
retained arguments at the two specified margins
of [the half calculation](halves.md). Optional
elementary tests have the [paired geometry](reflection.md)
with all paths, cells, upper and lower corners,
and stencils strictly in their own open half.
Reflect a shared vertex and all its incidences
only once.

At the moving start $t$ the actual simple insertion
including the auxiliary pullback has radius bounded
by $C_I b_t a_t$ past its original support, by
[the stencil bound](collisions.md). A central bump
adds at most $a_t/16+2a_N$ in each coordinate.
Numerical Wick coefficients and the central path
assignments do not enlarge this physical radius.
In particular shell edges between different entries
occur only in the calculation of the integral.
In the *starting exponent* every higher counterterm
has its own arguments on one diagonal. A nontrivial
term across the two strict halves therefore vanishes.
The remaining endpoint contacts across the halves
vanish with the truncated equations of
[the finite-spacing estimate](reflection.md),
at its geometric-tail cost.

The additional lifted maps commute with the
reflection. A curvature bump transforms by the
two signed axis factors. Its two box factors
reverse with their oriented intervals while
the two transverse hats reflect into the
same hats. The scalar potential and the real
radial smoothing respect reflection. The skew
spin contraction changes sign before reversing
its two ends. For an ordered matching the internal
reversal of each such pair cancels that sign,
and moving the pairs out in reflected order gives
the conjugate of the original permutation sign.
Taylor truncation by total degree, the incident
shares and the homogeneous closed subspaces are
equivariant. The leading projection and inverse
lifts therefore intertwine by uniqueness, with
the initial equivariant right inverses. On the
interacting symbols the phase is that of
[the signed exterior calculation](halves.md).
In particular for $b_I$ odd labels in a scalar
term, $b_I$ even, the reversal sign is

$$
 (-1)^{b_I(b_I-1)/2}=i^{b_I}.
$$

The multiplicative operator reflection contributes
the same phase. This proves the physical adjoint
law on every sublist, including multi-current
preimages with central indices. There is no
reversal of just the simple letters in a mixed
word.

Apply [the heat comparison](comparison.md) at
the **same** $t$ to the noncentral part. For the
integrated cost of the central insertions expand
the smooth bumps at the true positions, with
their normalized lattice fields. The sum of
the absolute coefficients of a derivative of
order $j$ is at most $C_j a_t^{-j}$ per unit
physical field. On a surviving sector its smooth
moments are bounded by a polynomial in $H_t$
by the mode estimate, the compact return and
[the shell comparison](shells.md). For arbitrary
bounded observations of the allowed central
bond graph the absolute conditional moments
have this bound as well by [the conditional
calculation](source_limit.md). Apply these estimates
to the central coefficients **before** multiplying
the heat error. All numerical and unpaired
simple insertion costs at $t$ are polynomial
in $H_t$ on the finite list. Tuples outside
the kernel of the central component action,
including their spin-origin polynomials, can
be dropped with the vanishing suppressed bound.
All representatives inside the kernel retain
the original conditional central law in the
folded cut. The exit-component dependence of a
lift is removed by the relifts of [the physical
halves](reflection.md). The smooth insertions
on surviving central components use exactly
those interior frames.

Consequently the folded cut at fixed commuting
spatial triple still sums all temporal components
in the centralizer inside that kernel. Its
matrix on the simple and gauge arguments is
positive by [the genuine boundary representation](cut.md).
The central spin factor is the full
antiperiodic free positive matrix at fixed
spacing by [the spin limit](reflection.md).
Putting two odd tensor factors into their
respective Gram matrices contributes the sign
$(-1)^{|B|(|A|+|A'|)}=1$ for a nonzero simple
pair $A,A'$ beside a central half-word $B$.
Keep the same positive comparison divisor
correction on every term. Thus before changing
the scalar prescription, for given $c_i\in\mathbb C$,

$$
 \operatorname{Re}
 \sum_{\substack{i,j\\\mathrm{half\ words}}}
  \overline{c_i}c_j\,
  \omega_{D_0,N}((\Theta P_i)P_j)
 \ \ge\
 -\varepsilon_{D_0,N}
   \left(\sum_{\substack{i\\\mathrm{half\ words}}}|c_i|\right)^2 ,
 \qquad \lim_N\varepsilon_{D_0,N}=0 .
$$

Indeed one can take a constant times the sum of
the geometric truncation error of that proof,
$M_{s,t-1}^{-1/40}$ from the two starts,
$a_N^{-C_I}g_0^{1/3}$ on the central summand, and

$$
 (1+H_t)^{C_I}\big[
   a_N^{1/4}+y^{-1/100}+2^{-N/4}e^{C_{D_0,I} A_t}\big].
$$

Here $y$ is a fixed choice of final interacting
center, $H_t\le(\log y)^{1/100}$ and $A_t=o(N)$
at the given period. Omit all absent errors.
With elementary insertions use the separated
samples of [the box calculation](isolation.md)
on their own sides before the heat step. The
power saving in $y$ pays the new polynomial
in $H_t$ as just shown. With a pure physical
list one can omit this measurement error.
No compact estimate on the reciprocal of a
sector vacuum has entered the bound.

## Contacts in a square

Pass to the cutoff limits, and then the selected
volume limits. Hermiticity and nonnegativity are
closed conditions on each finite Gram matrix.
For the scalar change (1) in
[the translation prescription](translations.md),
reflection permutes translation classes and
conjugates all numerical coefficients with
graded reversal. If $E_S$ is the coefficient
of its exponential on subset $S$, the new
half-word is

$$
 \mathcal A P_I =
  \sum_{\substack{S\subseteq I\\\mathrm{removed\ subsets}}}
          \varepsilon(S,I\setminus S)\,E_S P_{I\setminus S}.
$$

The sign is that of bringing the indicated
odd entries first. Every removed subset is
even, $E_\varnothing=1$, and no auxiliary
argument is removed. Since the support of
each connected correction is on one diagonal,
none joins opposite halves. Multiplication
of the two expansions therefore gives exactly

$$
        \overline\omega((\Theta P)Q)
                      =\omega((\Theta\mathcal A P)\mathcal A Q).
$$

The overline on the left has the meaning of (1)
there. This proves positivity and adjoints also
with all scalar contacts. The same proof works
inside a strict half at either stage of the
limit. In four-space translate any finite system
of physical half-words to a parallel grid plane
and back by the exact continuous translation
law. Hermiticity for $1,P$ at a plane below all
supports gives the adjoint law for an arbitrary
word there. Composing with translations gives
it at any parallel plane, even across the test
support. Continuous rotation covariance is a
separate question. Fixed auxiliary observations
retain their stated grid planes.

## Normalization and identities

For $K$ the kernel of the component action on
the connected center, the only contributions
remaining at fixed physical side are the
following sums in the units of [the count](count.md),

$$
 \sum_{\substack{f\in\operatorname{Hom}(\mathbb Z^4,K)\\
                       \mathrm{based\ holonomies}}}
 \frac{|\Gamma|^3|H_f^0(\Gamma)|}{|H_f^1(\Gamma)|}
 \sum_{\substack{[C]\in\mathfrak C_f,\ [C_T]=0\\
                       \mathrm{correction\ classes}}}
               \lim_N \widetilde I_{f,C}(P)/R_N .
$$

Divide by this same expression at $1$, which
is bounded below by one and above independently
of the period by [the pressure estimate](normalized.md).
An empty class contributes zero. Apply the whole
component projection, or work in parallel frames
until taking the invariant contraction. In
particular the connected case keeps exactly
the classes with trivial toral image, including
each fiber of the projection. The full original
sum was made before taking the limits, so
suppression of the other terms is an estimate.
No projection onto an individual integer index
was interposed in a renormalization matrix.
On an untwisted octet the bare four-row excess
is impossible, the balanced singular term uses
two slots of each type and the first possible
one-sided excess uses six. In another cover use
the actual rank character. The complete exterior
coefficient at either start includes all these
terms, by [the compulsory-slot calculation](normalized.md).

At each stage a permutation of positions is
implemented by the permutation of the source
variables, so precisely the odd-odd transpositions
supply minus signs. The exponent on a subset
depends only on that subset, with every
complementary label set to zero before any
specialization of the test. This holds for
central shifts too by polarization. The
connected formula for the scalar uses only
sublists of that same subset. Thus restriction
of lists commutes with the construction. Every
label occurs linearly, including its derivative
and tensor coefficients. It follows by the
joint seminorm estimates that these identities,
the adjoints, the unit value and the positive
cone all hold on the same hierarchy

$$
                \omega_\infty=\lim_{i\to\infty}
                              \lim_{N\to\infty}\overline\omega_{3^i,N}
$$

on the selected subsequences at fixed reference
kinetic data. There is no interchange of these
limits or assertion of uniqueness.


## Measured words at a real offset

Here are details of the change of plane when
elementary measured words are kept and fixed
auxiliary arguments are absent. For a real
offset choose the nearest microscopic link
plane $q_N$ to it with the given tie choice,
and a nearest level-zero link plane $q$.
The difference is a microscopic translation
$v$ with $|v|\le(a_0+a_N)/2$. Keep the
actual rounded measurement and its reflection
about $q_N$. Introduce the internal auxiliary
lattices translated by $v$, with every parent,
central child, profile coefficient, scalar
placement and stencil translated together.
Their comparison and half positivity proof
now uses $q_N$. This new auxiliary lattice
need not be aligned with any of the original
measured corners. We verify agreement with
the original answer in the limit.

Use the proof of [joint variation](graph.md)
with the entire remaining history integrated
and the physical fields singlets under the
simple group. Lower origins affect none of the
site, stencil, relative-distance or private-run
bounds. In particular rotations fixing all
retained data are available before evaluation,
and on the scalar measure after evaluation
**all** connected site rotations are available.
The two finite systems of measured cells lie
in interiors with a positive margin. Their
extra layers of width $Cah$ are disjoint,
where $ah<3y^{-4}$. Complete the moving grid
of each orientation only in its own interior.
There are at most $8(D_0/(ah))^4$ positive
oriented grid intervals before adding endpoints.
Subdivide the actual line products at the
rounded endpoints before doing any symmetry
operation. A private nonaxial interval and a
distinct long axial piece admit the same Haar
replacement as before. Each remaining short
observed piece has an endpoint off the grid
on its own side since $h>2h_*$ and distinct
fixed endpoints have positive separation.
That endpoint may now be rotated even if it
is a retained site, since the remaining
measure is scalar and invariant. There is no
competing endpoint on the other side.

For the short-network comparison the full
operator norm estimate still applies with
a retained test fixed **after** this change
of variables: first perform all new endpoint
rotations on the scalar marginal with the
independent solved Haar arguments. The new
connector polynomial is integrated against
that same marginal. Expand it in the bounded
representation basis of the graph proof.
At this point express the marginal again as
the integral of the retained test against
the open vector and use the short-network
estimate on each representation entry.
The estimated norm of the test is unchanged.
No comparison requiring a bare insertion to
be invariant with unsummed retained color
indices was used. The independent box samples
of [the separated proof](isolation.md) are
unchanged. Their grid offsets and seam products
belong to the measured geometry. This gives
identical leading elementary factors for
either internal origin, with a difference
tending to zero on the whole ordered list.
The center has the same physical arguments
in both calculations. Its contractions can
be made with these held data just as in
[the source limit](source_limit.md).

For the other factor change the marked start
back to $N$ with (1) there and carry the same
translated scalar correction. On translating
back one obtains $T_{-v}f$ at the original
origin, including the actual translations of
any smooth central arguments paired with
that word. The corrected microscopic formula
of [the translation calculation](translations.md)
returns the original value. This proves
agreement of the two limits using the
uniform estimates on the enlarged compact
box. The displacement from the real offset
to $q_N$ tends to zero. For fixed positive
widths the incidence table is unchanged by
transporting **all** tied vertices and signs
simultaneously. For shrinking widths the
paired integrals and stated ratios use the
same prescription on the image. Hence the
closed Gram cone gives the real-plane
statement also for these measured words.
