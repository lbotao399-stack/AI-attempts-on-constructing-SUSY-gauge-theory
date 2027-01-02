# The cone on the completed polynomial space

## Which positive space

In the [four-space hierarchy](preservation.md) start with
the [positive space](one_cone.md) for the fourth normal.
Include all compact smooth polynomial lists on the open
positive side, internal coincidences allowed, and the unit
$\Omega$. Denote their image before completion by
$\mathcal D_0$. Use the isometric coordinates of
[the rotation proof](covariance.md) when rotating supports.
The completion $\mathcal H$ is separable by the finite
joint test orders, countable compact exhaustion and
finite label bases at each top.

Here is the component interpretation of this construction.
One can first keep a common parallel frame in the cut box,
using connected singlets and the limiting functional
averaged over the global component choice. For positivity
of the open coordinates put the parallel frame on both
sides by continuation through **entry**, so that the
tensor joining two such tests is contracted across the
entry with identity transition. This computes the full
averaged pairing in that frame. Indeed the vertex gauges
in [the counting formula](count.md) cancel in each
transport to the common base. The residual global choice
acts on the entire pair. It just conjugates the sum over
spatial triples and the corresponding centralizers.
The remaining half coefficients are invariant under
connected gauges, and independent of the temporal
component at **exit**, which is all the [folded
projector](cut.md) requires. At fixed spatial triple
sum the exits in the kernel of the action on the centre
as in [the positive limit](positive_limit.md). This proves
positivity coordinate by coordinate, also for their sums,
on the open frame space. A bridge going around the long
way would have inserted a different transition.

The components now act unitarily by simultaneous changes
of frame, commuting with the spacetime motions. For the
physical space use their fixed subspace. Its core consists
of the projections of entire words by the finite average.
This agrees with using invariant tensors on each physical
half from the start, by density and orthogonal projection.
A covariant letter can be used with its tensor slots open
before projection. A product contracted to a singlet
uses the projection **after** all its letters. In
particular no intermediate projection deletes a
nonsinglet constituent. In the proof below one can use
either space with this convention. Enclosing currents
are summed over full orbits and the free central block
and preserve both spaces.

## The positive inequality on a dense invariant domain

Write $Q_\alpha,\bar Q_{\dot\alpha}$ for the intermediate
enclosing actions of [the conserved lines](line.md).
Take their plateau compactly supported on the positive
side, one near the entire list. The class on
$\mathcal D_0$ is independent of the plateau by
conservation with the reflected exterior. The empty
input admits the zero profile. These operations have
images in the same span by [the incidence rule](plateaux.md).
For homogeneous $E,F$ apply (3) of [the exterior
identity](surface.md) to $(\vartheta E)F$ with one
plateau on either side. Equation (1) of [the single
field proof](one_cone.md) uses only gradient reflection
and reversal, so holds on the full lower group.
Both the reversal and moving the upper shell past the
lower group cost $(-1)^{|E|}$. Thus on this span the
form adjoint is
$$
          Q^\dagger_\alpha=-(S\bar Q)_\alpha,\qquad S=C\gamma_4
$$
with the opposite chiral block contracted. A null
representative gives zero pairing with every test
including its own variation. Both sides descend and
are closable. Simultaneous heat $e^{-sH}$ and spatial
translations $e^{-iy\cdot\mathbf P}$ commute with the
rows on $\mathcal D_0$ by translating the plateau.
Here $H,\mathbf P$ are the generators with the signs
of the single field proof.

By (2),(3) of the incidence rule the translation
action on fields is $-H,-iP_j$ including on the
completed lists. With $t^\mu$ of the spin bracket,
$t^4 S^T=1$ and $\sigma_j=i t^j S^T$ in these bases,
$$
 \begin{aligned}
  \{Q_\alpha,Q_\beta\}&=\{Q^\dagger_\alpha,Q^\dagger_\beta\}=0,\\
  \{Q_\alpha,Q^\dagger_\beta\}
        &=(H1_2+\mathbf P\cdot\boldsymbol\sigma)_{\alpha\beta}.
 \end{aligned}                                                     \tag{1}
$$
These identities of enclosing actions are established
before identifying a limit of real-time current integrals.
For a unit two-spinor $\xi$ take $Q_\xi=\xi^T Q$.
Its squared norm plus that of its form adjoint on
$v\in\mathcal D_0$ is
$\langle v,(H+n\cdot\mathbf P)v\rangle$, with
$n_j=\xi^T\sigma_j\bar\xi$. These vectors cover the
unit sphere by the rank-one projections
$(1_2+n\cdot\boldsymbol\sigma)/2$.

For the joint spectral measure $\mu_v$ of $H,\mathbf P$
on $v$ the span of $e^{-lE-iy\cdot p}$ with $l$ a
nonnegative integer and $y$ real is dense in
$L^2((1+E+|p|)d\mu_v)$. Indeed an orthogonal element
times this weighted measure is a finite complex measure
by the smooth translation domain. Fourier uniqueness
at fixed $l$ and polynomial approximation on $[0,1]$
in $e^{-E}$ give zero on every rectangle. Test the
positive inequality on that span, then pass by Schwarz
in the weighted norm to all indicators. A countable
dense set of $n$ gives $E\ge|p|$ almost everywhere.
By density the projection onto the complement vanishes
on the full space. This is the [full cone argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/fullcone.md),
now including products mixed between distinct kinetic
summands. With zero Lie algebra only the flat unit
sector occurs and all generators are zero.

## Closed rows and common domains

The core $\mathcal D_0$ is a core for every $H^s$,
$s\ge0$. Approximate the input of a fixed positive
heat operator in norm, then decrease its time in
the graph norm. For the closures of both rows one has
$$
 \|Q_\xi v\|^2+\|Q_\xi^\dagger v\|^2
    =\langle H+n\cdot\mathbf P\rangle_v
    \le 2\|H^{1/2}v\|^2,\qquad v\in D(H^{1/2}).                    \tag{2}
$$
Here the middle expression is a quadratic form.
If $v$ belongs to the Hilbert adjoint of the first
row, commuting heat on the original core gives
$Q_\xi^* e^{-sH}v=e^{-sH}Q_\xi^* v$. For $s>0$
the input is already in the other closure by (2).
Taking $s$ to zero proves equality of the latter
with the Hilbert adjoint. The same proof applies
to Hermitian sums and imaginary differences, which
are essentially self-adjoint there.

Both-entry heat leaves each closed graph invariant,
hence reducing by self-adjointness. Both signs of
spatial translations preserve these graphs. On a
bounded-energy slice the operators are bounded and
commute with the joint projections. Denote a closed
row by $X$, the energy projection through $L$ by
$P_L$. Its exact domain is
$$
     D(X)=\{v:\sup_{L\ge1}\|X P_L v\|<\infty\} .                    \tag{3}
$$
Indeed the norm squares increase with orthogonal
increments, giving graph convergence for every
vector on the right. The other inclusion follows
by reduction. The argument also applies to the
form-adjoint row. From (2) the rows map
$D(H^{s+1/2})$ continuously to $D(H^s)$ in graph
norms. Two unit rows cost at most $2\|Hv\|$ on
$D(H)$, so (1) holds there. Put
$\mathcal D_\infty=\bigcap_{k\ge1}D(H^k)$.
All rows and momenta preserve this dense space.

Tracing (1) on heat-regularized vectors gives
$2H$ and identifies the common kernel with the
translation invariants, using the cone and (2).
The restriction to a single current orbit agrees
with the original single-field computation by
the same heat approximation on its reducing
subspace. The normalization in [the current
prescription](line.md) multiplies each row and
its Hilbert adjoint by $\sqrt2$, so (1) acquires
the factor two on the mixed right side. No
rescaling is made on the translation action.
