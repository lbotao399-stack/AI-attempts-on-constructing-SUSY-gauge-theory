# A uniform contraction for repeated adjoint rotations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **59a83ec706e6ebdb779475e105e82b3679de1201**.

Retain the massless SU(2) adjoint Majorana half-overlap, periodic
gauge links, four antiperiodic spin axes, fixed smooth collar, zero
angle, trivial imposed center, positive exponent, fixed orientation,
all saturations and one original signed vacuum division. Use the
increasing schedule with its almost-every-coupling and zero-energy
selections. Take the cutoff limit at fixed selected period first.
Keep the assumptions of the cited estimates, including the
[November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, Proposition 118.6 and Lemma 118.7, pp. 954–955, and the
remaining hypotheses in §§118–120.

* [Conditional §§1–3](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Fourier §2](overlap_division_fourier_dec25.md)
  **09baae0e88e4283b77593fab9511b444aa374ec3**.
* [Segment §§1–2](overlap_division_passage_dec24.md)
  **3bd287a89c41638c7a064e2696c8ba85c6715346**.
* [Schedule (1)–(6)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Passage §§1–2](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Geometry §§1–2](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.

## 1. Several transports with shared links

Fix a bounded number $k$ of oriented, coordinate-monotone paths in
the common lift. Empty paths are allowed. On each color slot use
the real orthogonal adjoint representation of SU(2). Spin transition
signs are fixed scalars and remain outside this calculation.
For one portion of the paths write $T$ for the tensor product of
the corresponding ordered rotations. In this portion a path traverses
a given geometric bond at most once. For a positive reference
orientation of each used bond $e$ put

$$
 \sigma_i(e)=
 \begin{cases}
  1&\text{forward use on path }i,\\
 -1&\text{backward use on path }i,\\
  0&\text{no use on path }i .
 \end{cases}
$$

Call the distinct nonzero columns $\sigma(e)$ the patterns.
Partition the nonempty paths by equality of the entire signed rows.
Two members of one class have the same oriented chain of edges.
Indeed the directed edge set of a nonempty simple open path has
one initial vertex and one outgoing edge at every vertex except
the last. Thus they read the same ordered group product. Empty
rows need no identification. Use the orthogonal projection $P$
obtained by an independent probability Haar integral per nonempty
class, using **one common rotation** on all its slots. It acts by
identity on empty slots. This definition gives, for every link choice,

$$
                 TP=PT=P .                                         \tag{1}
$$

This also holds for a subportion cut by the same coordinate layers
on every path, even if two classes join on that subportion. The
classes for $P$ are the original ones. A singleton active class
makes $P=0$. The projection of two identical adjoints on their
joint invariant space has rank one. In particular identical paths
cannot be replaced by independent Haar variables.

Choose one bond per pattern. Condition on all other links. For
the chosen ones use the independent successful gauge chart laws
of Conditional (2) and Schedule §3. Disjointness of the affected
windows and the segment exclusions used for this choice are proved
in [the application](overlap_breaking_rays_layers_dec28.md).
The Majorana amplitude will be treated separately. Let $\beta$
be the fine inverse coupling and $j=J_N$ the schedule index. As in
Schedule, constants at fixed $j$ and their fixed products and
reciprocals when positive are included in the delay estimates.

The conditional gauge mean $\overline T$ satisfies

$$
               \|\overline T(1-P)\|\le 1-c'_j/\beta .               \tag{2}
$$

The strictly positive constant is uniform over the other links,
the lengths of the paths, the selected positions and the order of
uses. It can depend on the fixed bound on $k$.

## 2. Uniform derivative bound from below

Use the orthonormal three generators of the gauge inner product
$-\operatorname{Tr}(XY)/2$. At a chosen bond, vary its argument by
left multiplication by $\exp(tX)$. For a forward traversal the
right logarithmic derivative $T^{-1}\partial T$ in the corresponding
slot is the infinitesimal adjoint action of a conjugate of $X$.
For a backward traversal the sign reverses because
$(\exp(tX)g)^{-1}=g^{-1}\exp(-tX)$. Within one class the conjugating
element is the same. In the direct sum of one Lie algebra per active
class the derivative before applying the tensor representation is

$$
         X\longmapsto
          \big(\sigma_i(e)\operatorname{Ad}(h_{i,e})X\big)_i ,        \tag{3}
$$

where $i$ now ranges over one representative per class. Each
$h_{i,e}$ is a group element. We may allow independent choices
of all these elements.

The images in (3) generate the full direct sum. Every projection
onto one factor is onto. For two factors the possible proper
subalgebra projecting onto both is the graph of an automorphism.
Indeed the kernel in either factor is an ideal of that factor,
hence either zero or the entire simple algebra. If the supports
differ, some image has just one of the two entries nonzero.
If they agree, some signs differ. The resulting putative
automorphism would be $-\operatorname{Ad}(h)$ for some $h$.
It fails to preserve the bracket, since

$$
 [-\operatorname{Ad}(h)X,-\operatorname{Ad}(h)Y]
       =\operatorname{Ad}(h)[X,Y] .
$$

Thus every two-factor projection is onto. Induct on the number
of factors. With the projection onto the first factors full,
the kernel in the last factor is an ideal. If zero, the last
factor is a surjective homomorphic image of the earlier direct
sum. The commuting summand images are ideals of the image.
Exactly one can be nonzero by simplicity and the zero center.
This contradicts the corresponding two-factor projection.

If every first derivative annihilates a vector, so does the
generated Lie algebra in the tensor representation. Connectedness
of SU(2) makes that vector invariant, hence in the range of $P$.
Conversely (1) gives this kernel. For unit vectors $u$ in its
orthogonal complement, compactness in the independent $h_{i,e}$
and in $u$, and finiteness of pattern systems at fixed $k$, give

$$
 \sum_{\substack{e\\\mathrm{selected\ bonds}}}
 \sum_{\substack{X\\\mathrm{orthonormal\ generators}}}
                 \|(\partial_{e,X}T)u\|^2 \ \ge\ c_k>0 .            \tag{4}
$$

A zero-dimensional complement needs no estimate. The first two
derivatives in the selected variables are bounded by a constant
depending only on $k$. In the product rule each derivative meets
at most $k$ factors and all unvaried matrices have norm one.

## 3. Successful mean and the derivative cost

Use the ball minorant of Fourier §2 about the minimizing link in
each successful chart. With the bound $3^k-1$ on the number of
chosen links one can take a common minorizing product probability
of weight $c'_j>0$ supported on the product of exponential balls
of radius $\delta_j/\sqrt\beta$. Take uniform Euclidean balls in
the left Lie algebra coordinates by decreasing the minorant.
Both the reciprocal weight and $1/\delta_j$ cost fixed powers of
the chart constants. On this product, each coordinate is centered
with variance $\delta_j^2/(5\beta)$ by radial integration in three
dimensions. For a unit $u$ as in (4), the linear term in $Tu$
therefore has squared centered norm in $L^2$ at least
$c_k\delta_j^2/(5\beta)$. The centered Taylor remainder has
$L^2$ norm at most $C_k\delta_j^2/\beta$. The conditional variance
is at least the weight times the variance on the product minorant,
by minimizing the mean squared distance to a constant. Hence

$$
 1-\|\overline T u\|^2
     =\mathbb E\|Tu-\overline T u\|^2\ge c'_j/\beta .
$$

Here the expectation uses only the successful gauge links.
This proves (2) after decreasing $c'_j$.

For a single chosen variable, holding the others fixed or
integrating a subset against their successful laws preserves
the uniform first derivative bound. For this matrix $O$ the
two-copy proof of Segment (2) therefore gives, for the normalized
chart density $p$ and a differentiable coefficient $F$,

$$
 \int (O-\overline O) Fp
    =\int\sum_{\substack{1\le l\le3\\\mathrm{chart\ directions}}}
                      K_l\,\partial_l F\,p,\qquad
                   \sup\|K_l\|\le C'_j/\beta .                     \tag{5}
$$

In that proof the numerator difference of $O$ costs $C_k$
times chart distance. The same line integral for $F$ and the
same strong convexity estimate apply to the full chart. There is
no derivative of its boundary. The formula holds entrywise, with
dimension bounded by $3^k$. Telescoping over the at most $3^k-1$
variables gives one all-mean term as in (2) and single derivative
terms with total cost at most $C'_j/\beta$. Each difference
annihilates $P$ on both sides by (1). This calculation does not
require the chosen occurrences to have a common traversal order
on the different paths.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
