# Joint law of long segments

## Single traversal in the physical integral

Use the [local window](planes.md) with $\alpha^{-1/8}\le m\le1$.
Inside a compact physical lift the projected links in $F=G/H$ are
flat. Write them as $f_x f_y^{-1}$ on the link transporting $y$ to $x$.
The vertex variables can be sampled as independent uniform elements of
$F$ by including a common uniform right multiplier. Indeed arbitrary
site changes lift to $G$, and their left action is transitive on those
flat arrays. A section of the component map is only used to change
frames. It need not be a homomorphism. In these frames all interior
links belong to $H$.

Suppose an observable depends on a straight run of
$\lceil\alpha^7\rceil$ bonds through an ordered product, with each
selected bond traversed once, possibly inverted and with exterior
multipliers interposed. Allow arbitrary repetitions of the resulting
product. In the simultaneous limit the product can be replaced, to
error $C/\alpha$ in variation, by independent Haar in its component.
Other readings can use every unselected link. For dimension zero this
holds exactly. Here is a volume-independent proof for positive dimension.

Choose $q=\lceil\alpha^2\rceil$ bonds separated by
$\lceil\alpha^4\rceil$ in the run. At fixed other links the allowed
tuples form a product, and the component of each is fixed by any one
incident face. The gauge density factors. For the sea, put
$A=1-D_m^*D_m$ and $l=\lceil\alpha\rceil$. Then

$$
 \log p_m=-\tfrac14\sum_{\substack{h\ge1\\\mathrm{log\ series}}}
                  \operatorname{Tr}(A^h)/h,\qquad
 0\le A\le(1-m^2)1.
$$

For two admissible tuples $\|\Delta H_W\|_1\le Cq$ by rank.
In the [binomial sign](finite.md) insert this difference once at
every possible position of a power between the two endpoint kernels.
This gives $\|\Delta D_m\|_1\le Cq$ and a trace norm tail
$Cq(l+1)(97/98)^{l-1}$ beyond degree $l$ in the squared kernel.
For the log tail the difference costs $Cqm^{-2}e^{-l m^2}$.
Through order $l$ telescope the powers first, replacing the single
trace norm difference and all other operator norm factors by their
sign truncations. The error is bounded by a polynomial in $q,l$
times $e^{-cl}$. Both errors are $o(\alpha^{-2})$. The remaining loops
have length at most $4l^2+2l$ and meet at most one selected bond.
Subtract their value at an admitted tuple. Thus the conditional
probability differs in variation by $o(\alpha^{-2})$ from a product
with individual additional log factors $b_e$. For a single change
the trace norm bound is linear in link distance. Integrating the log
determinant on the matrix segment, whose real part is at least $m$,
gives

$$
 |b_e(U)-b_e(V)|\le C\,\operatorname{dist}(U,V)/m+o(\alpha^{-2}).
$$

The segment is used only for the two endpoint matrices. No extensive
log error has been discarded.

Call a bond good if all six staple centers lie within a sufficiently
small fixed distance of the first. This is exterior measurable.
All candidates in the support then lie in a common chart by the
collar. The sum of squared chords weighted by the $K$ of each block
has a unique local minimum there and a uniform positive Hessian on
the small ball, by the metric at coincidence and compactness of the
weights. Shrink the good tolerance so that the minimum has the
$\alpha^{-1/2}$ ball in a strictly positive collar for every staple.
Gaussian integration, the preceding variation estimate and
$\alpha^{-1/2}/m=o(1)$ bound the single density above by
$C\alpha^{d/2}$ everywhere and below by $c\alpha^{d/2}$ on that
ball. A failed test forces an incident chord above a fixed threshold
on the actual configuration. The [face bound](planes.md) and Markov
give probability $C/\alpha$ or less for fewer than $q/2$ good bonds.

For mean-zero $f$ in Haar $L^2(H)$, let $L_u$ be left translation
and $T$ its average in a good law $\nu$. Write $g=\alpha^{-1/2}$.
Intersecting translated balls gives

$$
 \|f\|_2^2-\|Tf\|_2^2
 =\tfrac12\int\|L_u f-L_v f\|_2^2\,d\nu(u)d\nu(v)
 \ge c\,\operatorname{av}_{w\in B_{g/2}(1)}\|L_w f-f\|_2^2 .
$$

For any element within $g/4$ of one, split it into $w$ and the
remaining factor and average $w$ over $B_{g/4}(1)$. Bounded ball
volume ratios bound its squared translation difference by a constant
times the last average. Every element of the compact connected group
is a product of at most $C/g$ such elements along a shortest geodesic.
Telescope, square and integrate in Haar to bound $2\|f\|_2^2$ by
$C/g^2$ times the average. The step contracts by $1-c/\alpha$.
Inverses, translations and component conjugations preserve the
argument in a bi-invariant metric. One good density has norm at most
$C\alpha^{d/4}$, so the product error on the good event is at most
$C\alpha^{d/4}e^{-c(q/2-1)/\alpha}$. Adding both exceptional errors
proves the assertion.

## A common graph

On each affine line choose the unit direction with first nonzero
entry positive and the point nearest the origin as parameter zero.
Use ticks of separation $\eta=1/\lceil a^{-1/4}\rceil$, nearest-site
rounding with one tie rule, and increasing-axis runs between rounded
ticks. Attach an endpoint to its preceding tick by the same ordered
runs. A segment uses the inverse start connector and the forward end
connector. Reverse by inversion. Every subdivision cancels connectors
exactly. On an axis between sites this is the exact straight product.

Split the finite graph at coincident and crossing endpoints and
overlaps. Each distinct nonempty straight interval has an interior
piece separated from all other intervals. Its tick path lies within
$C\eta$ of the line and has there a monotone private run of at least
$\eta/(2a)-2$ links, longer than $\alpha^7$ eventually. Replace
successively by the preceding result. Thus the joint law in variation
has the following limit.

1. Choose independent uniform $f_x$ on the distinct vertices.
2. Given them, choose independent Haar in the coset $f_x f_y^{-1}$
   per oriented fundamental interval transporting $y$ to $x$.
3. Form every requested ordered product, using inverses for reversed
   intervals and one for a degenerate interval.

Here and below Haar in a coset is the translate of probability Haar
on $H$. The conditional comparison was integrated over exterior
links, so a rare component sector need not have an individual lower
partition bound. This rule preserves convolution under subdivision.
In particular it does not assign an independent component to each
edge of a loop. The error for every bounded Borel reading is at most
$C_{\rm graph}\|\cdot\|_\infty/\alpha$.

## Rays and ternary cells

Transport a fixed color row from its anchor to a site of physical
position $X$ by dividing the segment into $1/\eta$ equal parameter
steps, rounding and using the same ordered runs, with the spin sign
of the lift. Repeated rays use the same path. Also allow a finite
nested grid of widths $1/(32\cdot3^k)$ with common origin and
[centered paths](block.md) read from largest to smallest ternary
place. Each digit uses the four positive runs to the center and then
the signed displacement to the digit, all in axis order. Straight
prefixes between cell corners are part of the graph. For the row
$h_i(x)$ use the transpose adjoint transport of the anchor vector,
or one of the [two local columns](planes.md). For bounded piecewise
$C^1$ profiles $b$ on the common cells define

$$
 K_{ij}(b)=a^4\sum_{\substack{x\\\mathrm{sites}}}
                   b(ax)\,h_i(x)\cdot h_j(x).
$$

The limiting reading integrates $b$ against the following entries
in the graph variables and the same vertex frames. Include all fixed
anchors among those vertices. The error tends to zero in $L^1$ of
the original gauge law before replacing the graph distribution.

* Two local entries use the type and plane matrix of planes.md.
  Equal rays use the color metric. Two centered trees have the same
  suffix from the smaller cell and give the adjoint of the remaining
  fixed connector between corners, with the proper orientation.
* For unequal ray anchors, or a ray and a tree, transport only the
  central parts between anchors by the component action. Explicitly
  use $\operatorname{Ad}(\hat f_A)\Pi_{\mathfrak z}
  \operatorname{Ad}(\hat f_B)^{-1}$ between their vectors for the
  trajectory from $B$ to $A$, where $\hat f$ lifts a component and
  $\Pi_{\mathfrak z}$ is the metric projection to the Lie algebra
  center. The lifts cancel on that subspace. A central component
  transport is already exact at finite cutoff.
* A local column against any transported row gives zero.

For the local entries freeze $b$ in a box at cost $O(aL)$ in
the averaged norm. Discard boundary boxes along cell faces using
the deterministic $C\alpha$ squared cap and volume fraction $O(aL)$.
The omission bounds and the empirical moments give the conclusion,
since the exceptional probability times $C\alpha$ tends to zero.
For the central part of a transported row the color in each box
frame is constant, so apply the first moment bound in place of the
second. Fixed connectors need only the $O(a)$ quadrature error.

For the remaining terms first clip any linear column at
$C_1\sqrt\ell$ radially, costing $o(1)$ by the length excess.
Square the averaged reading, at positions $X,X'$. For almost every
pair a noncoincident ray at $X$ has a private interval away from
the other rays, clovers and trees. Indeed coincidence on a line
is a null condition and each infinite tree path is a countable
union of axis segments and the limiting endpoint, compact by the
geometric tail. At a generic endpoint the ray is nonaxial. The
lattice run exists eventually by positive separation.

For a tree against a local column the centered path need not be
monotone. Almost every $X$ has infinitely many places with
four-digit $(2,2,2,2)$, by independence of the ternary places.
At such a place of physical step $u$, take the first run **out of
the center**. Its three transverse coordinates are all $u$ modulo
$3u$. No earlier larger-scale run can meet its interior. This digit
is monotone, and all subsequent digits stay in the child cell
beyond the run. By Fubini $X$ is a.e. off the compact tree ending
at $X'$. Choose the digit sufficiently late to avoid that tree
and both local clovers, then fix it before taking the cutoff limit.
An interior subinterval supplies the required private run also
for the descending centered rule.

In the component frames the average of $\operatorname{Ad}H$ is
exactly $\Pi_{\mathfrak z}$ by orthogonal projection onto the fixed
vectors. A single traversal therefore annihilates the remaining
semisimple entry at cost $C\ell/\alpha$ for each generic pair.
The unconditioned second moment of a local column is bounded at
each site, and at most one occurs per endpoint here. Schwarz
dominates the integrand uniformly. Integrate lattice step functions
on the fixed compact set and apply dominated convergence. This
proves the claimed $L^1$ statement uniformly on a bounded profile
ball. Any bounded graph multiplier is then allowed in the error.

