# Complete breaking products with a single joint contact rule

OpenAI Codex, 2027-01-01. E07.1 and E08.1, also the estimate
for E12.1. Compare the [elementary count](../../research/overlap_adjoint_20261205/overlap_edge_defect_dec23.md),
[tree cuts](../../research/overlap_adjoint_20261205/overlap_repeated_endpoints_dec23.md),
[two subset sums](../../research/overlap_adjoint_20261205/overlap_repeated_prescription_dec23.md)
and [repeated bound](../../research/overlap_adjoint_20261205/overlap_repeated_bound_dec23.md).
Here a gluino paired to one breaking may itself carry the moving
colour. A **single** subset sum accounting for this possibility
will keep the elementary equation-only correction unchanged even
on the subfamily with one breaking and arbitrary ordinary rows.

## 1. Insertion

Use [products §§1–4](products.md) on its sequence including
the lower endpoint $m=\beta^{-1/8}$. Allow the difference
vertices of [differences](differences.md), with original or common
returns in complete assignments. In any fixed order include
$r\ge1$ insertions $a^{-1/2} B(x)/g$. Exactly by [ward §4](ward.md)
the full breaking before inserting this factor is
\[
 B=-\partial^c_\mu S_\mu-\gamma_\mu E_\mu^a\lambda_x^a
 +2G_x^a(D_m\lambda)_x^a
 -\tfrac{g^2}4\sum_{\mu,a}\gamma_\mu\lambda_x^a
       [\lambda^T C(\mathcal X_\mu^a D_m)\lambda] .                  \tag{1}
\]
The centered difference is in fine steps. $E$ includes the
convolution, both oriented derivatives and the incoming rotation.
$G$ is the Clifford contraction of the **traceless** clover.
Use the original operator at the original mass, including $1-m$
in each gauge derivative of the sign term. Expand (1) in one
or three slots at the anchor $x$ even for off-site arguments.
No fermionic reconstruction is made on these original fields.

Write $k$ for the number of equations, $Q$ for all other
gluino labels outside (1), $H$ for total stencil order and
$n$ for the number of independent arguments. We will give a
finite sum of contact terms, each before the remaining field
integral, such that the result with those additions satisfies
\[
 |H_{B^r}|\le(C g^r\mathbf1_{k=Q+3r}+C a\beta^D)
             \|h\|_\infty\|\Phi\|_{C^M},\qquad
 M=128(n+k+Q+H+3r+1)^2 .                                           \tag{2}
\]
The support and orders are fixed. Constants are uniform over
the displayed thermal sequence and mass interval. The original
reading equals the extended result minus the nonempty terms.
The unsubtracted singularities are calculated in [poles](poles.md).

## 2. Isolated colour lines

For the six-run paths in products §1, a single adjoint endpoint
more than $100P$ lattice steps in maximum distance from all
other endpoints and grid vertices has integrated size at most
$C\beta^D e^{-c\beta^2}$ at fixed positions. Allow a fixed
number of other such paths and terminal observations, arbitrary
bounded position masks and finitely many local multipliers on
balls of radius $C\beta^6$ with polynomial second moments of
their product. The statement concerns a single use of the
specified endpoint's transport. Other short factors are included
in the multipliers.

To prove this, omit the last two runs of every path. In each
cell the initial $y,z,x,t$ paths lie on a rooted tree since
one recovers the predecessor by decrementing the last nonzero
coordinate in that order. Include the axis paths to grid
neighbours as leaves. Distinct cells use disjoint positive
bonds. For the given endpoint let $d$ be its path length,
also the sum of its coordinates. Its omitted tail has length
at most $2P$, and $d>100P$. On the path between depths
$d-10P$ and $d-8P$ take a straight cut of length $\ge cP$
avoiding all local balls, branch points, turns and endings.
This is possible since there are boundedly many of each
and $\beta^6=o(P)$. Another omitted tail cannot touch this
band on the path by the separation of endpoints. Every other
path through this cut continues in the initial tree through
depth $d+8P$, since otherwise its endpoint would be within
$30P$, even including its omitted tail. On these continuing
branches choose outgoing cuts in a common depth interval
inside $[d+4P,d+8P]$, again of length $\ge c'P$ after all
exclusions. They are near enough to the specified endpoint
to avoid every other omitted tail, and beyond the specified
path. Use staggered subintervals for distinct branches as in
differences §3. Each outgoing cut is reached through the
incoming one by uniqueness of predecessors. Every path using
the incoming cut except the designated one uses just one of
them, including grid products.

Use replacement §6 on all these intervals by telescoping.
Each new argument is exterior to the next replacement.
Absorb the entire common prefix at each outgoing cut by left
invariance of its fresh Haar argument. All dependence on the
incoming fresh variable now occurs in one adjoint entry. Its
mean is zero. This proves the estimate, even at an endpoint
on the middle of someone else's path.

Consequently join moving endpoints within $100P$. Call a
connected group attached if it lies within this distance of
a fixed endpoint or grid vertex at some member. Once one
site is given, all others have only polynomially many choices.
Even the first has this property on attached groups because
the number of fixed endpoints and grid vertices on the
enlarged support is bounded. An unattached singleton is
negligible. The remaining placement cost, apart from powers
of $\beta$, for weights $a^{w_i}$ is thus $a^{\sum w_i}$
for an attached group and $a^{\sum w_i-4}$ otherwise.

## 3. Finite sum

Label the slots of (1) as well as all spectator slots.
Allow a partial matching $L$ with two kinds of edges, disjoint
on slots. Field edges join two nonequation slots except for
an internal pair at one breaking. Mixed edges join an equation
to a nonequation slot. For a field edge insert products (2)
on the actual endpoints with the row matrices. A mixed edge
in equation-first order uses the exact site delta, its original
path and $-C^{-1}$ before the slot's spin map. Bring pairs
to the front with the exterior sign and keep the remaining
word in order, with the original quadratic correction on
the remaining equations. Retain all weights exactly once.
On each breaking incident to $L$ use the polynomial of
$\lceil\beta^2\rceil$ sign terms in its $D_m$ and the derivative
of that polynomial in its marked kernel. The other breakings,
the action, the equation operators and their correction stay
exact. The gauge force is always complete.

For **each** subset $F\subseteq L$ define the following
test operator $R_F$, using the original slot labels and only
edges present in $F$. All coefficients, masks and anchors
are held at their actual positions.

1. Use the field graph on vertices, omitting mixed edges
   in this graph. A loop kills $R_F$. In a nontrivial
   connected component write $t,e,z,b'$ for the counts of
   vertices, field edges, local singlet vertices and breakings.
   Use the centroid operation of products §3 with
   \[
          j=3e+2z+3b'+\sum h_i-4(t-1),                             \tag{3}
   \]
   subtracting through $j$ for $j\ge0$ and using identity
   otherwise. There is one exception. A single breaking
   connected solely to elementary ordinary rows uses identity
   regardless of (3). This includes one or several such edges.
   The breaking position is always the anchor.
2. At a completely mixed-assigned differentiated vertex apply
   the remainders of differences (2), with the actual signed
   stencil. In the common version the change from independent
   to common colour factors is part of this same operator on
   coefficient tensors, acting only on a complete assignment.
   More precisely each occurrence of $R_F$ multiplies the
   pairing factors of $L$ with this substitution made on the
   complete vertices of $F$. This never requires an inverse
   of a component of a colour tensor.
3. Include these moving marks on independent arguments.
   Every explicit curvature and every curvature left by a
   fully mixed-assigned decorated vertex has weight exponent
   two. Move all of that vertex's identified equation arguments
   with its own argument by the chain rule. For a breaking
   with just one incident mixed edge and **no field edge**,
   mark that equation with exponent one. For a breaking with
   just one incident field edge to an elementary ordinary
   row and **no mixed edge**, mark that ordinary argument
   with exponent two. Require either such mark to be within
   $\lceil\beta^7\rceil$ of its breaking. Keep the anchor
   fixed. A newly incident edge may thus remove a mark.
4. Join the marks at maximum distance at most $100P$. For
   each connected component with at least two marks containing
   a mark from a breaking, let $w$ be the sum of its exponents.
   If $w\le4$ subtract the centroid Taylor polynomial through
   degree $4-w$ on these mark arguments. Use identity otherwise.
   Count one position per mark even with coincident sites.
   Pure curvature components always use identity.

These test operations act on disjoint variables. In particular
the ordinary argument in rule 3 belongs to the exception in
rule 1. Use on $L$ the operator
\[
                  \sum_{F\subseteq L}(-1)^{|L|-|F|}R_F .            \tag{4}
\]
The empty term retains the original insertion. At one breaking
with just equations and elementary ordinary rows, (4) vanishes
for **every nonempty** matching. Indeed (3) is negative on
ordinary pairs, all field edges at the breaking belong to
the exception, and it has at most one mark. There is no Taylor
operation on that subfamily, at any degrees. At zero breakings
the sum agrees with products and differences, since rule 2
depends only on full mixed assignments at the appropriate
vertices. Its mixed subset sum on such a vertex gives zero
on a proper nonempty selection and the new term minus the
old one on a complete selection.

## 4. Locality, consistency and cancellation

Each new field edge has range $C(\beta^5+H)$ from the actual
anchors by the polynomials used. Mixed edges at a breaking
have range $C\beta^2$ and those at other vertices have only
their stencil offsets. The proximity components and all
shifted jet arguments move by at most $C_n a(P+H)$ on the
physical lift. Only the prescribed exterior paths remain.
If a selected edge cannot change any subset operation it
cancels against its omission in (4). A nonempty term is
therefore supported at a collision, and operations on separated
groups factor since both kinds of graph split. This holds
for the jet evaluations on tests supported away from the
added diagonals as well.

Keep labels, transports and deleted slots as in products §3
when composing prescriptions. A polynomial already substituted
is unchanged by substitution. Use the same rules on available
slots, counting complete assignments against the original
list. Allow arbitrary subsets of eligible pairs and proximity
connections. For each such choice the entire operation $U$
before the last equation correction is identity plus an
operator lowering the remaining slot count by at least two.
Use $\sum_{j=0}^{\lfloor(k+Q+3r)/2\rfloor}(1-U)^j$ for its
inverse. Between two choices apply $U'U^{-1}$. The chain of
changes telescopes in any order with the same endpoints.
Differences involve a new edge or a changed proximity group,
with unchanged separated factors canceling by factorization.
The range stays bounded by the preceding one times a fixed
order constant. This construction composes jets in the
specified order on shared variables. Signed pair movement
respects exterior permutations and the real test operations
commute with conjugation.

For the estimate only, finish all mixed pairs by the exact
equation identity, then all remaining pairs by the skew
covariance. Do not drop an internal pair in (1). Replace
untouched kernels and remaining covariances by their indicated
polynomials. As in forces §1 these replacements cost less
than every power of $a$ in total. Indeed all physical factors
and site counts cost $e^{C\beta}$, the errors are polynomial
times $e^{-c\beta^2}$, and all marked gauge factors have
polynomial joint moments by replacement §5. The actual force
is unaltered. At fixed final pairing let $G$ denote all edges
except internal breaking pairs. All choices $L\subseteq G$
have the same full exterior sign. The total operator is
exactly $R_G$ since each $R_F$ has multiplicity
$(1-1)^{|G|-|F|}$. This cancellation applies to the common
return coefficients also since any complete assignment in
$F$ is present identically in every such $L$. It retains
one-hit cubic minors and all direct interbreaking pairs.

## 5. Estimate at arbitrary degrees

In the final graph at a spectator with $l$ remaining field
edges and $s$ decorations the assigned equations give a site
power $a^{4-3l/2-2s-h_i}$. At a breaking with $q$ mixed hits
and $l$ intervertex field edges, $q+l=1$ or 3, with an internal
pair allowed in the first case. The power is
\[
 a^{-1/2+3q/2}=a^{4-3l/2-3(3-q-l)/2}.
\]
All local indices and offsets have only polynomial cost.
Place first all nontrivial field components outside the
exception in rule 1. Each has one free anchor costing $Ca^{-4}$
and polynomially many relative positions. Its total power
is at least $-j$ in the exponent, by $2e=\sum l$ and $s\le1$
at each singlet. For $j\ge0$ the Taylor remainder gains $j+1$
powers, up to a polynomial. Thus every such component gains
at least one power, even on partly assigned vertices.
This includes ordinary pairs, which already gain one.
Include all their paths among the fixed paths of §2.

For a breaking left out of this count let $p$ be the number
of ordinary partners in its exceptional component, zero if
isolated. Its weight including these partners has exponent
$-1/2+3q/2+5p/2$. If $q+p=3$ this is $4+p$. Place this
anchor at cost $Ca^{-4}$, with only polynomially many offsets,
and add the paths to the fixed list. Thus $p>0$ gains a power.
If $q+p=1$ the exponent is one for $q=1$ and two for $p=1$.
In either case there is exactly one transported colour
endpoint, at the mark of rule 3. The anchor is within the
stated range after the polynomial replacements. The internal
pair of a cubic still costs at most a polynomial. All other
vertices are fully hit. They give bounded $a^4$ sums (including
any shifted vertices after (2) of differences) or single
curvature endpoints with weight $a^2$ by invariance. A
comparison return after a complete hit has only local short
matrices because the common anchor rotations cancel. Original
returns in this count are fixed paths once those sites are
placed.

Use §2 on the remaining moving endpoints. All nonnegligible
attached groups gain at least one power. Each unattached
group is an entire proximity component with at least two
marks. A pure curvature component has $w\ge4$. A group with
a breaking mark at $w>4$ gains a power directly. At $w\le4$
its remainder gives $(C aP)^{5-w}$, hence a net gain of one
power also. All other factors cost at most a fixed polynomial.
The sum of the field jet orders plus remainders is bounded
by $3(Q+3r)+3n+H+n$, and the mark orders by $3n$. The
stencil remainders need at most $H$ more. The norm in (2)
also covers one derivative for quadrature and the doubled
lists in differences §3.

The only case still to bound has every breaking fully hit
on a cubic, and every other slot hit by an equation. In
particular $k=Q+3r$. The net prefactor left after the
$a^4$ sums is $(g/4)^r$. At each anchor the sum of absolute
coefficients of the marked kernel over both free indices
is bounded by a constant by forces §1. No propagator remains.
Fix all anchors except the transported clovers. The remaining
test and its needed clover derivatives are uniformly bounded
after the mixed test remainders, and all the fixed matrix
products have bounded entries. By products §4 at doubled
clover degree the clover sum has bounded second moment,
uniformly at the fixed anchors. Cauchy–Schwarz in the
original probability, followed by the bounded free sums,
now costs a constant. More explicitly the coefficient bound
used before summing kernel indices can be taken independent
of the links by the absolutely summable exponential envelope
in forces §1. Thus no polynomial multiplies $g^r$. This
proves (2), including arbitrary unsaturated contractions.
