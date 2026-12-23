# Six clovers, gluinos and equations with a common Wilson cell root

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D01–D04 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
Keep [the joint limit (1)](wilson_magnetic_cells_target_dec23.md)
and [the spectator estimate (1)](wilson_magnetic_spectators_dec23.md).

## 1. Physical test family and result

Use the original signed Wilson–Majorana law with $Z_1$,
$a=(36b)^{-1}$, $b=3^{5j}$, $N=36\cdot3^{6j}$,
$\beta=4/g^2=4\log N$ and $|m|\le1/2592$. The sites
have short periods $N$ and a designated spatial period
$L$ in $x$. Take $L=N$ when $Z_2/Z_1\le2$, or the
arbitrarily long allowed cylinders throughout this mass
cap. Use the same geometry for every field in a word.
Partition into cells of side $b$ in **all four axes**,
with roots on $b\mathbb Z^4$ in the lift. Each cell
uses a single lower corner as color frame. From there
move along $x$, then $y$, then $z$ on the initial slice,
then in time at that spatial site. Denote the adjoint
transport to the corner by $R_v$ at site $v$. Use the
original spin signs on both odd rows.

Take a smooth joint compactly supported test $\Phi$ in
the original physical positions. Sum the ordered list
of $k$ equations, $l$ gluinos and $n$ clovers, with
the exact factors at each site
$$
       a^{3/2}R_v(D_W(m)\lambda)(v),\qquad
       a^{5/2}R_v\lambda(v),\qquad
       a^2 R_v F_p(v)/g ,
$$
using any spin and color components, and each $p$ any
of the six positive planes. Keep the negative exponent,
original charge division and just the equation–equation
subtraction in [critical products (3)](wilson_critical_products_dec21.md),
blob **a71f928510b93ca042d71b72a31e3ead6c82b118**.
No terminal link or other gauge tests are added.
Denote the normalized reading by $\mathcal I(\Phi)$.

The answer $\mathcal J(\Phi)$ is zero unless $k=l$ and
$n$ is even. In that case use [raw hierarchy (4)](wilson_raw_hierarchy_dec22.md),
blob **b355ea220a50f90b3e75e1b8234eab6e4d9ee00f**, with
the following pair entries.

* Each equation and its assigned ordinary partner contribute
  $C^{-1}$ in the given spin order times the inverse adjoint
  metric entry. The sign of the complete matching is
  $(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ for partner
  permutation $\pi$.
* Each clover pair contributes its inverse adjoint metric
  entry times the integral of [mixed (5)](wilson_magnetic_mixed_dec23.md)
  with displacement zero. Thus different positive planes
  give zero. For spatial momentum $r$ put
  $u_i=4\sin^2(r_i/2)$, $u=\sum_{i\ {\rm spatial\ axes}}u_i$.
  The two diagonal entries per color are
  $$
  \begin{aligned}
   K_1(0i,0i)
      &=\int_{[-\pi,\pi]^3}\frac{\sin^2 r_i}{u}
                                          \frac{d^3r}{(2\pi)^3},\\
   K_1(ij',ij')
      &=\int_{[-\pi,\pi]^3}
       \frac{(u_i+u_{j'})\cos^2(r_i/2)\cos^2(r_{j'}/2)}{u}
                                          \frac{d^3r}{(2\pi)^3}.
  \end{aligned}                                                     \tag{1}
  $$
  Here $i\ne j'$ and the value assigned at $u=0$ is zero.
  Both are strictly positive, respectively below $1/3$
  and $2/3$, since the unfiltered fractions have these
  integrals by permutation symmetry and the loss is
  positive on an open set.

For each partner assignment and unordered perfect clover
matching, identify the arguments of every pair in $\Phi$,
integrate with one Lebesgue four-volume per resulting
argument, multiply by the stated factors and sum. Empty
products and the empty pairing have coefficient one.
With $\mathcal T$ the maximum of the sup norms after
applying $(1-\Delta)^4$ in any subset of the original
physical arguments, $\Delta$ the physical Laplacian,
$$
        \boxed{\displaystyle
          |\mathcal I(\Phi)-\mathcal J(\Phi)|
                 \le o_{k,l,n}(1)\mathcal T(\Phi) .}                 \tag{2}
$$
The error is uniform on each fixed support box and
over the indicated masses and lengths. The limit is
supported on pair contacts. In particular (1) is for
vertical relative paths. A claim of the same value for
the interleaved ternary tree would require a separate
argument.

## 2. Removing long shared parts on the insertion

Use critical products (3) before the gauge integration.
For $k>l$ the result is zero. Every surviving assignment
identifies a site of an equation with one of an ordinary
gluino. The two transports and spin signs cancel and
the joint weight is $a^4$. There remain $p'=l-k$
ordinary rows and $n$ clovers with $r'=p'+n$ total
occurrences, with their ordered undivided Majorana
coefficient, including on singular fields. Odd $p'$
gives zero. Treat assigned sites by unrestricted counting
with their $a^4$, which costs a fixed constant. They no
longer carry links. If there are no remaining occurrences
the result follows directly by Riemann summation.

At any fixed positions of the remaining labels keep the
union of their root paths. The path to every visited
vertex is its unique prefix, by the fixed axis order.
Different cells have disjoint internal vertices. Mark
the roots, all target vertices and all branching vertices.
The paths between successive marks are arms. They are
bond disjoint, there are at most $2r'$ nonempty arms,
and each has at most four straight pieces. Repeated
targets require just one mark, keeping the full list of
occurrences there.

For each arm of length above $A_N=\lceil\beta^3\rceil$
choose a straight segment of length at least $c_{r'}A_N$
unused by any clover leaf. Indeed the longest piece
accounts for at least a quarter of the length. Remove
the bounded number of individual bonds in all possible
leaves of the fixed list and take a longest remaining
subsegment. Every use of that subsegment in an insertion
path uses it as a whole. By [strips (1)–(3)](wilson_cell_strips_dec22.md)
replace these whole segments **in the insertion** by
independent probability Haar variables. The error in
the integrated coefficient before site weights is at most
$$
                          C_{r'}\beta^{n/2}e^{-c_{r'}A_N/\beta}.
                                                                    \tag{3}
$$
The estimates there use just the periods, $\beta$ and
spin comparison, valid at these $N$. To see the count,
expand each clover into a bounded number of bounded link
products with its $C\sqrt\beta$ factor. Apply the Fourier
identity there to every selected segment, keeping fresh
variables on the inserted paths. Every term with a nonzero
label on any segment has (3) by the disjoint-segment bound
with all other occurrences still present. No carrier uses
a selected physical bond separately. Fixed-index fermion
rows and the remaining paths have bounded dimensions.
The number of terms outside this finite collection of
Fourier sums depends only on the order. Estimate (3)
is negligible even after summing all positions.

Delete the arms with a fresh variable. In each component
away from the original root the accumulated transport
at its top vertex is an independent Haar rotation, by
the triangular integration in [rotation (5)](wilson_cell_rotation_dec22.md).
For this calculation the physical links remain fixed.
An occurrence retains the path from the top to its site.
A nonroot component containing just one occurrence has
zero inner integral. A component with two gives the
inverse adjoint metric times their dot divided by three.
Rotation here is of the adjoint variables at the ends
of the paths, with no rotation or division of the
Pfaffian at a configuration. At higher degree the
finite rotation tensor is bounded. The component of
the original root gets no free rotation by this argument.

## 3. Counting the surviving sites

Each connected component after deletion has diameter
at most $2r'A_N$ in tree distance. For each nonroot
component containing occurrences take one site freely
at cost $C b^4$. All other sites in it have at most
$C_{r'}(1+A_N)^4$ choices each. Occurrences in root
components have only this latter cost since the number
of large cells touching the fixed physical support is
bounded. If $v'$ is the number of occupied nonroot
components then $v'\le r'/2$. The remaining integrated
words cost at most $C_{r'}\beta^{n/2}$ by strips (1)
with no selected segments, including any bounded
rotation tensors and any remaining paths. Thus the
bound with the site powers is
$$
         C_{r'}\beta^{n/2}(1+A_N)^{4r'}
                b^{-p'/2-2(r'-2v')}\|\Phi\|_\infty .               \tag{4}
$$
Every exponent here uses $a^{5p'/2+2n}$.
Only $p'=0$ with $v'=r'/2$ remains. In particular no
root component is occupied and all the occurrences
are clovers in pairs.

In any pair on different spatial sites, the tree path
between them goes through the initial slice. Thus both
times are within $2r'A_N$ of the lower time of that
cell. This costs an extra $C_{r'}(1+A_N)/b$ in (4).
Discard these terms and, at the same cost, every pair
with its first labeled site within $4r'A_N$ of that
initial slice. Different pairs with the same spatial
site lose three free position choices at cost $C b^{-3}$
times the polynomial in (4). Discard them as well.
The remaining pairs lie each on a distinct vertical
line. Their relative transports are exactly the vertical
products between their times. This cancellation includes
the entire spatial prefix of the actual field.

Partition time into intervals of length $d$ as in
[spectators §1](wilson_magnetic_spectators_dec23.md).
The intervals fit in their cells since $d$ divides $b$.
Discarding pairs split by an interval boundary costs
at most $C_{r'}(1+A_N)/d$ times the polynomial in (4),
by counting the possible first times near boundaries.
This tends to zero. Move both position arguments of the
test to their common spatial site and the first time of
that interval. The cost is at most $C_{r'}d/b$ times
the same polynomial with $\mathcal T(\Phi)$ in place
of the sup norm. The first derivatives are bounded
by this seminorm by the Fourier estimate of raw
hierarchy §3.

## 4. Restore the complete interval squares

For each perfect matching now sum the paired expression
independently over all spatial sites and all ordered
positions of the two labeled times in their common
interval. We verify this extension.

* Allowing repeated spatial sites across pairs costs at
  most $C_n b^{-3}(\beta d)^{n/2}$ by the unrestricted
  word bound before (4), since a time pair now has
  $O(bd)$ choices. Similarly the initial time exclusions
  cost at most $C_n (1+A_N)b^{-1}(\beta d)^{n/2}$.
  Both vanish, even with any fixed additional powers of
  $\beta$.
* On different vertical lines, if the relative length
  exceeds $A_N$, there is a straight subsegment of length
  at least $c_n A_N$ in this relative product disjoint
  from all local leaves and every other relative product.
  Use strips (1) with this **nontrivial adjoint** as the
  selected segment. The other links are bounded paths.
  Its contribution is negligible also in the enlarged
  sum. This estimate concerns the paired dot products
  themselves.
* For the lengths at most $A_N$, away from the initial
  slice and at distinct spatial sites, the counted
  component is exactly the indicated pair. Indeed the
  vertical path below its earlier member is an arm
  longer than $A_N$, with no intervening branch since
  this spatial site is used by no other pair. The
  relative arm is retained, including at a coincidence.
  Thus no second matching represents this original
  placement. All restored terms have the original pair
  weight, with no extra ordering factor.

These estimates apply in a fixed larger physical support
box. At each pair the two site weights give $a^4$.
Summing the two times in an interval thus yields the
invariant block of [blocks (4)](wilson_magnetic_blocks_dec23.md)
times $36^{-4}$ and the inverse metric entry, after
including the factor $d$ from the two $1/\sqrt d$
normalizations. The test is on $(u,\mathbf y)/(36b)$
for this block. Each assigned equation pair still has
its full ordinary site quadrature.

For completeness take a common smooth cutoff equal to
one on the support of the test and its small enlargement,
with support inside a larger fixed period box. Fourier
expand the original test there, multiplying its modes
by these cutoff functions separately on every original
argument. Take the cutoff functions to be products over
coordinates. The sum of absolute Fourier coefficients
is bounded by $C\mathcal T(\Phi)$, with a uniformly
vanishing tail on the seminorm unit ball by the summable
product of $(1+c|\nu|^2)^{-4}$ for the four-dimensional
frequency $\nu$ of each label, $c>0$ fixed by the box.
After the identifications the weights for each pair
factor into a smooth time test and bounded spatial test.
The uniform bound (5) of blocks therefore controls the
Fourier tail for any number of pairs, including all
tests with a restriction to the same site. For the
finitely many retained modes apply spectators (1).
The scalar quadrature $36^{-4}d/b^4$ has spatial mesh
$a$ and time mesh $ad$, both tending to zero. Its
limit is precisely one physical four-volume per pair.
Each mixed contact has mesh $a$ in all four axes.
This proves (2), with the original fermion sign and
the two coefficients (1).

In particular the estimates are simultaneous for
every fixed list on one specified sequence. Unpaired
gluinos vanish at this normalization. The result
supplies no separated interaction signal, no claim
about a local composite at coincident arguments before
testing, and no selection of a critical mass. In
particular it does not furnish the unrestricted
current-source hierarchy in C14 or D02.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
