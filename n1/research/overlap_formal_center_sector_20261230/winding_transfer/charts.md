# Transfer of the absolute expansion

Here and in [comparison](comparison.md) the inputs are listed in
[README](README.md). Section names in A omit `overlap_occupied_` and
`_dec24.md`. N denotes the pinned November informal manuscript.
For an integration $s+1\to s$ write $n=n_s$, $y=x_{s+1}$,
$b=b_s$, $t=S_y/\sqrt y$, $t'=S_{x_s}/\sqrt{x_s}$, $g=1/\sqrt y$.
Use physical link variables on both lattices. Perform all expansions
first on finite lists, with the coincidence and order conventions of
integrand §§2–3. Bounds below are on their absolute majorants with
the stated local groupings. No supremum over independently selected
gauges in different terms is inserted into a cancellation.

## 1. Projective gauge rules and occupied kernels

A single period of the cover in W/transfer §1 has one free $SU(2)$
variable for each positive link, with reverse from that same link.
Extend by conjugation with $Q_a$. Gauge transformations extend by
the same rule. At a coarse root the fine and coarse transition agree.
Thus a path of a given lifted displacement transforms with the same
two gauge matrices as any other path of that displacement. Use the
shifted endpoint matrix on a seam, also for an open path. Include
the AP sign on each spin path. On Lie channels and fermion color
legs all sheet changes are diagonal signs in the chosen basis.
On a lifted patch an arbitrary local change of gauge can be extended
to this torus by choosing its unused values and then extending to
the cover. No smallness of period holonomy follows from a plaquette test.

Use the A numerical coefficients throughout. In particular retain the
periodic construction of stationary §§1–5 and the fixed gauge history
of N §§7–9. Read every short curvature, transport, selector, clover,
tree and predictor in one lifted chart. On longer paths between
different points use the same local steps with the actual endpoint
transition. For a fundamental full-period curvature at $x$, base the
loop at the fixed representative, with matrix
$U[x,x+na]Q_a$, and extend the **based datum** to other copies by
conjugation. This is gauge covariant since
$h_{x+na}=Q_a h_x Q_a^{-1}$. A choice of the central representative
is necessary. Traversing backwards uses the inverse. Use the fixed
ordered labels as in A, e.g. take a positive generator and its inverse
for the two senses of the same loop. Do not replace every such
datum by its value at the identity of the group. All these choices
are auxiliary. A winding curvature in stationary §3 has recorded
radius $n$. Its chord can be order one on the flat cover. Its full
sum including any fixed derivatives has both endpoint bounds
$C_L e^{-c_L n}$ by the $(1+m)e^{a m}$ estimate there, absorbing
the path polynomials at a smaller rate. This also bounds differences
caused by sign choices. The same argument applies to exponential
history tails in N with their own length weights. A short path crossing
the printed seam is not such a tail.

Use the whole site/path tensor convention and centered
$d\Gamma(C)-\tfrac12\operatorname{Tr} C$ of lifts 49–60, 90–135
for canonical changes. For a signed-axis average of a kernel
expansion, transport the **whole** kernel identity including
the deck, chosen winding datum with its sign, companions and
order data, then pull back. This is an average of expansions
of the same admitted kernel. Use its extension off sector.
It is not an average of B fields at fixed flux. Recomputing a
fundamental winding sign on the transformed torus need not
give the same kernel.

Use the actual repaired field of [repair](repair.md). Its reduction
to one chart on an assignment and the seed accounting there are part
of this proof. As in repair §2 of A, first make the long stationary
tail small at fixed $L$, then choose the side larger than these finite
paths, and the cap $\eta$ small for the remaining plaquettes. This
gives the required small displacement, also with the two endpoint
moments in inherited §2. Take the compatible fine field by (1) of
A/repair using **raw** fine trees (integrand 35–44). On a centered
cell the copy of $U_*$ has trivial internal links and the actual
coarse link on a crossing. The estimate is $\eta+8d_0$ on a fine
plaquette and $2Ld_0$ for the straight path comparison by telescoping
in the tree frame. It holds also if several different seams are
crossed, by computing on lifts, so (2) there holds on *every* array.

Here is why curvature (1)–(6) apply. Lift the free convolutions of
bands §2 and end (4) before periodization. Multiplication of the two
endpoint transitions is consistent since the commutators are central
and spin characters multiply. The real charged shifts thus have
precisely the contour bounds of the free cell symbol, including the
two inverse alias transforms. Summing absolute coefficients first on
the cover can only increase the sum over physical endpoints. The
difference between a composed and a sorted transport of equal lifted
displacement costs $2\delta$ per adjoint plaquette swap, plus the
straight-path errors, on the compatible pair of cap $\delta$.
No swap through a period relation is allowed. At most the square
of total length is paid in swaps. Thus with the same rate
$c_0 L^{-3}$ (or the smaller fixed stationary rate), the convolution
estimate is $C D_1 D_2\delta L^{30}$ as in (3), and both
$$
 Z=R\mathcal P R^\dagger,\qquad
 Z'=\mathcal P R^\dagger R\mathcal P+1-\mathcal P
$$
in (4) have errors $C\delta L^{54}$ from their free lifts. The
resolvent product defect has both sums $\le C\delta L^{68}<1/2$
for $\delta\le c_1L^{-200}$. Apply the same two Neumann series
and integrate the contours. Both gaps are needed for the rectangular
isomorphism. The derivative and endpoint estimates of curvature §4
now follow by the same products, since a differentiated hop costs
a fixed direction norm, the positions lie on the recorded paths,
and the exponential moments absorb length powers. In particular
the open sum per fine slot with two extra parent-distance moments
is $C L^{-3/2}$ at fixed sufficiently small cap, as in inherited
73–116. The undifferentiated bound uses the small curved error and
the free estimate before choosing derivative constants.

With the real paired orientation of determinant §§1–2 this gives
one positive occupied scalar on the compatible pair, log obtained
by the half trace of the Gram logarithm. At complex wave continue
the real formulas, **both** column factors and the removal row,
using the analytic disk at fixed $L$. This needs no inverse of the
physical overlap. Input and output references use the *actual*
stationary $I,C$, with $C=(1-P)GP$. A nonzero winding contribution
to $C$ is a long insertion. The common flat graph-zero value is
used only in a free subtraction.

At the bare cutoff use rotation §2 on the entire original corrected
support. The Wilson-gap proof uses unit shifts, their adjoints and
commutators bounded by the actual adjoint chord. Hence
$\|1-H_W^2/256\|\le511/512$ there. Group a whole fixed power $k$
at given endpoints **before** taking norms. The extension to twice
the Hilbert–Schmidt bound $\sqrt{12}(511/512)^k$ has both row
and column sums $<1/2$ at a sufficiently small positive rate for
$k$ fixed large enough. The fixed read balls lift. At higher widths
the squared-involution errors in integrand §2 compare only equal
lifted endpoints. Apply its radial extension to each such difference.
This gives both sums $<1/2$ and derivative bounds everywhere for the
extended series, including when optional tests have been deleted.
The series is used as a projection only on its established domain.
All real endpoint projections commute with the paired antiunitary,
since adjoint and seam matrices are real.

## 2. Exact state, products and startup

For charge use F/anchors and A09 as in W/transfer §1 for the corrected
Wilson collar, and bands (6) on the smaller reconstructed cap.
Use only the same-lattice homotopy of bands 171–218, with the
uniform second Fourier moments and equal-displacement sorting
as above. Replace the *untwisted* final congruence there by the
one from A09 on the specified corrected collar. In the 28 classes
the rank is congruent to the plus rank modulo
four. A hybrid on the intact branch takes each plaquette wholly
from one endpoint since interacting changes are joined. At the
physical end this includes a mixture of the admissible bare and
smaller caps, both within the original chord bound. With the same
period cocycle this preserves the rank congruence. Thus rotation (2)
acts correctly between dressed kets at each junction. Keep its
charge projection on each change, without declaring that projection
unitary. On separated terms use instead the extended ordered kernels
with all membership and priority queries as in regions §1 and
integrand §§2–3. Their exact action is required only in the intact
identity. The logarithm and graph always use the compatible pair.

At fixed gauge history the centered source substitution is transpose
of the block column. If $B_*$ is the ordered product including wave
multipliers $e^{z_j/2}$, the result of readings (1) is
$$
 \exp[-\eta^T B_* C_{\rm spin}^{-1}B_*^T\eta/2]\,
                  Z_1(B_*^T\eta).
$$
Here $Z_1$ is the original polynomial at width one and
$C_{\rm spin}=J_{\rm spin}^{-1}\Gamma$ includes the color and site
identities. No order of the anticommuting variables is reversed.
The empty term is unchanged. Equivalently the multiplier on $v_s$
in integrand (1) is
$$
 e^{I_s(U_*)-I_{s+1}(V_f)+\log\lambda_z}\,
 e^{\sum_{ij}(Y_z-C_s)_{ij}p_i h_j}\,{\cal W}_z(F).
$$
There is a single output vector after multiplying all components.
The gauge predictor and branch tags are normalized conditionally on
the finer links, with Haar right translation independently on each
bond, as in stationary §1. Axial gauge fixing is triangular inside
the cells and transforms the site frames with the fine links.
Thus integrating a step against the empty plus bra gives exactly the
previous integral, including zero Pfaffians. Compact products and the
fixed analytic normalization extend the equality to the band.

For startup the physical coefficient of the price is the bare
coefficient plus $2\kappa$. Retain the *whole* collar factor
$w(U_p)e^{\kappa r_p^2}/w(1)$ at flags, including zeros. On good
plaquettes its log is $O(t^4)$ through the six normalized derivatives.
Use startup §§2–4 and N pp. 190–193 before taking the final cap.
The row decomposition uses the Wilson price on the actual corrected
plaquette, linear operations on the two chord factors and their
transports, and the common unmasked coefficient identity on each
lift. In particular the squared rows use the adjoint with inverse
frames on reverse crossings. The residual correction pairs transports
at their specified lifted displacements. Its length estimate and
the selector bounds use actual path lengths. For the short Taylor
conversion through degree four use the identical A coefficients on
each translated lifted hull as in [generated](generated.md), retaining
the differences of the indicators. Higher lengths have the
$|{\beta+2\kappa}| t^3 e^{-c b}$ allowance, with the length reserve
of startup 136–186. A failure of a relaxed selector reads only
$O_L(1+\log(2/t))$ beyond a flag. The price on a failed plaquette
is at least $3r_p^2/8$ before multiplying by the real part of the
coefficient. The remaining flag product gains $e^{-c_L S_y^2 m}$
after paying the collar, halo, changed projection and all joining
costs as in startup 216–342. Here $y$ is the starting scale and
$t=\tau(y)$. Consequently startup (2) holds with fixed extra
support exponents, including one for the comparison below.
No extrapolation of the Wilson homotopy to an unrestricted field
has been made.

## 3. One-step integration on separated records

Take components (1) and its exact size, derivative and hit norms.
Use the actual label class generated by the A rules and the B rules
above, including their common zero-padded lists, transported short
entries, and linear combinations with unchanged predicates. Keep the
flag halo invariant of repair.md and frame independence where no
repair is used. The argument does not need assignments artificially
chosen without these properties. In particular regular entries are
covariant on their good domains. Global transformations that change
the deck need not preserve a twisted array.

The original variables are fine $V$, coarse $U$ in A/integrand.
N pp. 110–160 interchange their names. Use exactly the physical
sample shared with its inverse, N (10.9) with the defect and
mismatch, and the cut and uncut difference of the row squares.
All channel orientations apply to the **local rules**, including
their sampled connectors, not to the flux in a held integral.
With the lifted displacement convention these sums are still an
exact identity on B.

More explicitly, keep the fine full-minus-truncated row pairs
with positive action sign and the coarse difference with negative
action sign **outside** the seed price, with both paths and the
actual $m_p,m'_q$ selectors of N pp. 115, 140. For the long
base pairs or long curvature rows use N pp. 42, 149 at a fixed
argument. Native total length $l\ge c_L b$ has additional
hit, cover and six-derivative costs at most
$$
 C_L(1+b+l)^C(1+|\beta|+\Upsilon)\exp[a C_J(1+l/b)]
$$
against the $e^{c_J l}$-summable coefficient, including oriented
channel copies and selector neighborhoods. For the base pairs use
the product of both absolute row sums. The hit count uses possible
anchors within $C_L(1+b+l)$, even when several paths have the
same image. Absorb the polynomial and cover loss at a smaller
rate, yielding $C_L e^{-c'_L b}$, or $C_L e^{-c'_L n}$ at
winding length. The incoming hard reads have protectors. The
external selector either stays fixed on regular branches or is
estimated in value at flags. No upper bound on length is inferred
from the torus cover number.

The energy and window arguments in
[generated](generated.md) use the intact requirements of (10.10),
(10.11) and Corollary 10.4 for each individual invocation. In the
separated expansion these are retained as follows.

* Keep one required product per component of $500b$ seed halos.
  It includes all energy rows and subtractions through $200b$,
  the frozen, noise and branch likelihood factors at their actual
  locations, all profile and eligible no-flag tests through $300b$,
  and broad charts with regular Haar ratios through $304b$.
  These ranges contain the $20b$ energy components, all their
  tests, and the full annulus in (10.16). Numerical ranges plus
  sector queries through $312b+30b$ still fit, N pp. 137–138.
  Queries of seed locations are combinatorial, with negative answers
  held. K suppressions at eligible sites require actual overlap.
  The additional repair decision of repair.md only uses these same
  neighborhoods. It is computed once at the compulsory product,
  with queries at fixed possible stencils even on negative answers.
  Every change to a decision already joins its readers to that
  product. Keep the argument of a required logarithm in its protected
  chart or declare the product zero when that chart fails. On
  nonzero branches apply the seed inequality before taking absolute
  values of different component contributions. The occupied changes
  do not replace the predictor, gauge noise or any price.
* For short optional occupied readings retain the entire rectangle,
  remote and protection tests (including the $600b$ and classification
  margins), signed profiles, all arm paths and possible argument lists
  in components §§2–3. For an eligible input the guard is strictly
  inside the tested good chart by N (10.29)–(10.30). Apply the guard
  separately to each of its argument stencils. Each path belongs
  to the same connected decoration as its slot or root. A failed
  short replacement is charged to an incident compulsory product,
  or the telescoped complement has a specified large Gaussian
  coordinate on every nonzero branch. Retain the positive and
  negative tests for that choice, also through $620b$ where required.
  A long kernel uses its own bounded extension and all reads.
  A change of its selected hybrid data meets its support already.
* Every hard fine argument, including every argument of a hard
  incoming coefficient and every logarithmic link read in a hard
  condition, is either frozen, tree-fixed or protected by the
  original broad chart or the inserted hard protector. Insert
  the latter before dropping default factors. On protected branches
  the extra hold chart has compact containment, also for the
  interior profile. Apply N (12.6) holding these physical coordinates
  throughout the integrand including their smooth occurrences.
  At evaluation return to the same real variables. The chart
  decision is then fixed. Nontrivial external repair readings impose
  a flag and require a value bound only. Else the coarse dependence
  uses the unaltered good variables and smooth clipping. In
  particular there is no derivative of a sharp predicate or of a
  switching frame. For unheld variables use (10.30) and the
  differentiated covariance on full direction arrays.
* On disjoint supports including all tests, region priorities, tag
  windows, endpoints and read buffers, the restrictions of the joint
  instruction law are independent by A/repair §1. Distinct components
  have disjoint Haar coordinates and zero Gaussian cross blocks by
  the window construction. An implication about a negative selection
  can change upon assembly only at a recorded query. The preceding
  lists enforce all these overlaps. Conversely deleting a disjoint
  component changes none of these factors. The possible nonlocal
  decision in repair.md uses the whole owner's data, disjoint from
  the other components. These facts justify (11.9) with the same
  compulsory and optional factors, including the restriction to
  disjoint original $K$ supports. No additional default has been
  imposed in a separated term.

For the real Gaussian parameterization use $a=\bar a+gZ$ with
covariance $yC/\beta$ of $Z$. Form the ratio exponents of components
126–143 with the **full** ordered $C^{-1}=(I+E)^{-1}A$ of N
pp. 126–128 before taking marginals. Only the marginal density
and its score use $C[I,I]^{-1}$ with the factor $\beta/y$. Its absolute density for $d_I$ real
coordinates costs
$\exp[9d_I/(1+\log y)^{60}]$ relative to the same real Gaussian
at $\operatorname{Re}\beta$. Here $d_I\le C_L(1+b)^4 M$ for
output cover $M$, hence an arbitrarily small cover loss. There is
no complex change of contour and no full-volume cost per hit.
Use the endpoint count of N (10.25) and (10.27) including repetitions
to pay the fourth moments of ordered ratio factors. Each ordered
label is used at most once. For the distinct exceptional coordinates
$J$ the covariance is uniformly bounded on that submatrix. Applying
exponential Markov to their summed squared norm gives
$C_L^{|J|}e^{-c_L S_y^2 |J|}$ for their joint event. Use a fourth
root of the event bound, the fourth moment of the ratios and second
moments of the differentiated density and Gaussian polynomials,
as in components 446–500. Thus repeated use of one coordinate does
not earn repeated event gains. Compact held variables, the small
ordered-ratio perturbation and these moments justify differentiation
and absolute integrations on the band.

## 4. Uniform support reserve before the final cancellations

The two slot lists in regions §§2–3 are the exterior input with
distinct signed coordinates and the antisymmetrized comparison
list, reduced *across* the ordered changes with the retained
coordinate contacts. The projection on charge, pairing sign,
two ordered contractions $M,1-M$ and deletion rule are unchanged.
Transitions are unitary endpoint maps and diagonal real signs
on the deck. Direct each pair by a fixed total order and send
to the **entire** signed slot and list. The reverse acceptance
test is unique. Summing all potential sends before checking the
matching gives
$$
        s_L + b_L/(u h^2)+u,\qquad
        s_L\le C L^{-3/2},\qquad u=\sqrt{b_L}/h ,
$$
with $b_L/h^2\le L^{-5}$ after the choice of $h$. Comparison
letters use the additional deletion factor of regions (3).
Contacts and deleted letters keep their full supports. Disjoint
even components commute. In particular there is no factorial cost
per full list and there is only one common ket.

For any fixed finite cover exponent $a$ in the required chain of
bounds, send an occurrence of old cover $k$, slot count $d$ and
additional length $D$ to its parent cells. N (11.7), regions (4)
and components (2) give
$$
            M\le C(1+k/L)+Cd+CD/b.
$$
Indeed connect the old cover along a spanning walk, project to
parent cells and recenter every $b$ steps. Keep the fixed halos
about that walk and the extra endpoint and path neighborhoods
at their original costs. Local queries into a compulsory product
are included here, its remaining data paid by that product, not
each query. With $Ca/L<1/2$ the old exponential pays the $k$
term with half left over. The per-letter cost is still
$C_a L^{-3/2}$ and the length charge fits at a reduced rate.
A hit away from the original anchor costs at most a polynomial
of $C_L(1+b)(1+k+d)+C_LD$ by counting possible anchors. Six
derivatives can lose at most six slot gains. With the held
prescription above, the direction growth, final position moment,
choices of event representatives, and scores cost only polynomials
in these variables at fixed $L,h$. This gives the rough incoming
hits $p\eta_E,p\|K\|$ for $\|E\|\le\eta_E$.
For $m$ compulsory seeds the entire simplex expansion and the
failed short roots assigned there cost at most
$$
 \exp\{-c_L S_y^2 m+C_{L,h,a}[(1+b)^C+1+\log y]m\}
 \le \exp(-c'_L S_y^2 m).
$$
Indeed there are $O_L((1+b)^4 m)$ candidate stencils, with bounded
per-root sums, one change probability law and $O_L(m)$ changed
links up to fixed buffers. Position choices and the fixed derivative
losses satisfy components (3). This is a bound *before* summing
products, including the enlarged supports. No branch is counted
again for each reader.

The resulting elementary hit is $pg$ by N §§11–12 and components
§§3–4. Here the regular short occupied terms use the summand
subtractions in [comparison](comparison.md), so their values at
flat lifted links vanish. The seed, long and event terms can still
absorb any fixed inverse power of $g$. At each of the integrated
connected sum and the disjointness logarithm use the spare cover
unit for the tree estimate in regions (5) and the Penrose bound in
N (12.14). In detail $j$ children at a vertex of cover $M$ cost
at most $(2b+1)^{4j} M^j$ and $e^{-M}M^j\le j!$. Ordering children
then uses that factorial with the common exponential divisor.
A site sum $R$ after these allowances gives the geometric tail
$R(4(2b+1)^4 R)^q/(1-4(2b+1)^4 R)$ for at least $q+1$ vertices.
Both sums converge with room since $pg$ beats fixed powers of $b$.
The prefactor per component in N (12.9) uses another fixed reserve.
A site carrying an output flag forces a seed. Tilt its product by
a small part of the rate before both tree sums and undo after
restoring exclusions. This leaves $C_L e^{-c_L S_y^2}$ in flagged
hit norm. The indicator changes use the same argument with all
signed differences, as in components 534–560. Take limits of finite
truncations with these absolute bounds on each finite lattice.

This proves applicability of the positive component sums and the
fixed-test holomorphic estimates, conditional on the original A and
N numerical estimates. A bare $pg$ bound still cannot be spent
against a box-size tail. The signed local cancellations and the
single-occurrence estimate that fix this are given separately.
