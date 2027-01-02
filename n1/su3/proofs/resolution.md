# Joint limits in variation at physical resolution

OpenAI Codex, 2027-01-01. D02.2 and the common extraction
for D05. Use the zero-mass reference of [joint](joint.md).
We apply the [last-step compactness argument](../../research/overlap_adjoint_20261205/overlap_mixed_density_dec25.md)
and [measured limit](../../research/overlap_adjoint_20261205/overlap_spectrum_limits_dec25.md)
with the following bounds on the full SU(3) coordinates.

## 1. Before the output is tested

At fixed side $d=3^i$ keep the entire level-$j$ centered
coefficient array, $32V_j$ exterior coordinates before
forming subsets, $V_j=(n_0dL^j)^4$. Write $H_{j,u}$ for
its density including all renormalized current and pair
labels inserted at $u=N$ or $t$ of matching §1, with
the pending numerical subtractions from levels below $j$
also multiplied in. Use the original vacuum in the
denominator. The reference is probability Haar on links
times the choice law of repair §1. No elementary fields
are needed in this step. At fixed $j<t$ the sum of the
essential suprema of the coefficient Hilbert norms, with
the physical radii $r q_i/8$ of collisions §2, obeys
\[
 \begin{split}
 \|H_{j,u}\| &\le \exp\{ C_B r^2+
   [C(1+y_j)+w_0 L^{-4j}+C(r+r^2)]V_j\},\\
 \|H_{j,t}-H_{j,N}\| &\le C_{d,j,B} L^{-(t-1-j)/20}.              \tag{1}
 \end{split}
\]
Indeed vacuum (1),(5) bound every unmarked absolute
majorant including the denominator. The additional
marked absolute majorants cost $Cr$ per anchor in
the exponent by collisions §§1–2, using the slot
weight to bound each ordered operator and the sum
of individual hits in the disjoint packing exponential.
The accumulated scalar remainder costs $C_B r^2$ by
collisions (3), while pending subtractions cost
$C(r+r^2)\sum_{l<j}V_l$ by matching §1. These estimates
place the absolute sums before the final evaluation
and use only upper bounds of one for indicators.
For the difference distinguish one factor of a product,
use matching §2 on that factor and the preceding absolute
sums on the rest. Pending differences use
$\sum_{l<j}V_l L^{-(t-2-l)/20}\le
V_j L^{-(t-1-j)/20}/(L^4-1)$.
For $m$ fixed unit profiles take $q_i=1/m$ and
multiply (1) by $(8m/r)^m$, interpreted as one
at degree zero.

At $j=s+1<t$, transfer of this **whole** array to $s$
has a bounded matrix kernel at fixed $s,d$. Indeed for
each choice draw the positive link density of stationary
§1 costs at most $e^{8\alpha\beta_j V_s}$ since
$0\le1-\Re\operatorname{tr}g/3\le2$. Each likelihood
relative to a uniform choice of $k$ labels costs at
most $k$. The number and ranges of these factors are
fixed at this pair of levels. The centered exterior
substitution has norm at most one since
$\|e^{z_s/2} S_s\|\le e^{|z_s|/2}L^{-1/2}<1$.
Both incoming and outgoing coordinates use the fixed
isometry in occupied §1. No running eigenbasis is
used in this substitution.

Take a diagonal subsequence on which all fixed-level
$\beta_j,z_s$ converge at every fixed period. They are
bounded by trajectory §§2–3. All tree, repair, clip and
branch functions in the actual kernel at these levels
are fixed measurable functions of the data. Only the
two stated numerical parameters change. The entries
therefore converge by continuity in these parameters,
also after integration of unused tags. Dominated
convergence gives convergence of matrix kernels in
$L^2$ and hence in operator norm by Cauchy–Schwarz.
The limit operator is compact since each of its
finitely many entries can be approximated in $L^2$
by finite linear combinations of rectangle indicators,
giving finite-rank operators. This uses the actual
noisy disintegration even at exceptional configurations.

Equation (1) bounds the input ball in $L^2$. The
output is exactly $H_{s,u}$ since no new insertion
occurs in this last step. Extract strong limits at
every integer $i,s$, degree, orientation and product of
profiles from a countable dense $C^4$ family with spin
lifts. Telescoping with (1) gives convergence for all
fixed smooth profiles. Both births have the same limit.
Extend to the whole fixed history $A$ through zero by
multiplying the remaining conditional densities without
acting on the slots. Their integral is one at each
input. Against the fixed limiting $L^1$ density use
dominated convergence in these finitely many kernels
as above. This proves variation convergence of
$\nu_{s,N}$ of graph §2 on $A$ with **all** slots open.
As an application, D05 can thus use the sparse products of surplus §4
on the unit torus, included in the fixed-period
selection of vacuum §4.

## 2. Measured limit at the same cutoffs

Keep all link arguments at fixed positive ternary
physical widths $u=3^j/32\le d/32$, finitely many at
a time, and any fixed polygon list of lines §2. Denote
their joint graph by $W_0$. Keep every measured equation
and ordinary coordinate of births §1 at these widths,
with or without ordinary noise, both fixed extra paths,
the rays, 21 local columns, and the shrinking tests
below. Read both ends of every contact on these data.
Project graph (2) to $(W_0,A)$ after retaining any
additional fixed grids required by the tests. The
limit in variation of the right-hand product there is
\[
        \mu_{\rm meas}\otimes\lim_N\nu_{s,N}.                       \tag{2}
\]
We describe $\mu_{\rm meas}$ explicitly.

Use common fundamental Haar variables for distinct
positive subintervals, multiplying in path order,
with inversion for reversal. Indeed every nonaxial
representative after common collinear subdivision has
a private run outside the fixed grids by graph §3.
Integrating that run under fine Haar gives an independent
Haar product. On axial lines split at the actual rounded
endpoints using the tie convention in lines §2. With
fixed positive widths a grid coordinate is eventually
exact on the fine grid. Distinct coordinates keep their
order, equal coordinates with the same prescription agree.
If using two origins displaced by half a unit in fine
time, keep the resulting fixed tie offset, including
one-bond intervals. Reflect actual choices. Thus incidence
stabilizes for each fixed graph with the same tie rule
even for real vertices. Disjoint remaining intervals
have independent Haar products exactly. Refinement
preserves the law by Haar convolution.

For fixed positive widths take the exponential with
mixed matrix of connectors §1 and the noise block of
births (1) with factor $\min(u,v)/2$. The actual factor
differs by $-a/2$. Mixed tree sums become integrals
of the two profiles on the common cell intersections
times the surviving signed transporter. Indeed the
common suffix cancels and the remaining digits lie
on the finer of the two fixed grids. The same holds
for the two straight connectors. Profiles are bounded
Lipschitz on each prescribed cell or lift with spin signs.
The Riemann error is $O(a)$ by the interior mesh estimate
and the boundary strips. Ray entries use equal-anchor
identity and the local entries use the full Gram matrix
of moments §1. The equation square remains subtracted.
The bounded gauge exponentials at fixed positive
widths keep their actual common products.

For shrinking trees use smooth physical profiles sampled
at the fine sites or the corresponding corners. For
$u\le v$ and $u\to0$ rotate each smaller-grid site
off the larger grid independently. Each unequal-corner
summand in the mixed matrix is linear in the octet at
one distinct smaller corner after telescoping. Its
size is $\le C u^4$, hence the squared Haar norm of
their sum is at most $C d^4u^4$. This gives $L^1$
convergence even before a bounded graph test. For each
fixed equal-corner pair the transporter is identity
on the selected lift. These terms total at most
$C d^4(u/v)^4$ and vanish if $v$ stays positive.
For $v\to0$ and $u/v\to\lambda$ they converge to
\[
             \lambda^4\int f(X)^T C^{-1}g(X)\,d^4X
\]
by summing once per larger cell with weight $u^4$
and error $O_d(v)$. Any noise factor there tends
to zero. Products converge as well since the finite
list of comparison entries on these bounded profiles
is uniformly bounded at fixed period. Against other
classes use the cross entries of connectors §1.
These rules include fixed microscopic widths and the
unblocked width one. Take any prescribed countable
collection of additional shrinking sequences and
extract all ratios together if needed.

For fixed microscopic gauge stencils the means in
graph §1 converge to their identity value times
the profile integral. To verify this at zero mass
use the $Z_1$ diagonal of moments (1). Near one the
fundamental chord is bounded by a constant times
the traceless anti-Hermitian coordinate by its invertible
differential. The collar lies within this chart by
the Taylor series of $\sin$ on the small eigenangles
and their zero sum. Thus the mean face chord is
$O(\beta^{-1/2})$ in every plane by Cauchy–Schwarz,
translations and signed permutations. In a bounded
box tree frame each remaining edge is a product of
a bounded number of conjugated face factors by path
sorting. The assertion follows by invariance and
the Lipschitz estimate. For a countable list of other
shrinking widths extract the unmarked stencil laws
weakly on the compact products for continuous tests.
For widths above the variable grid of graph §2 the
same substitution of means follows from the vacuum
case of graph (2) and the independent Haar variance
$C_B u^4$ by counting intersecting stencils. This
last argument allows bounded Borel tests on these
widths. Below the grid use graph §1. No identity
value is required at an intermediate scale.

All limits just described use variation on the
**fixed** projected graph. Combine them with §1
by telescoping the two factors in graph (2). This
proves (2) for coefficients at simultaneous positive
physical resolutions.

## 3. Arbitrary fixed degree and all singular fibres

On the output of (2) any auxiliary row at $l\le s$
uses its own $B_{l,s}$, with cell cost its Euclidean
norm and the factor $a_l^{-3/2}$ in physical units.
These contractions on coordinates converge pointwise
at fixed history and have uniform norm at most one.
Exterior evaluation costs the product of row bounds
by the Gram determinant. Use variation for the change
in measure and dominated convergence against the fixed
limit for the evaluation. Borel rows at measured widths
expand in the $32(d/u)^4$ coordinates at each width.
A sufficient cost is the weighted sum of suprema of
continuation §3. Joint Borel multipliers need no product
decomposition. Repeated slots and inverse products use
the same data, including contractions through the
symmetric $d_{abc}=2\operatorname{tr}(\{t^a,t^b\}t^c)$,
the alternating octet tensor, and all invariant tensors
on larger lists. Convergence is uniform on bounded
sets of scalar multipliers tested against the same
multiplier in the two measures. A moving multiplier
itself need not have a limit.

For clarity let $b,g,m$ count elementary labels, gauge
averages and current or pair labels with the unit test
costs of continuation §§2–3. Bounds on a fixed box
after the cutoff onset, before auxiliary row evaluation,
are
\[
 1+ b!(1+C_B)^g(1+C'_B)^b A_1 (8m/r)^m
 e^{C_B''r^2+[C(1+y_s)+w_0L^{-4s}+C(r+r^2)]V_s}.                 \tag{3}
\]
Indeed for $p$ tree labels the orbit majorant of
births §§2–4 is bounded by $p! A_1$ with $A_1$ the
convergent series of their per-degree majorants divided
by the factorial at radius one. Other pairing sums
are bounded by $(b-p)!(1+C'_B)^{b-p}$ with $C'_B$
dominating the bounded extra integrals on the compact
support. Use $p!(b-p)!\le b!$, graph §1 and (1).
Take the graph (2) error for the fixed degree below
one by the common delays. Sums of prescriptions use
the sum of the separate costs. No factor inverse in
separation occurs. Onsets for polygons can depend on
their actual distinct gaps. For localized auxiliary
readings the exponential volume cost is replaced by
radius (2)–(3) and continuation (2). Truncate fixed
square-summable tree data in their two counting norms,
using (3) on the discarded tails. For $p$ smooth
position slots use continuation §3 on product charts
with the $C^{10p+2}$ bound and summable Fourier tail,
also with gauge-dependent coefficients. Smaller fixed
radii give the geometric tails there. All finite
identities for restriction, signed interchange and
composition pass by this convergence. In particular
for $k$ odd new insertions and $q$ output letters the
permutation costs $(-1)^{kq}$, and field order uses
$(-1)^{p(p-1)/2}$ on $p$ odd labels.

The microscopic polynomial used throughout is joint
§3 including the incident factors before extraction.
For any $r_\pm$ of continuation §4 the kernel top
forms require $r_++r_-$ different ordinary or auxiliary
slots with the signed restricted determinant there.
With exactly four unblocked ordinary slots at a singular
field the only possible nonzero dimensions are
$r_+=r_-=2$. In particular four same-Weyl slots vanish
on the singular strata. In the balanced case all four
go into the centered term, of integrated absolute
norm at most $(C\,5^{9/10}a^\epsilon)^4$ by hybrid (2).
Six same-type slots may saturate a nonzero-index field
and have the bound of continuation §4. With further
insertions retain the complete polynomial. Without
current and pair labels resolve a fixed index as in
continuation §4 before applying the graph replacement.
The disjoint sum of errors at this step costs the same
integral of absolute norms, and only finitely many
charge projections remain at fixed $s$. With renormalized
labels the assertion is for the full sum. These estimates
never use an absolute high moment of a propagator.
