# Uniform integration of the compact coefficients

## Full identity at the output

Use [the full tree and lift](exterior.md) and
[the subset center](reserve.md). The input class for this
calculation is the actual Haar density with the lifted quadratic,
all microscopic and intermediate tags, and the two widths.
The same calculation at any step label with these hypotheses
has the same constants. It will also allow additional tagged
even activities in the norm below. The [second step](reentry.md)
uses the stored conditional presentation of the first output.

Fix any jet order $k\ge5$. For $d=0$ use the exact finite
formula in exterior. For $d>0$ use the sum of absolute canonical
exterior coefficients with terminal radius two and positive
tag radii. The gauge coefficients use suprema plus all ordered
left derivatives through $k$ in a fixed kinetic orthonormal
frame with weight $\rho^j/j!$ at order $j$. Sum the derivative
locations and directions. The product bound is one by the
Leibniz shuffle. For a term with connected support $X$ multiply
by $e^{s|X|}$, sum through a given output cell and take the
supremum. Include all determining variables, tests, endpoints
and connecting paths. The tests of fixed output arrays are
real. With several couplings take derivative radius at most
$\min g_0$ so no derivative of a scaled quantity compares
unequal couplings in the wrong direction.

At $N$ output cells there are $q=3(b^4-1)N$ free links
and $n_b=4dN$ terminal fermion coordinates. Put
$p_R=\mathbb P(|\phi_e|\le R)$ for a standard $d$-vector.
Let $d_i$ be the total real dimension of kinetic orbit $i$.
The exact scalar reference at output $B$ is

$$
 \begin{aligned}
 &c_b^{n_b/2}\exp\bigl[(\log\operatorname{Pf}(CL_b))(U^0)\bigr]
   \det T\,
   \left[(2\pi)^{d/2}\mathcal J(0)p_R
                   \prod_i g_{0,i}^{d_i}\right]^q\\
 &\qquad\cdot
   \prod_{\substack{p\\\mathrm{fine\ faces,\ copies}}}e^\beta w_p(1).
 \end{aligned}
$$

Here $w_p$ denotes the convolution in [the bare law](finite.md),
distinct from the scaled displacement $w$ in reserve. At
$U^0$ use the extended logarithm. Retain also the reference
exponential of the terminal quadratic $A_b(U^0)$ of
[fiber](fiber.md) with the indicated modified lift, the
permanent cutoffs including the discrete flatness tests,
the permanent half cost $\tau\sum s_P/2$ as an action,
the unflagged partition factors and the additional positive
squares of reserve. Keep the other half of $\tau s_P$ on
each unflagged face as well. Whenever a flag owns an omission,
remove precisely the affected unflagged factors. Use their
actual replacements, including the remaining half cost
on that flag. Keep the exact smooth chart restrictions on
unrestricted tuples as in exterior.

The remaining factors are the following.

* Use the gauge exponents of reserve, normalized free Haar
  densities with their cutoffs, each original face convolution
  divided by its value at one, and the true flags with their
  partition weights. Split the Gaussian measure at each free
  site into $p_R$ times the sum of the conditional small law
  and the large restriction divided by $p_R$.
* Subtract the two reference fermion terms just extracted
  from their evaluations on the actual array, term by term
  on the same determining set. The completed square supplies
  all the linear mean, source-pair and intermediate-noise
  terms. The [conditional intermediate contacts](two_steps.md)
  are used without a change of order.
* At width nine expand the compensator in original coordinates,
  once per fine site. For its Wick contractions use the mean
  to the terminal and external slots and the centered contraction
  $-L_b^{-1}C^{-1}$. This includes contractions into the source
  exponential by translating the conditional mean by its actual
  source-dependent displacement first. For a factor kept in
  original coordinates one can equivalently use independent
  left coordinate tags and ordered derivatives of the full
  joint square. Restore the rotations from the free tree on
  every external occurrence.

This identity follows first at actual supported tuples from
the square completion and the preceding changes of variable.
Off support a chart, component or original convolution factor
kills the integrand. The finite extensions are used in the
expansion of the product including those factors. In particular
they do not replace the values of an off-support unweighted
fermion functional in the physical measure.

## Expansion and the sums over supports

Here are details of a choice of parameters using a single
large integer $J$ in reserve. They apply simultaneously at
both widths. Before choosing $J$ take a common exponent
$\sigma>0$ and finite bound on the matrix and scalar sums
of exterior through order $k+1$. Use the same radius on
both charts after any fixed loss for projecting the fine
supports to their output cells. Take the temporary radius
$r$ for original Wick slots so large that the sum per slot
of absolute mean prices including the terminal radius divided
by $r$, and of possible row contractions divided by $r^2$,
is at most $1/4$ at half this exponent. This is possible by
the row and column bounds of exterior. Use the same bound
for the source displacement by decreasing the tag radii.
For simultaneous matching of slots in several factors the
absolute sum is bounded by the following recursion. Choose
the first unused slot. Either send it to a terminal or
external end, or pair it with any unused slot, summing the
latter choices by the single row bound. Delete the slot or
pair before continuing. The true sign is the signed Wick
permutation, and no extra factorial occurs.

For the connected expansion keep the selected mean or
contraction term as an edge including its full dependence
set. It is also useful to make the **rooted** sum of these
edge prices small, with both endpoints summed. Use a
polynomial $P$ in $1+J$ chosen below. Take
$r=P^{10}$ times the preceding fixed radius. A nontrivial
compensator is now expensive, but can only occur within
a fixed enlarged neighborhood of a flag or a large
coordinate. In fact all actual displacements on a
neighborhood without either event are bounded by
$C_b g(1+R)$, and the fine faces there are bounded by
that quantity. The fixed window defining $H$ is included.
For small enough $g$ the compensator there is exactly
one with all derivatives. At a mandatory site its
exterior coefficient sum is at most $\exp(C_d r^2)$,
by expanding the local quadratic. Only finitely many
sites per event require it. This argument keeps each
mean and contraction label with its own two endpoints,
also when it connects two distant events.

Use the following selection rules.

1. A flag or Gaussian coordinate of norm above $R$ is an
   event. Include the entire neighborhoods determining the
   omitted reference terms and their replacements. Retain
   whole every short factor meeting an event, every inactive
   gauge exponent and every hard Haar cutoff at a large
   argument of a retained piece. The last condition can be
   arranged by including in the event neighborhood all
   the Haar cutoffs for hard arguments whose finite $T$
   neighborhood contains a large coordinate. Else the
   cutoff is one for $g(1+R)$ sufficiently small. Retain the
   compensators just described. Take a mandatory factor once
   even if several events require it.
2. Call a difference of two logarithm or quadratic terms
   long when its original support size exceeds
   $T_0=\lceil(2J+2)/\sigma\rceil$. Expand its exponential
   into one plus a deviation on all arrays. Do the same
   with all remaining optional short factors including the
   gauge exponents, Haar ratios and the original convolutions.
   Terms with the same support can be summed before this
   expansion. For tagged exponentials use their deviations
   with the actual radii. In particular tagged terms with no
   displacement have a small price from at least one tag.
3. Every selected deviation, event or Wick edge is a
   primitive. Enlarge its support by all neighborhoods
   determining its value, omitted factors and whether it
   may be selected, including the old physical labels.
   Join by intersection. Use the Gaussian and orbit Haar
   measures on the resulting union. For each component put
   a smooth extension equal to one on every needed
   unflagged face up to $2R$ in scaled chord and zero from
   $3R$. Include that test within its support. This is an
   identity because all required unflagged partition factors
   are present, and a flag changing one of these decisions
   must intersect the component. For coincident tests in
   one component use the extension once per face.
4. All primitive compatibility and old slot tests are
   applied within the joined set, **before** forgetting
   the original positions. A Wick pair with either end
   not supplied by its owner is inadmissible. Distinct
   disjoint components can be combined because every
   test for incompatibility would have joined them.
   Unused small Gaussian laws and orbit Haar laws have
   integral one. The components are even, including
   their tags. Recover the original term by their product,
   restoring the unomitted scalar factors.

At finite truncation this gives an exact family of disjoint
components. The reference square omitted due to a flag is
decided by its full finite read set in reserve. In particular
a selected factor cannot create an unrecorded omission
in a disjoint component. All supports above can be made
connected by adding the intersecting determining balls.
The bound below justifies removal of the finite truncation.

## Quantitative choices

Here and below a polynomial preliminary constant is computed
**before** taking the small coupling limit. The following
recipe avoids constants depending on the number of cells.
Increase a polynomial majorant $P\ge 10^6(1+J)$ to dominate:

* the reciprocal fixed exponents, the matrix and scalar
  row, column and rooted sums above, spin entry counts,
  the initial radius for Wick slots, constants of reserve,
  $\tau^{-1},M_0,d$ and all finite chart and velocity bounds
  through order $k+1$ before scaling,
* the size of one event neighborhood including $T_0$,
  each support enlargement per old site, its old root
  multiplicity, the number of short gauge labels through
  one root, and their derivative-free finite coefficient
  sums before the powers of $R,g,\eta$,
* the constants in short-factor Taylor comparisons and
  the sums of the unscaled short fermion log and matrix
  bounds in a single mandatory neighborhood. For local
  log terms use the sum of their original norms, without
  counting all subsets of a ball.

These are polynomials by the finite ranges and row estimates
of reserve, and the exponential tails of exterior. In this
list include also the finite products used as constants in
the estimates below. None depends on $r$ after its $P^{10}$
increase, or on $R$, the tag radii or the final gauge radius.
For $R=P^{40}$ take output exponent $s=P^{-6}$ and tree
allowance $u_*=P^{-8}$. Increase $J$ until

$$
 P^{1000}(e^{-J}+\eta)\le P^{-100},\qquad
 (s+4u_*)P\le\min(1/4,\sigma/8),\qquad
 \eta M_0\le\tau/4 .
$$

The geometric rates in reserve give termination. Then
require $P^{1000}g\le P^{-100}$, decreasing $g$ for the
finite chart, Gaussian and compensator tests above. Require
$p_R\ge1/2$ by the Gaussian bound. At exponent $s+4u_*$
the following are explicit upper estimates for the ordinary
value norm.

* The mean and Wick edges have projected rooted sum at
  most $P^{-9}$ after enlarging the fixed radius if needed.
  Indeed projection of the root costs at most $P$ and
  the two powers are $P^{-10},P^{-20}$. Include the
  absolute entry sums in choosing the initial radius.
  Long paired exponential deviations have sum at most
  $eP^2 e^{-\sigma T_0/2}$. This follows from the tail
  and $\|e^A-1\|\le e\|A\|$ for $\|A\|\le1$.
* On an optional support all read coordinates have length
  at most $R$ and every needed face is unflagged.
  The short deviations have total rooted price at most
  $P^{10}(1+R)^3(g+\eta)$. The cubic remainder and the
  two residuals follow from reserve. The smooth factors
  differ from their reference by $C g(1+R)$ by integration
  of one derivative on the displaced chart. Use the same
  comparison for each paired fermion difference and sum by
  the derivative bound before choosing its displacement.
  The factor $e$ and the finite support enlargements fit
  the displayed price. Choose all tag radii so their
  further total is at most $P^{-11}$. For example take
  the minimum of one and $P^{-11}/(1+B)$ times a fixed
  trial radius, with $B$ the rooted sum of all tagged
  exponential deviations at that trial radius. This sum
  is finite by the row and rooted estimates. Only fixed
  incidence bounds, not the volume, enter $B$.
* For $m_*$ events take the union of mandatory factors.
  Use the last bound of reserve on the selected gauge
  factors. There are at most $P m_*$ of them. Its last
  term is at most $m_*$. Put
  $\zeta=\min(\tau/(2M_0),\tau/2,1/4)$ and include
  $1/\zeta$ in $P$. Reserve half the negative exponent
  for integration and differentiation. The other half
  pays at least $\zeta R^2/2$ per event. Each integrated
  vector costs at most $2(2/\zeta)^{d/2}$ with $p_R$
  restored as above. The logarithms of the other costs
  per event, including all compensator choices, are at
  most $P^6(1+r^2)$ by the summed short bounds. Thus the
  value price per event, **before** summation over the
  possible locations at a root, is at most
  $\exp(-P^{79}/4)$. The finite number of locations and
  the volume of the determining balls cost at most $eP$
  per event. This estimate uses the actual displacement
  penalties. It is valid if the body of the conditional
  polynomial vanishes.

The same argument permits ordinary event markers of radius
$e^{P^{79}/16}$. For fixed physical thresholds instead of
$R$ in scaled units one can charge further tails. A failed
fixed displacement test at a hard link forces at least
one input in its finite neighborhood above $c/g$ by
$|y|\le C R$ and the row bound on $T$. A fixed coarse
chord directly costs $c/g^2$ in $s_P$. Extract disjoint
neighborhoods greedily for simultaneous tests, losing
at most the maximum intersection degree plus one in
the exponent. Pay the finite witness choices out of the
event margin. This gives $C e^{-c'/g^2}$ in the rooted
sum per such marked violation, with $c'>0$ depending on
the fixed threshold. For $g_j^2\le K/(j+j_0)$ these
prices sum to at most
$C e^{-c'j_0/K}/(1-e^{-c'/K})$ in current cell units.
No independence of violations on different scales is used.

## Gauge derivatives and logarithm

For clarity the positive-order costs above can all be
paid **after** the value estimates. On optional factors
use the same Taylor comparison through order $k$, at
radius $\min g_0$ or smaller. In the exponential of a
scaled piece, differentiating in directions of that
length keeps each of its three small factors bounded by
$C_{k,J}g_0(1+R)$ on its orbit. Differences of the paired
terms use one further derivative before the product
rule. For a long term charge the sum of its derivative
suprema at the fixed preliminary radius rather than its
value alone, also in the positive majorants for Wick edges
and incoming tagged terms. In particular one never divides
by an individual value that could vanish.

For a mandatory union let $n$ be the sum of all enlarged
support sizes of its component, counting repeats, and
let $Z$ be the square root of the sum of its flagged
$s_P$. A scaled derivative of a hard displacement retains
$g_0$ times a polynomial in $1+R+\|\phi\|$ by the finite
matrix formulas. A differentiated group exponential is
an integral of unitary products with the inserted
directions. The first-order size of a fine chord divided
by $g_0$ is bounded by $C(1+R+Z+\|\phi\|)$ by the
four-link product. Higher scaled derivatives have bounds
by powers of the same quantity by the product rule.
This also bounds derivatives of the flag weights, the
omitted positive terms and the extension cutoffs. Use
absolute derivative suprema for the smooth factors at
zeros. For the gauge exponentials keep the **whole**
exponent estimate on the union. In a positive order at
most $k$ factors are differentiated and their positions
cost at most $(1+C_J n)^k$, using the summed bounds for
the short logarithms. Thus the price of all positive
orders before the final radius reduction is bounded by

$$
 B(1+n)^{L}\,(1+Z+\|\phi\|)^L,\qquad L=100(k+3)^4
$$

times the preceding product of majorants with a quarter
of the negative exponent still available. Here $B$ can
be taken to be $(2+P+R+r+\rho_{\rm in}^{-1})^{10L}$
enlarged by the sums of the finitely many Leibniz
bounds just specified, with $\rho_{\rm in}$ the fixed
preliminary derivative radius. For each of at most $k$
chain derivatives at most $k+2$ local entries are hit
and a scaled square costs at most two additional powers,
so $L$ suffices. The terms with no events have the
same estimate with $Z=\|\phi\|=0$ in this multiplier,
using the optional bounds. Absorb the last polynomial
by $\sup_{x\ge0}(1+\sqrt2 x)^L e^{-\zeta x^2/4}
\le(2+4\sqrt{L/\zeta})^L$. Call the enlarged constant
$B'$. Take

$$
 \rho=\min(1,\min_i g_{0,i})
 [1+B' e^{u_*}(1+L/u_*)^L]^{-1}.
$$

Every positive order gains at least the radius ratio,
and $(1+n)^L e^{-u_* n}\le e^{u_*}(1+L/u_*)^L$.
Thus doubling each primitive price and spending $u_*$
in exponent covers the full jet norm, uniformly in the
cell count. Optional additional even tagged activities
may be included at projected primitive price $P^{-11}$
including their derivatives and original Wick slots.
Their determining tests and radii must satisfy the
same finite conditions at both widths.

The total rooted primitive price at $s+2u_*$ is below
$u_*/4$. By the two tree sums of
[simultaneous integration](integration.md), the disjoint
component bound at $s+u_*$ is $u_*/4$. This proof of the
first tree sum needs only the product majorant for an
entire compatible set. It does not factor mandatory
integrals that share variables. On the domain of all
output scaled chords at most $R$ in the joint face norm,
every flag vanishes. All reference squares are present,
the unflagged cutoffs equal one and one obtains a
connected logarithm with bound $u_*$ at $s$. It includes
all large-coordinate terms. Setting their marks to zero
changes this log by at most $u_*e^{-P^{79}/16}$ per
root. The full scalar body before terminal integration
is positive there by the real convergent expansion.
Elsewhere keep the disjoint representation, with the
explicit reference constants and all omissions.

For the reference scalar $\log\det T$ use
$\tfrac12\operatorname{Tr}\log(1+E)
-\tfrac12\operatorname{Tr}\log K$. For the second log
group powers of $1-K/M_0$ into fixed blocks as in
[the matrix construction](exterior.md), now with
unitary-independent spectral bound $1-2\tau/M_0$.
Take the exponent smaller if needed. The positive squares
are finite lists, the other two reference terms have
the proven rooted matrix sums. These bounds give an
explicit $E$ for [the full extraction](extraction.md):
add to $u_*$ the absolute scalar constants per output cell
times $e^s$, the rooted sums of the log determinant and
log Pfaffian bounds, twice the entry sum of the reference
terminal matrix, and the rooted sums of all extracted
gauge squares in their actual units. On the whole image
keep their signs and omissions as above. This completes
the uniform one-step estimate in the indicated input class.
