# Constructive conditioning of the complete original Ward graph

28 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root`. Original Wilson--Majorana B08, Issue 149,
task `cliff40-15`, PR 166. Exact input:
`f368a97fba6afa57ba472e898fe71144a4a1aa5d`.

This proof imports the separately authored strict physical Wronskian
theorem in `../shape/strict_physical_wronskian.md`. The preceding
scope audit identified the precise equivalent-graph option in the
unchanged acceptance. Neither imported result is claimed as this
author's independent work. Distinct review of this theorem is recorded
separately. All constants below are exact; no computed sample is used to
assert a uniform physical inequality.

## 1. Independent domains and the original physical data

Retain the original fields, common physical partition, source hierarchy,
both readouts, full cubic Ward defect, all contacts and all clover leaves.
Use the original separation and a particular permitted simultaneous
coupling family:

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
g_N^2=1/\log N,\qquad \beta_N=4\log N.
\tag{1}
\]

For each such N, fix the entire rectangle, independently of every Ward
amplitude or denominator,

\[
-1/2592\le m\le1/2592,\qquad 4\le\beta\le4N.
\tag{2}
\]

The original family (1) lies in (2). Its coupling also has a neighborhood
of radius one inside the real interval for every N in (1). No different
coupling is selected at different masses. The accepted all-coupling
absolute calibration [3] proves that the original unnormalized Ward
determinant is a nonzero mass polynomial at every beta in (2), with
leading coefficient at least

\[
\frac{3072\exp(-48\beta N^4)}
{(10816\beta^2)^{2N/3}}>0.
\tag{3}
\]

Thus the former exceptional-coupling exclusion in the earlier running
domain supplier [4] is unnecessary on (1)--(2). The choice K_0=1 is
allowed at all these cutoffs. No critical mass is deduced from (3).

The signed physical partition is positive on the whole original cap
by the complete transfer theorem [1]. The new strictness theorem gives,
on all of (2),

\[
Z_N>0,\qquad
c_1\partial_0^c c_1-c_2\partial_0^c c_2>0.
\tag{4}
\]

Below, `certify(N)` is an explicitly specified finite algorithm that
returns rational lower bounds for both quantities. Its termination is
proved; an unknown compact minimum is not used as an input or an output.
No efficient bound on its running time is asserted.

## 2. Exact finite algebra before gauge integration

There are 4N^4 original gauge links and 12N^4 original real Grassmann
coordinates. The exact original matrix, six clover planes, current and
cubic-defect polynomials are those of [8], and their two readouts and
mass prescription are those of [9]. Write each SU(2) link in its four real unit-quaternion
coordinates. This is only a coordinate description of normalized Haar
integration over the full link group. The original fundamental links,
their inverses, adjoint links, all clover leaves and the Wilson--Majorana
matrix are finite polynomials in these coordinates and m, with exact
Gaussian-rational coefficients in the original Clifford frame.

Construct the original full Wilson matrix using all sites, all colors,
all four spinor indices, every forward and backward hop, and the original
minus sign on the temporal fermion seam. Form its antisymmetric
canonical Majorana matrix with the original oriented measure. For any
ordered source monomial its Grassmann integral is the corresponding
complete signed Pfaffian minor. It can be calculated by the terminating
recursion

\[
\operatorname{Pf}(M)=\sum_{j=2}^{2q}(-1)^j M_{1j}
\operatorname{Pf}(M\text{ with rows and columns }1,j\text{ removed}),
\qquad\operatorname{Pf}(\varnothing)=1.
\tag{5}
\]

Here M in (5) is an arbitrary even antisymmetric submatrix only for the
purpose of stating the standard recursion; no physical mode is removed
from the theory. The minor is exactly the coefficient of its full source
monomial. The equivalent operation is complete Berezin coefficient
extraction from the exact Grassmann exponential. Its degree stops by
nilpotence, not by a source approximation. Odd remaining minors vanish.
The original orientation fixes every sign before integration.

For the first certification list, form the unweighted gauge polynomials
for the partition and for each of c_1,c_2 at t-1,t,t+1, using their
original full sink sums, point probe and Clifford traces. These seven
polynomials have no explicit beta dependence. They retain every Wick
contraction, including kernel strata, because no inverse many-time
Majorana matrix is used.

For this finite list let M be the maximum of one and the sums of the
absolute real and imaginary rational coefficients of each polynomial,
after expansion in m and the link quaternion coordinates. This explicitly
computed rational number bounds each unweighted polynomial whenever
|m|<=1 and every quaternion coordinate has modulus at most one. Reusing
the letter M here is a scalar coefficient bound, not the matrix in (5).
Both meanings are local to their displayed algorithms.

The original Wilson gauge action divided by four is the sum of
6N^4 nonnegative plaquette terms, each at most two. Thus

\[
0\le S_W/4\le12N^4,\qquad
0\le\beta S_W/4\le48N^5\quad\hbox{on (2)}.
\tag{6}
\]

In particular the absolute value of each raw integrated amplitude in
the list is at most M. This is an error bound on the original signed
integral. It does not replace that integral by an absolute-Pfaffian law.

## 3. Exact Haar integration and rigorous exponential enclosures

For one normalized SU(2) Haar link, a monomial with any odd quaternion
exponent integrates to zero. For nonnegative integer exponents the exact
even moment is

\[
\int q_0^{2n_0}q_1^{2n_1}q_2^{2n_2}q_3^{2n_3}\,dU
=\frac{\displaystyle\prod_{a=0}^3
                 (2n_a)!/(4^{n_a}n_a!)}
       {(n_0+n_1+n_2+n_3+1)!}.
\tag{7}
\]

This follows by dividing the product of four real Gaussian even moments
by its radial moment in four dimensions; the unit sphere has dimension
three. It is normalized to one for the constant monomial. Multiply (7)
over the independent original links. This integrates every finite gauge
polynomial by rational arithmetic, without a gauge fixing or a link
sample.

For an integer R>=0, use the polynomial of degree R in the real
nonnegative variable beta S_W/4. Taylor's theorem with its Lagrange
remainder gives

\[
\left|e^{-\beta S_W/4}
-\sum_{\ell=0}^{R}\frac{(-\beta S_W/4)^\ell}{\ell!}\right|
\le\frac{(48N^5)^{R+1}}{(R+1)!}.
\tag{8}
\]

The factor e^{-xi} in that remainder is at most one. The right side is
not asserted to bound a generic absolute exponential-series tail. The
physical exponential is unchanged; (8) encloses the contribution of
every omitted order and is used only in a certified evaluation.

Multiply each of the seven exact polynomials by the displayed finite
polynomial and integrate using (7). The result is an exact bivariate
polynomial in m,beta. Its uniform absolute error from the corresponding
raw physical amplitude is at most M times the right side of (8).

The unnormalized physical Wronskian is

\[
\widehat c_1(t)
 \frac{\widehat c_1(t+1)-\widehat c_1(t-1)}2
-\widehat c_2(t)
 \frac{\widehat c_2(t+1)-\widehat c_2(t-1)}2
=Z_N^2(c_1\partial_0^c c_1-c_2\partial_0^c c_2).
\tag{9}
\]

Form its polynomial from the separately integrated polynomials. Each
product therefore has its two original independent gauge and fermion
histories. It is not the integral of the product on one history.
If the right side of (8) is T<=1, the error in each such product is at
most M^2(2T+T^2). The sum of the absolute values of the four coefficients
in (9) is two. Its total error is consequently at most

\[
2M^2(2T+T^2)\le6M^2T.
\tag{10}
\]

The exact partition and (9) are real. When making lower certificates use
the real parts of their polynomial enclosures. Their error bounds remain
(8)--(10); no cancellation of an unverified imaginary error is assumed.

## 4. A fully specified positive-margin algorithm

`certify(N)` uses the following deterministic rational operations.

1. Construct the seven polynomials and M in section 2.
2. For k=1,2,... choose the least nonnegative integer R such that
   (48N^5)^(R+1)/(R+1)! <= 2^(-k)/(12M^2). This search terminates because
   the ratio of consecutive terms is 48N^5/(R+2), eventually at most 1/2.
3. Integrate the seven polynomial enclosures by (7), and form the real
   partition polynomial and the real polynomial (9).
4. For each of those two bivariate polynomials, compute derivative bounds
   on (2) by coefficient sums. Specifically a coefficient a times m^i
   beta^j contributes |a| i (4N)^j to the mass derivative bound and
   |a| j (4N)^(j-1) to the beta derivative bound; zero exponents contribute
   zero. The safe use of |m|<=1 covers all endpoints of the smaller cap.
5. Divide both axes of (2) into the same integer number of equal rational
   pieces. Choose the least positive number of pieces for which, for
   each polynomial, its mass derivative bound times the half mass-cell
   width plus its beta derivative bound times the half beta-cell width
   is at most 2^(-k). Evaluate the two polynomials at every cell center
   by exact rational arithmetic.
6. Accept this k if both real center values are at least 4*2^(-k) in every
   cell. Otherwise proceed to k+1. On acceptance return
   `partition_lower = 2^(-k)` and
   `wronskian_lower = 2^(-k)/M^2`, together with k,R,M, the grid count and
   the exact minimum of the finitely many center values as certificate
   data.

Every operation at a fixed stage is finite and specified from N and
the original exact action/source data. No numerical tolerance, external
oracle, unknown spectral value, cutoff-dependent choice of coupling or
unknown positive minimum occurs in the algorithm.

**Soundness.** At an accepting stage, the grid variation is at most
2^(-k). The raw-Wronskian error is at most 2^(-k)/2 by (10), and the
partition error is at most 2^(-k)/(12M). Thus both actual functions are
at least 2^(-k) everywhere on (2). Since 0<Z_N<=M, (9) gives exactly
the returned normalized Wronskian lower bound. The partition bound is
for the original signed physical partition.

**Termination.** The two actual real functions are continuous and
strictly positive on the fixed compact rectangle by (4) and (9).
For the termination proof only, their smaller compact minimum is some
positive real number. The uniform errors at stage k tend to zero.
For every sufficiently large k each center value exceeds 4*2^(-k),
regardless of the changing grid, and that stage accepts. The positive
minimum has only proved termination of a specified search. It has not
been named as a quantitative supplier. The returned rational numbers
are total computable functions of the integer cutoff N.

The distinction matters: positivity without this integration and search
procedure would not give the cutoff-dependent margins required below.
This theorem does not claim that a whole N=36 lattice certification has
been executed. Its enormous finite computation is a constructive bound,
not a practical estimate of simulation cost. The adjacent finite verifier
checks the exact certificate operations and negative controls separately.

## 5. Complete physical source bounds and every response order

This section applies to the full source polynomial, not just the seven
entries used to find the margins. Expand the complete canonical source
exponential with all 12N^4 original source coordinates. For every source
subset compute its signed complete Pfaffian minor by (5), including the
empty coefficient. For products of current marks or arbitrary prescribed
finite source polynomials, first multiply those marks in the original
Grassmann algebra, with their odd signs, then perform the same complete
coefficient extraction. This retains every coincidence and contact.

Every resulting unweighted coefficient is a finite polynomial in m and
the quaternion coordinates. The original cubic defect also has its exact
1/beta factor. Finite beta derivatives, multiple defect marks and source
changes give finite Laurent-polynomial beta coefficients; the singular
point beta=0 is outside every domain used here. For such a coefficient
the sum of its absolute real and imaginary rational coefficients,
weighting positive beta powers by (4N+1) to that power and negative beta
powers by one, gives an explicit rational majorant when

\[
|m|\le1,\qquad |\beta|\le4N+1,\qquad\operatorname{Re}\beta\ge3.
\tag{11}
\]

Each quaternion coordinate remains real and bounded by one in these
integrals. The real part of beta is positive, so the absolute value of
the complete Wilson exponential is at most one. The same computed
coefficient majorant therefore bounds the raw coefficient throughout
(11). A sum of the majorants of all source subsets bounds the complete
finite Grassmann coefficient norm at once. This sum is finite; no high
source degree is discarded. For a prescribed parameter-independent
bounded continuous gauge coefficient, the same proof works with a
supplied bound on its norm in place of the polynomial coefficient sum.
A parameter-dependent spectator instead requires its stated holomorphic
parameter domain and a supplied bound there. Mere boundedness on real
parameters does not imply the response claim. The actual canonical
currents and source family require only the explicitly polynomial case.

All prescribed conversion factors to physical source units are retained.
If a source carries a known analytic prefactor rather than an integer
beta-Laurent factor, multiply its raw coefficient majorant by a rational
bound on that original prefactor on (11); use its original analytic
branch. For example in units with fixed physical period one and spacing
1/N, the factor
a^(-7/2)/g is N^(7/2) sqrt(beta)/2. Its positive-real branch is
holomorphic on Re beta>0 and on (11) its modulus is at most the rational
number N^4(4N+1). For the original spacing a=ell/N with another fixed
physical period, the complete factor ell^(-7/2) stays in that bound;
use a supplied rational upper enclosure of that specified physical
factor. This bound, or a sharper certified one, stays in the source
majorant. The Cauchy response below differentiates the complete
product and so includes every derivative of the prefactor. No such
factor is silently declared beta independent or an integer polynomial.

Let M_Z be the coefficient-sum majorant for the partition polynomial in
section 2, and let D=6N^4 be its maximum mass degree. On (11) its raw
mass derivative is bounded by D M_Z and its raw beta derivative by
12N^4 M_Z. At a real point of (2), choose the rational common complex
radius

\[
\rho=\min\left\{\frac12,
\frac{\mathtt{partition\_lower}}
 {4M_Z(6N^4+12N^4)}\right\}.
\tag{12}
\]

The entire product of disks of radius rho is contained in (11).
Integration of these two derivatives along straight segments gives
|Z(complex)-Z(real)|<=partition_lower/4. Hence its original physical
denominator is at least 3 partition_lower/4 in modulus there.

For any full raw source coefficient with majorant M_source, its original
normalized coefficient is holomorphic on a neighborhood of the disks
and satisfies

\[
|\text{normalized coefficient}|\le
\frac{2M_{\rm source}}{\mathtt{partition\_lower}},
\]

\[
|\partial_m^p\partial_\beta^q
       (\text{normalized coefficient})|
\le\frac{2M_{\rm source}}{\mathtt{partition\_lower}}
       p!q!\rho^{-p-q}\qquad(p,q\ge0).
\tag{13}
\]

These are complete normalized derivatives. Equivalently differentiating
the original finite integral inserts the full Majorana mass mark, the
full gauge-action mark, the explicit beta derivatives of the cubic
defect and every prescribed contact, and differentiates the common
normalization. Formula (13) bounds their complete sum with its original
signs; no derivative of a positive surrogate measure is substituted.
The sharper polynomial current/coupling bounds [2,5] remain available,
but no unproved strengthening of them is needed here.

Choose `current_bound` as the maximum of one and the bounds (13) with
p=q=0 for all six original amplitudes c_i,s_i,tau_i. These are rational
functions of the certified data. They bound those currents on the whole
complex disks, uniformly over every real base in (2).

There is also an explicit raw-to-normalized evaluation rule for these
polynomial source coefficients. At a rational parameter point of (2),
let the requested absolute normalized error be h>0, let z denote the
returned partition_lower, and replace M_source by max(1,M_source) if
necessary. Compute raw coefficient and partition enclosures with errors
e_source and e_Z obeying

\[
e_{\rm source}\le hz/4,\qquad
e_Z\le\min\{z/2,hz^2/(4M_{\rm source})\}.
\tag{13a}
\]

The approximate partition then has modulus at least z/2. Dividing the
two enclosed raw values, its error from the original normalized
coefficient is bounded by

\[
\frac{2e_{\rm source}}z+
\frac{2M_{\rm source}e_Z}{z^2}\le h.
\tag{13b}
\]

One deterministic stopping rule is to increase R until the right side
of (8) is at most

\[
\min\left\{\frac{hz}{4M_{\rm source}},
\frac z{2M_Z},\frac{hz^2}{4M_{\rm source}M_Z}\right\}.
\tag{13c}
\]

Every finite Laurent coefficient is evaluated exactly at that rational
positive beta, and (7) then computes the raw enclosure. For a known
computable analytic conversion factor, allocate half the raw error
budget to its rational interval enclosure and half to (8); use its
explicit norm bound and the finite product-error formula below.
The actual canonical residual currents need no such nonpolynomial
factor. The extension to a merely bounded continuous spectator above
supplies analytic upper bounds, not an algorithm for evaluating an
arbitrary noncomputable function.

For a finite product of separately integrated coefficients, keep the
individual normalized integrals and then multiply. If their exact
bounds are B_i and their certified errors are e_i, the product error is
at most product_i(B_i+e_i)-product_i B_i. Their derivatives use the full
Leibniz sum and (13). This supplies every finite independent-copy
comparison used below.

An exactly transported original source coefficient has the same value
after all its blocking, compensation and internal integrations as that
original coefficient, by the already accepted complete finite-source
identity in B08.1. The bounds just proved therefore apply to that value
and its full derivatives, separately for each independent history.
This is an equality of complete integrated physical coefficients. It
asserts no pointwise bound on a conditional coarse density, no change of
source, no reference-law comparison and no additional ultraviolet
locality theorem. Such additional requirements are not used by the
direct physical search specified next.

## 6. The exact graph of the unchanged physical mass prescription

Keep the original mixing symbol A. Temporarily regard the value denoted
by the original physical mass symbol mathfrak m as a graph coordinate,
before solving the equations. For every real base (m,beta) in (2) define
the two residuals by their complete expressions

\[
s_i+A\tau_i+\mathfrak m c_i,\qquad i=1,2.
\tag{14}
\]

Their domain is the entire independent product of (2) with both real
graph coordinates. Enumerate it by |A|<=J and |mathfrak m|<=J for
integers J>=1. Every finite original value is included; no bounded-mixing
assumption is made. The residual map and all its complete responses are
defined even where the original quotient is undefined. By (13) its
mass/coupling derivatives on a box are bounded by

\[
(1+2J)\mathtt{current\_bound}\ p!q!\rho^{-p-q};
\tag{15}
\]

its first derivatives with respect to its two graph coordinates are
the original tau_i and c_i, and all second derivatives in those graph
coordinates vanish.

The original identities s_1=partial_0^c c_2-2 tau_1 and
s_2=partial_0^c c_1-2 tau_2 give the exact residual identity

\[
\begin{aligned}
(2-A)\delta={}&c_1\partial_0^c c_1-c_2\partial_0^c c_2\\
&-c_1(s_2+A\tau_2+\mathfrak m c_2)
+c_2(s_1+A\tau_1+\mathfrak m c_1).
\end{aligned}
\tag{16}
\]

The graph mass cancels identically in the second line. At a zero of
both residuals, (4) and (16) imply delta!=0 and A!=2. Solving the
unchanged two equations gives exactly

\[
\mathfrak m=\frac{s_2\tau_1-s_1\tau_2}{\delta},\qquad
A=\frac{s_1c_2-s_2c_1}{\delta}.
\tag{17}
\]

Conversely every original point with delta!=0 has precisely these finite
values and both residuals vanish. Thus the whole zero-residual graph,
including nonzero physical masses, is exactly the original quotient's
graph. It is not merely an equality of critical zero sets. By (3), for
each beta in (2) a nonempty open subset of the original mass cap has
such graph points. The domain and the graph are therefore nonvacuous
at every admitted cutoff. No point with physical mass zero has been
assumed or constructed.

## 7. Sufficient determinant and physical precision at every candidate

Fix J>=1 and a positive rational requested physical error eta. Set

\[
\epsilon=\min\left\{
\frac{\mathtt{wronskian\_lower}}{4\mathtt{current\_bound}},
\frac{\eta\,\mathtt{wronskian\_lower}}
 {4N(2+J)\mathtt{current\_bound}}
\right\}.
\tag{18}
\]

If the absolute values of both complete residuals (14) are at most
epsilon, their antisymmetric contraction with the current pair is at
most 2 current_bound epsilon. Equations (4),(16),(18) then prove the
absolute physical determinant margin

\[
\boxed{|\delta|\ge
\frac{\mathtt{wronskian\_lower}}{2(2+J)}>0.}
\tag{19}
\]

This is on the actual candidate's original full physical law. The
right side has no unevaluated physical amplitude. Both independent
integrations and the common original partition in delta are unchanged.
The value A=2 cannot meet (18); no division by 2-A is used before its
nonvanishing has been established.

Subtracting (14) from the two equations solved by (17), and using the
original Cramer identities, bounds the error of the graph mass and
mixing relative to their exact original quotient values by

\[
|\text{original quotient mass}-\mathfrak m|,
\ |\text{original quotient mixing}-A|
\le\frac{4(2+J)\mathtt{current\_bound}\epsilon}
           {\mathtt{wronskian\_lower}}
\le\frac\eta N.
\tag{20}
\]

Thus on any sequence certified with positive rational eta_N tending to
zero, N times the graph mass tends to zero if and only if N times the
original quotient mass tends to zero. There is no stronger physical
definition here. Every original regular point embeds exactly, with
zero numerical residual and zero mass error, at every cutoff. The
choice eta_N is a certificate precision and imposes no new decay rate
on that original physical mass. Every finite mixing and mass value is
covered by increasing J; its explicit loss is already in (18)--(20).

For an actual numerical search at rational graph coordinates, apply
(13a)--(13c) to each current with h=epsilon/[4(1+2J)]. The resulting
residual evaluation error is at most epsilon/4. Evaluate the exact
coupling (1) in a rational interval of width at most
epsilon rho/[4(1+2J) current_bound], using (21). Its additional residual
error is at most epsilon/4 by (15). Thus a computed residual enclosure
of modulus at most epsilon/2 certifies the full epsilon bound in (18).
The general acceptance rule is that the modulus of the computed value
plus its certified total error is at most epsilon; epsilon/2 is just
the initial sufficient case with the preceding two quarter budgets.
If a strict physical candidate is closer to the boundary than these
initial budgets permit, halve both budgets repeatedly; this eventually
decides every strict candidate inequality. Exact graph points satisfy
every positive tolerance. All independent-product errors, if that
equivalent evaluation is used, remain those of section 5.
By continuity, an exact graph point lies in a positive neighborhood of
strict residual acceptance in some larger integer coordinate box. A
dense rational enumeration of bare mass and the two graph coordinates,
with the exact coupling certified as above, therefore retains every
such neighborhood. This does not establish a graph point of small
physical mass; that is the still separate existence problem.
The coupling in (1) is also certified from rational data: for
x=(N-1)/(N+1),

\[
\log N=2\sum_{j=0}^{R}\frac{x^{2j+1}}{2j+1}
+\text{a positive remainder at most }
\frac{2x^{2R+3}}{(2R+3)(1-x^2)}.
\tag{21}
\]

Use its shrinking rational interval and the complete beta-response
bound to include that input uncertainty. The physical coupling remains
exactly (1). No rounded coupling is substituted in the theorem.

## 8. Quantitative quotient neighborhoods and all response orders

For a candidate satisfying (18), write d for the explicit rational
right side of (19), just within this section. Put

\[
r=\min\left\{\frac\rho2,
\frac{d\rho}{64\mathtt{current\_bound}^{\,2}}\right\}.
\tag{22}
\]

On each radius-r complex product disk centered at that candidate, each
current remains bounded by current_bound. On the larger radius-rho/2
disk, its first mass or beta derivative is at most
2 current_bound/rho by Cauchy's formula. Each determinant derivative
has four product terms and is at most 8 current_bound^2/rho. Integrating
the two derivatives over the two complex displacements in (22) gives
|delta(complex)-delta(real)|<=d/4. Consequently |delta|>=d/2 there.
Both original Cramer numerators are at most 2 current_bound^2. Their
quotients therefore obey, for every p,q>=0,

\[
\boxed{
|\partial_m^p\partial_\beta^q\mathfrak m_{\rm original}|,
\ |\partial_m^p\partial_\beta^q A_{\rm original}|
\le\frac{4\mathtt{current\_bound}^{\,2}}d
       p!q!r^{-p-q}.}
\tag{23}
\]

The complete source coefficients themselves still obey (13), and their
products and derivatives use its full Leibniz sums. Equations
(12),(13),(18),(19),(22),(23) are explicit cutoff-, coordinate-box- and
precision-dependent bounds supplied by the terminating algorithm.
They suffice to evaluate the exact graph, certify each candidate's
original determinant, control physical mass error and transport that
control in a stated neighborhood. No unproved inverse response in the
bare-mass direction is required; root location or uniqueness is not
inferred from an upper response estimate.

## 9. Exact scope of the completed conditioning statement

The independently fixed domain is the whole original signed cap and
the coupling rectangle (2), with an exhaustive set of finite graph
coordinate boxes. It contains the same interacting coupling family
(1) at every admitted cutoff. The normalized full-source graph map is
well defined and quantitatively controlled everywhere on that domain.
The physical Wronskian lower margin is certified on the entire domain,
before any candidate or denominator has been inspected. Every candidate
reaching the explicit precision (18) has the original determinant and
all physical response bounds (19),(23). Every original regular point
belongs to the exact graph and all original physical zero-mass
sequences are retained.

This supplies the well-posedness and sufficient conditioning for the
direct original-residual search just specified. It uses the original
physical prescription in an exactly equivalent graph representation,
as allowed by the unchanged parent acceptance. It does not relabel a
denominator-selected regular subinterval as a critical domain. The
accepted noncritical-domain theorem supplies nonvacuity through (3),
while the new global strictness and complete certification supply the
actual-domain conditioning and physical precision.

No successful small physical mass, exact critical root, simultaneous
solution for an additional prescribed output coupling, compatible
critical trajectory, or renormalized critical source/locality domain
is proved. Those existence and identification conclusions remain in
B08.3--B08.5 and the other original milestones. The direct construction
here uses no reference law and requires no additional C14/C15 theorem.
Its quantified losses may be very large; all are paid explicitly in
the certificate precision instead of being suppressed or presumed
small. Distinct scientific and scope review is required before applying
this theorem to any scoring record.

## Inputs and verification boundary

The complete immutable input files and their exact Git blobs and
SHA-256 values are in `../inputs/source_registry.json`; the original
condition and spectral identity are additionally pinned in the adjacent
strictness and scope registries.

1. `../inputs/source_transfer_theorem.md`: original signed partition,
   complete coherent source hierarchy and physical transfer positivity.
2. `../inputs/all_order_full_current_mass_jets.md`: previously accepted
   complete mass responses, imported only within their stated domain.
3. `../inputs/absolute_original_determinant_anchor.md`: all-coupling
   nonzero original determinant polynomial and its exact leading anchor.
4. `../inputs/original_ward_running_domains.md`: original simultaneous
   coupling and regular-domain statement, without critical-domain claims.
5. `../inputs/full_complex_coupling_response.md`: complete complex
   coupling/source responses and contacts; its sharper bounds are optional.
6. `../shape/strict_physical_wronskian.md`: new whole-cap strictness,
   with its separately reviewed physical holomorphic-pole proof.
7. `../scope/equivalent_prescription_and_domain_audit.md`: the frozen
   unchanged gate clauses and the exact original-prescription requirements.
8. `../inputs/current_and_ward.md`: complete original Wilson matrix,
   clover leaves, currents, cubic defect and canonical conventions.
9. `../inputs/original_condition.md`: original six integrated readouts,
   quotient, independent-copy identities and physical mass limit.

The finite rational verifier is authored separately in
`../conditioning_checks/`. Its Haar, finite full-Grassmann, Taylor,
grid and independent-copy examples test the certificate mechanism.
They do not execute the full admitted N>=36 physical integral and do
not replace the analytic strictness or termination arguments.
