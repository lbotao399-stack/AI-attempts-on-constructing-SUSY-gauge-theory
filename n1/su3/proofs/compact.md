# Integration over the full compact fibre at small coarse curvature

OpenAI Codex, 2027-01-01. C11 and C12. Use the frozen versions of the
[relative fill](../../research/overlap_adjoint_20261205/continuation40/uv/intrinsic_hard_fiber_geometry.md),
[finite polynomial kernels](../../research/openai_november_reproduction_20261201/overlap/GUARDED_CHUNK_NETWORK_EXPANSION.md),
[coefficient expansion](../../research/openai_november_reproduction_20261201/overlap/EXACT_FIRST_COMPACT_REAL_COEFFICIENT_GAS.md),
[real jets](../../research/openai_november_reproduction_20261201/overlap/REAL_COARSE_JETS_OF_COMPACT_COEFFICIENT_GAS.md)
and [rare tags](../../research/overlap_adjoint_20261205/continuation40/uv/rare_tags_with_fixed_whitening.md).
Here we give the application, including the extension used for real
derivatives of long kernels after a field-dependent coordinate change.

## 1. Domain and result

Use $0\le m\le1$, $0<g\le g_0$, $\beta=6/g^2$ and coarse links $B$
with $\max_p\|1-B_p\|_{\rm HS}\le\theta_0/2$. The constants below
are independent of period, spin seam, scale label and holonomies.
We specify their order of choice. For a prescribed finite $k$ we
bound the logarithm of the [physical block](block.md) with all
coordinates, retained radius two and a positive radius for every
original left tag. The logarithm is taken **before** retained Berezin
integration. Its scalar body includes every constant in [finite §1](finite.md).
The output bound per root is
\[
 C_k(1+|\log g|+g^{-2}).
\]
Its difference from the logarithm restricted to the good region
defined in §6 is at most $C_k e^{-c\delta^2/g^2}$ in the same norm.
These are uniform one-step statements on the input class in §5.
The microscopic density is in the class.

Use canonical exterior coefficients with absolute sum weighted by
the product of tag radii and $2^{\#\chi}$. Include arbitrary coordinate
tags for all 32 entries at every fine site. Additional rows act with
their actual weights. For a local source family require a finite
weighted incidence sum of row entries on connected supports as below,
including path, orbit and tag locations and the specified real jets.
This holds in particular for the coordinate family and finite-range
smooth bounded transports with bounded derivatives through $k$. For
longer paths or physical test normalizations charge their actual sum.
The same coefficient norm includes Taylor coefficients through order
$k$ of real coarse links in exponential coordinates, with radius $\rho$,
multi-index factorials in the denominators. Use the truncated Taylor
product for marks only. Both algebras have product bound one.

For connected terms with support $X$ use
\[
 \mathcal B_s=\sup_x\sum_{X\ni x} e^{s|X|}\|\text{term}\|,
\]
summing distinct labels separately. Sites here are coarse cells,
with elementary variables indexed inside them. Use supports containing
all integration variables on which a term depends, all field endpoints
and chosen connecting paths. Coarse links are fixed parameters. Attach
paths to derivative labels as in §4. A constant per cell has support
one, and a scalar sum is marked by its summation location. This controls
the response to varying the background through the specified order.
The values of a stationary centre need not be functions of a finite
set of background links. The estimate does not give a finite dependency
radius for that centre. Keep a positive spare exponent by decreasing $s$.

## 2. Relative action on the entire chart

Use the exact root tree of [quartic §2](quartic.md) and put $U^0=1$
internally, $U^0=B$ on every corresponding crossing. The reference
face is one except at a double crossing, where it equals the coarse
face. The root-fixed action is free even for a central connection or
a connection with a nonabelian stabilizer. Indeed a site map preserving
the tree is constant on each tree and equal to one at its root. We
change variables by 80 probability Haar translations per cell, leaving
240 free links. For arbitrary tagged rows keep their transformed
dependence on all 80 orbit variables inside the integral.

Write $U_e=\exp(v_e)U^0_e$ in orthonormal anti-Hermitian HS coordinates.
The same at most 18 interchanges apply to the actual coarse line.
All admitted $v$ have $|v_e|<0.16$ since each eigenangle equals
$2\arcsin(|1-e^{i\alpha}|/2)$ in absolute value and the chord is
at most $18/120$. Their sum is zero by the determinant. The exponential
density is smooth and strictly positive throughout $|v_e|\le 1/2$.
Indeed in any diagonalization its Jacobian relative to its value at
zero is $\prod_{i<j}\operatorname{sinc}^2((\alpha_i-\alpha_j)/2)$,
from integrating $\exp(-t\,\operatorname{ad}v)$ over $[0,1]$.
Both Cartan directions have eigenvalue one in the differential.
There is no division by a Vandermonde or restriction to regular orbits.

For two fields $U,V$ in this chart on the same fibre, put
$u=v(U)-v(V)$ and $\tau=\max_p\|1-V_p\|_{\rm HS}$. The fill gives
fixed local lists with bounded incidence, repetitions allowed, with
\[
 |u_e|^2\le C_f\sum_{p\in I_e}G_p+
       C_f\tau^2\sum_{l\in I'_e}|u_l|^2,\qquad
 G_p=\|U_p-V_p\|_{\rm HS}^2.                                  \tag{1}
\]
In fact a face conjugated by a varying path contributes at most
$\|U_p-V_p\|_{\rm HS}+2\tau\|A(U)-A(V)\|_{\rm HS}$ since one
conjugates $V_p-1$ in the second difference. Telescoping that path
and the fill, using the Lipschitz log on this ball and squaring proves
(1). Inverse orientations have identical bounds. The lists include
only fixed-length words, with original wraps. This proof is independent
of the flux sector of the configuration in the untwisted integral.

At $V=U^0$, linearize (1) along $tu$, sum and absorb the
$O(\theta_0^2)$ error. The Hessian of $S=\sum_p\|U_p-1\|_{\rm HS}^2$
is twice the square of this differential plus an operator of norm
$O(\theta_0)$ by bounded incidence. Its spectrum lies in $[c,C]$.
As in quartic §2 the inverse geometric series has summable rows, and
the gradient is $O(\theta_0)$ in supremum norm. The contraction
therefore gives the actual stationary $v_*=O(\theta_0)$, with strict
collar margin, Hessian $H_*$ in a fixed positive interval and
$\max_p\|1-P_p(v_*)\|\le C_*\theta_0$ in HS norm. All this holds on
the larger domain of cap $\theta_0$ for real differentiation. Set
$V=U(v_*)$. In the difference of actions subtract the zero total first
variation. Face by face what remains is $G_p+D_p$ with
\[
 D_p=2\Re\operatorname{tr}[(V_p-1)^*(U_p-V_p-dU_p(v_*)u)].
\]
Its second derivatives cost $C\theta_0$. Fix $q=C_f C_*^2\theta_0^2$,
$\alpha>0$ below the reciprocal maximum face incidence, $h=\alpha/C_f$.
The atoms
\[
 R_e=\alpha\sum_{I_e}G_p-h|u_e|^2+hq\sum_{I'_e}|u_l|^2,\qquad
 R_p=(1-\alpha\,\#\{e:p\in I_e\})G_p
\]
are nonnegative by (1), using multiplicities throughout. Thus the
exact difference is
\[
 \sum_a R_a+\sum_p D_p+\sum_l h(1-q\,\#\{e:l\in I'_e\})|u_l|^2.     \tag{2}
\]
The last coefficients exceed $h/2$ for small $\theta_0$. Each $R_a$
vanishes to second order at zero. Smoothly saturate the inputs $u$
of $R_a,D_p$ radially outside radius $0.22$ to radius at most $0.35$.
They retain nonnegativity or $|D_p|\le C\theta_0\sum_{l\sim p}|u_l|^2$
respectively. Leave the last quadratic unchanged. Insert a smooth
chart factor equal to one up to $|v_e|=0.17$ and zero by $0.20$.
For small $\theta_0$ the retained chart lies within the unchanged
range of $u$. By the support implication all these changes preserve
the exact Haar integral, including its real coarse derivatives.

## 3. Finite dependence of the fermion factors

Use precisely $L,G,A_c,M,H_s$ in [lift §§1,5](lift.md). The following
construction provides local functions on unrestricted tuples, needed
when factors are integrated separately. For a finite polynomial kernel
with actual operator bound $b$, multiply each block by
$\xi(\|P_{xy}\|_{\rm HS}^2/(32b^2))$, where $\xi$ is smooth in $[0,1]$
in value, one through argument 2 and zero from 4 on. Then each term
is bounded by $2\sqrt{32}\,b$ everywhere and unchanged near every
admitted tuple. Keep its whole connected dependency ball.

Use weighted row and column sums of block norms as well as the rooted
sum above. Products join at one endpoint, giving multiplicative
row and column bounds. For a rooted bound mark the factor containing
the root, sum out both ends of the remaining factors by rows and
columns, and sum the choices of mark. In trace sums use dimension 32.
For the sign series let $P=I-H^2/49$, so $\|P\|\le97/98$ on the
actual collar. Choose a fixed $N$ with
$2\sqrt{32} C(N+1)^4(97/98)^N<1/16$, where the ball count at range
$2N$ suffices for $C(N+1)^4$. Guard $P^N$ and the residues $P^j$,
$j<N$. At sufficiently small positive support exponent each weighted
row and column sum of the long block is below $1/8$. Its rooted sum
is finite by the two endpoint ball counts. Concatenation for every
power in the binomial series of finite §2 now gives a geometric tail
also at a root, since at most linearly many factors can be marked.

For $K=I-L/A$ choose $A>4/c_L$, $c_L=1/30000$. Since $\|L\|\le2$,
$\|K\|\le(1-2c_L/A+4/A^2)^{1/2}<1$. Split $K=K_0+E$ at a finite
sign degree $T$, with $\|K_0\|\le q_0<1$ uniformly for large $T$.
Use the actual finite polynomials to guard the entries of powers
of $K_0$. A block length $N'$ with
$2\sqrt{32} C(N'T+1)^4 q_0^{N'}<1/16$ and a further decreased
exponent suffice. The weighted row and column bounds of
$R_0=\sum_{j\ge0} K_0^j$ are at most
$C'\sum_{j\ge0}(jT+1)^4 q_0^j=O((1+T)^4)$ by summing residues then
geometric blocks. Thus choose $T$ before $N'$ so the geometric
sign tail makes $Y=R_0 E$ smaller than $1/8$ in both norms. On
the support we obtain the exact identities
\[
 G=A^{-1}\sum_{i\ge0}Y^i R_0,\quad
 \log\mathrm{Pf}(CL)=16V\log A-
 \tfrac12\Re\sum_{i\ge1}\operatorname{Tr}(K_0^i+Y^i)/i.
\]
The second uses absolute determinants of $A(I-K_0)(I-Y)$
and positivity. All sums converge also in rooted norm. They have
an exponential reserve in total block count by slightly increasing
the geometric bounds, using continuity of the convergent inner
sums and strict outer inequalities. The finite $Q$ and orbit words
and all three quadratic blocks inherit these estimates. With
coordinate tags contraction of two endpoint blocks into canonical
exterior coefficients costs at most $32^2$ times the entry bound
and the two radii, only at the two external ends. Products of
bounded row families cost their weighted sums.

## 4. Coordinate change and coarse derivatives

Take $u=g T_J\phi$, $K_J=T_J H_*T_J-I$ exactly as in quartic §4.
The row, column and exponential estimates there only used a finite
range and a uniform spectral interval. One $\phi$ is a real
eight-vector. Let $p$ be the standard eight-dimensional Gaussian
probability of $|\phi|\le r$. Write $\mathcal J$ for the density
of normalized Haar in §2. The exact scalar outside the expansion is
\[
 3^{-16V_c}e^{486\beta V_c}g^{1920 V_c}(2\pi)^{960 V_c}
 (\det T_J)p^{240 V_c} e^{-S(v_*)/g^2}
 \prod_e\mathcal J(v_{*e})\prod_p w(V_p)\,\mathrm{Pf}(CL_*).           \tag{3}
\]
Here and below a product over free links is intended for the Jacobian.
Also extract $\exp(\chi^TA_{c,*}\chi/2)$. Put the **whole** mixed
block and source pair inside the expansion with their orbit dependence.
Only the orbit-independent retained block and log Pfaffian are
subtracted at the stationary value term by term. Haar, smooth chart
and collar factors remain as ratios to their strictly positive
reference values. No division by a rough weight occurs. Formula (3)
uses $6\cdot81$ Wilson constants per coarse cell and precisely one
determinant of the linear change.

For each real coarse derivative of $v_*$ solve the differentiated
stationarity equation with $H_*^{-1}$. At first order its forcing is
a bounded finite-range tensor. Higher orders use finite sums of
products of lower derivatives with local higher derivatives of $S$.
The inverse power series used in §2 gives $Ce^{-ad(x,y)}$ between
endpoints by range and geometric decay. Attach a shortest path to
each such inverse edge. Induction gives trees of at most $C(k)$
local vertices and inverse edges at order at most $k$. Summing
from leaves gives a finite rooted exponential bound. If a path
site is the anchor, sum both endpoints first with the remaining
decay, since the two distances to the anchor sum to the path length.
Apply the same differentiation to the finite polynomial $T_J$.
The log determinant uses the finite-range positive $T_J$, dividing
by its upper spectral bound and taking the trace series in one minus
that quotient. The grouped power argument of §3 with block size
eight proves its rooted estimate including finite derivatives.
The same derivative argument for §3 replaces at most $k$ fixed
blocks by bounded derivative tensors. A polynomial in the total
block count is absorbed by its exponential reserve.

For long factors these supremum estimates must hold even for
unbounded integration variables. In **only** the fermion networks
and external local rows one can first smoothly saturate each
$g\phi_i$ outside a fixed radius larger than
$0.22\sup_J\|T_J^{-1}\|_{\rm row}$. Indeed nonzero chart factors
imply the unsaturated values are inside that radius by the inverse
bound of quartic §4. This auxiliary operation is independent of
coarse derivatives, so $T_J$ and every one of its marked terms
now act on uniformly bounded inputs. It preserves the physical
integral identically on the larger real domain. Enlarge each
integration support by the finite whitening neighbourhood. Coarse
response paths are counted in weights and anchoring only, never
as additional Gaussian dependencies. The logarithm of (3), including
all real jets, consequently has rooted bound
$C_k(1+g^{-2}+|\log g|)$ at a reduced exponent. The retained
reference quadratic has bound $C_k$.

## 5. Integration including interactions

Relative to the product standard Gaussian, (2) gives the residual
quadratic pairs of $K_J$ and the exponentials of minus each Taylor
remainder beyond degree two of $R_a,D_p$ divided by $g^2$. The
onsite quadratic has no remainder. For each independent Gaussian
site use the identity
\[
 d\gamma=p(d\gamma_{\le r}+p^{-1}\mathbf1_{|\phi|>r}d\gamma),
\]
where the first probability is conditional. Expand over the set
of sites choosing the second summand. Call them cores. This is
an auxiliary split at a **fixed** $r$. Treat the residual pairs,
local action, Haar and collar ratios and all reference-subtracted
networks through a finite block count $L$ as short factors.
Their restrictions meeting a core are kept intact. Short factors
missing all cores are expanded as $1+(f-1)$. Expand all long
factors in the same way everywhere, also all terms containing
original source tags, whose radii can be reduced.

For the interacting class allow in addition arbitrary even atoms
$I_X$ at the gauge integration input, gauge covariant with the same
seams, real scalar and supported on connected sets. In the real
coordinates above require
\[
 \sup_x\sum_{X\ni x}e^{(s+2a)|X|}
       \|\exp I_X-1\|_{\le k,\rho}\le a/16.                         \tag{4}
\]
Include response paths in the weighted sum, also when the root lies
on them. Take the supremum on extended local tuples. One sufficient
condition is the same sum for $I_X$ bounded by $a/(16e)$ with each
norm at most one. Use the same expansion everywhere for these factors.
An actual later input must supply the same uniform stationary,
positive quadratic, kernel and coordinate estimates for its own
inherited terms and (4) for the remaining interaction. This covers
the original first input with $I=0$ and perturbations of any exterior
degree. It makes no replacement of an inherited matrix by the bare one.

Attach to each core site the union of short supports meeting it and
the site itself. Join core sites with intersecting unions into one
component $C$ of support $X_C$. Thus distinct such components have
disjoint supports, $|X_C|\le K_*|C|$, with $K_*$ independent of volume.
Take the exact product of factors touching the component with its
restricted measures. All other selected factors are separate labels.
Group those labels and components by intersection of supports and
integrate each joined set, including its orbit Haar variables. Sites
outside all joined sets integrate to one. The rules are internal to
each joined set since a prohibited meeting with a core would join
the two labels. Disjoint joined sets are therefore exactly compatible,
including when a declared support is a superset of a dependency.
One can unpack the expansion in reverse to recover the chosen core
set and every single factor choice. All scalar and even tagged terms
commute. This proves the disjoint-set representation on finite label
truncations.

Here is a simultaneous absolute estimate for its rough integrations.
Let $H_+,H_-,H_{\rm site}$ be the summed Hessians of $R,D$ and
the last term in (2), respectively. For any subset $A'$ of the
positive terms, with $V_a=T_J R_a''(0) T_J$,
\[
 I-\sum_{a\in A'}V_a\ \ge\
 -K_J+T_J(H_{\rm site}+H_-)T_J.
\]
The right side exceeds a fixed positive multiple of identity since
$H_{\rm site}\ge hI$, $\|H_-\|\le C\theta_0$ and $T_J$ has a
positive spectral lower bound. A rough exponential of $R_a$ costs
at most $\exp(\phi^TV_a\phi/2)$ by nonnegativity. For any rough
subset of $D_p$ both the actual and quadratic contributions cost
at most $C\theta_0\sum_{X_C}|\phi_i|^2$ in the exponent by incidence
and bounded $T_J$. Restrict the comparison to vectors zero outside
$X_C$. Arbitrary residual pairs cost at most
$\|K_J\|_{\rm row}\sum_{X_C}|\phi_i|^2$. Thus first reducing
$\theta_0$, then increasing $J$, leaves a Gaussian precision
$\lambda>0$ even after reserving a fixed fraction for marked moments.

Indeed real derivatives of order at most $k$ of a rough remainder
exponent have polynomial bounds in local $|\phi|$ with no inverse
power of $g$. Its value and first derivative in $u$ vanished
identically before division by $g^2$. Taylor's integral formula
therefore supplies two powers of $g$ even after differentiation,
since each $u$ and its jets contain $g$. Derivatives of the smooth
Haar, chart and collar factors cost polynomial moments directly,
including at their zeros. At most $k$ such moments cost a fixed
fraction of the precision by $|P(y)|\le C_\epsilon e^{\epsilon|y|^2}$.
Their response attachments have the estimates of §4. The unmarked
short ratios and network exponentials together cost
$\exp(C_*|C|)$ from bounded incidence, the rooted sum of the
short logarithms and $p^{-|X_C|}$ with $p\ge1/2$. The finitely
marked versions cost additional constants and powers of $1+|C|$.
Take pointwise norms of the other selected factors outside these
integrals. Good variables outside rough supports have probability
measure. For each core component the remaining absolute density
bound is consequently
\[
 e^{C_*|C|}(2\pi)^{-4|X_C|}e^{-\lambda\sum_{X_C}|\phi_i|^2/2}
 \prod_{i\in C}\mathbf1_{|\phi_i|>r}\,d\phi_{X_C},                   \tag{5}
\]
before polynomial marked prefactors. In particular at no point was
a probability conditioned on an arbitrary rough exterior estimated.

We detail the choices ensuring a strict connected bound. For each
primitive take as price its integrated estimate from (5) or the
supremum of its deviation from one, as appropriate. An arbitrary
target budget below $a/4$ for the original unmarked primitive sum
with weight $e^{(s+2a)|X|}$ is obtained as follows, taking for
example $a/16$ as the target.

* The fixed blocks of §3 have exponential tails in block count.
  Enlargement by $T_J$ multiplies support cardinality by at most
  $C(1+J)^4$, and allows at most that many old anchors per new
  anchor. Choose $s,a$ small fixed multiples of $(1+J)^{-4}$.
  Then $L=\lceil C_1\log(2+J)\rceil$ makes the long sum $o(a)$
  by taking $C_1$ large. Use $\|\exp F-1\|\le e\|F\|$ for
  $\|F\|\le1$.
* The short union of a core lies in a ball of radius $C(J+L+1)$.
  Thus $K_*$, maximum adjacency degree and the unmarked $C_*$
  in (5) grow at most polynomially in $J$. For the last use the
  rooted sum after enlargement, without counting all short words
  separately. Integration of (5) with half the precision retained
  for core penalties costs at most $(2/\lambda)^{4|X_C|}$ for
  $\lambda\le1$. Connected cores of size $n$ touching a fixed
  anchor through their union cost at most the ball count times
  $\Delta^{2n}$ possibilities by a depth-first walk, where
  $\Delta$ bounds adjacency. A fixed sufficiently large polynomial
  $r^2$ in $1+J$ therefore makes the total $o(a)$ even with the
  weaker penalty $e^{-\lambda r^2 n/8}$ and an extra $2^n$.
* Residual good pairs cost $Cr^2\|K_J\|_{\rm row}$ with at most a
  polynomial enlargement for a connecting path of length $O(J)$.
  Their sum is $o(a)$ by the exponential estimate. Fix $J$ large.
  Good Taylor exponents cost $O(gr^3)$ by smoothness. Other short
  good deviations cost $O(gr)$ by the log chart and stationary
  margin. All remaining short counts are now fixed. Take $g_0$
  small and positive source radii small enough for the weighted
  mixed and source-contact sums from §3.

At these choices the sums of every fixed positive mark order are
finite. For long factors use the exponential reserve of §3 and
the saturation in §4. For a rough core sum the polynomial marked
prices against the remaining exponential margin, summing from
the attached path if it contains the anchor. On good supports
the remainder and its jets retain $O_k(gr^3)$ by the same Taylor
integral. If necessary reduce the exponent and choose it initially
below the path reserve. Reducing $\rho$ now makes the total including
(4) at most $a/4$. All comparisons are uniform on the chosen real
domain. They are valid for each fixed $k$.

For clarity, a tree rooted at a primitive of support $X$ costs
at most $e^{a|X|}$ in children if their per-site rooted sum is
at most $a$. This follows by expanding the exponential with
unordered children, allowing repetitions. Distinct connected
subsets are counted by choosing a spanning tree. Iteration from
zero then bounds the joined weight with exponent $s+a$ by $a$.
For the logarithm, expand the formal disjoint-set sum by the
factors $1-\mathbf1_{\rm intersect}$ on labeled pairs, also for
repeated labels, with $1/n!$. Taking log selects connected graphs
by decomposition into components. For each deterministic edge order,
connected graphs giving one Kruskal tree are that tree with arbitrary
subsets of edges later than every edge on their tree path. Summing
their alternating signs has absolute value at most one. The same
tree bound therefore applies again at exponent $s$, with child
factorials supplied by $1/n!$. The strict initial margin permits
a common increase of all activities, hence limit passage from finite
truncations and termwise differentiation. Added paths for marks
are available for the upper bound on children and anchoring. Actual
compatibility still tests the original integration supports. This
proves convergence of the full connected logarithm with bound $a$.
At real physical input its constant term is the real logarithm
by exponentiation and positivity, also with the extra real scalar
of (4). Restoring (3) and the quadratic proves the asserted budget.

## 6. The complete complementary integral

Put $A=\sup\|T_J\|_{\rm row}$ and fix small $\delta>0$. GOOD
means every $|\phi_i|\le R=\delta/(gA)$, with $g_0$ reduced to
ensure $R\ge r$. This implies $|u_e|\le\delta$ and fine plaquette
chords at most $C_*\theta_0+C\delta$. A violation in a free log
requires a rare site in its fixed whitening neighbourhood. A family
of violations permits a disjoint subfamily of neighbourhoods of
size at least its cardinality divided by their maximum intersection
degree plus one. Each witness has finitely many choices. This accounts
also for the bounded incidence enlargement for relative plaquette
events by the finite product inequality.

Insert the ordinary polynomial
$\prod_i(1+t_i\mathbf1_{|\phi_i|>R})$. All event marks lie on cores.
For marked sites $K\subset C$, (5) gives a bound
\[
 \exp(C_*|C|)(2/\lambda)^{4|X_C|}
 \exp[-\lambda(r^2 |C|+R^2|K|)/8].
\]
Use one quarter of the precision for each penalty, leaving half
for integration. At tag radius $\exp(\lambda R^2/16)$ summing
subsets costs at most $2^{|C|}$ as reserved. Thus the entire
connected logarithm converges in the ordinary power series norm,
including repeated event powers. At zero tags one has the complete
integral, at all tags $-1$ the GOOD integral. Both have positive
scalar body at zero sources since a strict open set at the centre
survives. Terms in their log difference contain at least one mark,
so the complete difference costs $a e^{-\lambda R^2/16}$, with
every physical degree and every specified jet. The reference terms
are identical. The unconnected complementary polynomial equals
the GOOD polynomial times the exponential of this difference minus
one in parentheses. Re-expansion restores all disconnected terms,
with the original extensive scalar. No probability for a signed
coefficient was inferred from a scalar mean.

For ultraviolet levels $j$ counted from a fixed physical resolution,
if $g_j^2\le K/(j+j_0)$ and the same stated domain holds, the sum
of these local errors is bounded by
$a e^{-b j_0}/(1-e^{-b})$, $b=\lambda\delta^2/(16A^2K)$.
This is a sum in current cell units. For a separate global history
give each coordinate one tag for GOOD, BAD or EXTERIOR. Use EXTERIOR
when the coarse cap or chart fails. These disjoint measurable labels
cost one at unit positive partition-tag radius. They include center
holonomies, nonregular orbits and all sectors of the actual integral.
No flux insertion is made in the vacuum. The chart exterior has
zero original weight on the admitted coarse domain. Coarse data
outside that domain remain in the history at their full price.

More precisely [block §4](block.md) transports the tagged relative
density at radius two, retaining all original and cross-scale
contacts. In canonical coefficients one fine mean row has absolute
sum at most $\sqrt8/(9\sqrt3)$ by orthogonality. The contraction
cost per slot is at most $2\sqrt8/(9\sqrt3)+1/\sqrt2<2$ by the
same minor bound. The input envelope there is in a projective row
norm. If a canonical input envelope is needed directly, the quadratic
has canonical norm at most $2\sum_{ij}|[C(D_m-2)]_{ij}|$, a constant
times $V$ by finite §2 exponential locality with 32 entries per
site. Use the actual absolute row sums for external tags. At general
partition radii $z\ge1$ add $240\log z$ per coarse cell. A density
bound $e^{k_j V_j}$ becomes $e^{(81 k_j+d_j)V_{j+1}}$ with $d_j$
the tag and any removed scalar reattachment cost. Thus at depth $l$
its exponent per cell is $81^l k_0+\sum_{j<l}81^{l-j-1}d_j$.
This exact envelope does not confer exponential suppression on
EXTERIOR. Establishing reentry there or a compatible substitute
on actual successive outputs belongs to C15. No product of tail
probabilities across levels or normalized massless estimate is used.
