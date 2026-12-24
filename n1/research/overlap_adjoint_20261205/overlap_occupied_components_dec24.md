# The integrated components and the two required low orders

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [integrand](overlap_occupied_integrand_dec24.md) and
[mixed](overlap_occupied_mixed_dec24.md) through
**6e764a3705bbce7962a73f2061e0b61e43e40006**.
We use the estimates of [November §§7–12, (13.2),
(14.1)–(14.3), (119.4)–(119.5)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We give the changes to the hypotheses, the factor lists
and the absolute bounds. Throughout, the sign on $E$ is
that of the exponent in startup (1).

## 1. Parameters and conclusion

Use the stationary geometry, with
$$
 y=x+\ell,\quad \ell=\frac{11}{3\pi^2}\log L,\quad g=y^{-1/2},
 \quad S_y=e^{(\log\log y)^2},\quad t=\tau(y)=g S_y,
 \quad b(y)=\lceil(\log y)^2\rceil,\quad w(x)=g\tau(x).
$$
Write $b=b(x)$, $t'=\tau(x)$ on output. Require
$n_s\ge N_0 b$ at each scale with $N_0$ large enough
for all lifted rectangles in the step. Take a finite
list of required fixed output cover exponents before $L$,
including a reserve at every use of the tree sums.
Take $L$ sufficiently large, then $h$ sufficiently large,
then $x$ sufficiently large, finally enough period for
these bounds. Constants denoted by $C$ in a leading
block estimate can be fixed before $L,h$; $C_L$ and
$C_{L,h}$ allow dependence on the indicated choices.
In rough estimates write $p$ for a member of a finite
list bounded by $C_{L,h}(1+b+S_y)^C$. Its power can
increase finitely often. In particular $g^\alpha p$
tends to zero for every fixed $\alpha>0$.

Use the anchor norm of (119.5) for $E$: for each
coefficient at support $X$ with anchor $o\in X$, take
the maximum of the value and derivatives through six in
left link directions of size at most $t(1+d(o,e))^2$.
Here $e$ is a link, distance is to its initial site in
the periodic maximum metric. For a monomial on a list
of slots $I$ multiply by $h^{|I|}(1+d_o(I))^2$, where
$d_o$ is the farthest slot distance, zero for no slots.
Sum over monomials, then over labels at the anchor with
weight $e^{n_{b(y)}(X)}$ and take the supremum in $o$.
Use the connected ball cover of §7.1. The unmasked
formula is evaluated on the good domain, with its
local differentiable extension there. For $K$ use
the second sum in (119.5), over all labels and assigned
sets hitting a fixed site, with the **value** bound
on its prescribed branch. Include the flag predicates
of startup §1. The proof does not need a differentiated
incoming $K$. For output norms change $y$ to $x$ and
use the requested cover exponent. Use the hit sum also
for regular terms when so stated. Real symmetries can
be complexified, retaining the bounds on coefficients.
Assume
$$
 \|E\|\le\eta\le16w(x),\qquad \|K\|\le16w(x),\qquad
 y/2\le\operatorname{Re}\beta\le2y,\quad
 |\operatorname{Im}\beta|\le 3y/(1+\log y)^{30}.                     \tag{1}
$$
The regular and exceptional arrays have even parity,
charge zero modulo four, and the covariance of the
corresponding input. Keep every tag law, predicate
and support in integrand §3. An input whose regular
formula is used on an all-good domain depends only
on the links there, with the real gauge covariance.
The repair tags may enter on assigned exceptional
regions. The same property holds on output.

The exact integral has the disjoint representation in
startup §1, with the scalar (11.3) and the flat occupied
logarithm extracted and the retained action of the
stationary and mixed calculations. The pure gauge
action subtraction at the new scale is understood
with its actual indicators. For the moment keep the
trial wave $z$, and take $|z|\le g$. The following
bounds hold before the jet and kinetic normalizations.

1. The regular connected sum before the pure gauge
   stationary subtractions has absolute hit at most
   $pg$. Here the comparison base at coefficient
   $\beta$ is already outside the integral. The additional
   unscaled $u_{f,s}$ compensation can be included.
   The exceptional coefficients have hit at most
   $C_L e^{-c_L S_y^2}$ with a positive decreased rate,
   also after the corrections of §5 below.
2. At $z=0$ all regular terms containing an incoming
   $E$, except a single principal occurrence alone in
   both connected sums, have absolute hit at most
   $pg\eta$. This includes the costs of all its
   possible Wick partners outside the occurrence.
3. At $z=0,E=0$ the regular sum through grade two
   is the two masked local cumulants of §5. The rest
   has hit at most $pg^3$. All these assertions use
   **integrated** coefficients, through order six
   for regular output and in value for flagged output,
   uniformly in the period and the
   starting cutoff. The assertions extend holomorphically
   along input lines with fixed tests in the interior
   of (1), also for the trial wave inside its disk.

The gauge-only terms use the results in Part I for the
compact group and Wilson history of stationary §1. The
admissible scales in §§10–15 have $r=b$, $M_f=b(y)$,
$P=2$, $k=6$, bounded loop radius by screening §5,
$t'/t\le 2$, and $b\le b(y)\le2b$ after delay. At
$\operatorname{Re}\beta$ the actual Gaussian length
is between $g/\sqrt2$ and $\sqrt2 g$. The multiplier
$t\sqrt{\operatorname{Re}\beta}$ lies between
$S_y/\sqrt2$ and $\sqrt2 S_y$. In particular the
annulus, cut and profile errors in §§10–12 obey
$g(1+b+S_y)^j\to0$ and
$g^{-j}e^{-c_L b}+g^{-j}e^{-c_L S_y^2}\to0$
for every fixed $j$. No final small-power cap on a
pure gauge incoming potential is used in the component
estimates.

## 2. A common real chart for the complex parameter

In (11.2) put $a=\bar a+gZ$ with the **comparison**
$g$ above and covariance $y C/\beta$ for $Z$. This
means the normalized complex density on the real
slice, using the logarithm real on positive $\beta$.
The affine rows, sector geometry, $A,j,\bar a,C$
in (10.19) and the windows remain unchanged. The
constant residual has exponent $-\beta\|L\bar a+f\|^2/2$,
where $L$ in that row formula is the affine row map.
The linear and quadratic ratio terms become
$$
 -\beta g(A\bar a+j)^t Z+
                 \tfrac12\beta g^2 Z^t(C^{-1}-A)Z.
$$
The reference normalization in (11.3) uses
$s_\beta=(2\pi/\beta)^{\dim G/2}j(0)$.
The determinant corrections (11.4) use the same
$A,C$ and the same replacement in the frozen deficit.
These identities follow by completing the real
quadratic polynomial in the exponent. Gaussian
marginals have the displayed scalar times the
ordinary covariance submatrix, by integration or
continuation from the positive axis. In particular
zero cross blocks still imply factorization.

For $d$ real Lie coordinates with positive marginal
matrix $C_I=C[I,I]$, their density in absolute value
is exactly
$$
 \left(\frac{|\beta|}{\operatorname{Re}\beta}\right)^{d/2}
                          dN(0,y C_I/\operatorname{Re}\beta).
$$
The multiplier is at most
$\exp[9d/(1+\log y)^{60}]$. A connected collection
of enlarged supports of total cover $m$ reads at most
$C_L(1+b)^4 m$ such coordinates. Thus the multiplier
costs $e^{\epsilon_L(y)m}$ with
$\epsilon_L(y)\to0$. Keep this loss also for a long
singleton. A bounded-cover singleton has cost tending
to one, needed in a later sharp estimate. The
absolute multiplier is independent of $C_I$.
For the normalized bond noise in §7.1 the corresponding
normalizer is nonzero: for $a_0=\operatorname{Re}\beta$,
the difference of its ratio to the real normalizer
from one is at most
$$
 |\operatorname{Im}\beta|\,\alpha
             \mathbb E_{a_0} s(U)\le C_L|\operatorname{Im}\beta|/a_0 .
$$
Here the expectation uses the normalized bond law at
$a_0$, with fixed stiffness $\alpha$. In a fixed
identity ball the price is bounded above and below
by positive constants times the squared radius,
Haar density is bounded above and below, and outside
the ball the price has positive minimum. Integration
gives a lower bound $c_L a_0^{-3/2}$ on its normalizer
and upper bound $C_L a_0^{-5/2}$ on its first price
moment before division. Extract this whole normalizer
as in (11.3).

All protected arguments and even profiles in Gaussian
coordinates now use fixed thresholds, with the guard
constants decreased for the displayed real interval.
The pointwise exponent estimate (11.5) uses
$\operatorname{Re}\beta$ and $|s_\beta|^{-1}$
in the frozen cost. In the positive ratio estimates
(10.25), (10.27) the replacements above and the
comparison real covariance change the envelopes only
by fixed factors, since $|\beta|/y\le3$. Their total
exponential perturbation is still small by (10.25).
The density derivatives in (12.6)–(12.7) satisfy
the same polynomial bounds: every differentiated
quadratic exponent uses $\beta/y$ and the marginal
inverse of $C_I$, and each held coordinate has
velocity bounded by $p$ times a fixed power of the
support size. For the measure change in (12.6)
use $g^{-\dim J_\Gamma}$ and the complex marginal
on the same real positions. Return to the same
$Z$ at the evaluation point. The contour of no
link integral has moved.

## 3. Occupied factors and eligibility

Use the compatible graph and scalar of integrand (1).
At zero wave its extra exponent is mixed (1), using
the clipped unit action in its compensation. Expand
each trace at its diagonal and the occupied graph
at its first output site as in mixed §2. Use the
curved-transfer expansions of the compatible matrices,
including the direct path in every grouping difference.
Include the actual paths on the two lattices, the
fixed clipping and tree stencils and all repair reads.
Both endpoint sums, or the rooted trace sum, have
a positive connected length exponent at fixed $L$,
with derivatives of any of the fixed orders needed
below on smooth arguments. For $u_{f,s}$ times a
unit action use its actual base paths with their
test stencils, and the cubic and quartic paths
with their own good predicates. The base clipping
and selectors have the same location rules as
in Part I. Its direct and squared terms are
uniformly bounded per root, the others by the
path sums of Theorem 9.1. There is no factor of
the inverse coupling on these terms.

Subtract the flat value separately in each scalar
summand of the logarithm. In an open summand subtract
its flat matrix with the canonical color transport
between its two sites, along the same fixed choice
of displacement path for all terms with that lifted
displacement. Use the spin character of its path.
This leaves the total unchanged: the free graph is
zero as a matrix **on the cover**, by the free end
identity at every momentum. One can choose its free
expansion by first using the free convolution for
the combined undressed graph in curved transfer §4,
and then expanding the differences of paths, inverse
errors and factors of the input graph. In that
expansion the grouped differences vanish individually
at flat links. Equivalently, for any identical torus
entry one may use a common shortest color transport
and sum the full signed flat entries there first.
For the retained displacement the flat graph is zero
since it has a curvature. Scalar curvature terms
also vanish at flat links. The long paths used in
these operations are retained. For $z\ne0$ keep
the difference from the zero-wave expression as a
separate insertion. It costs $C_L |z|$ in the same
length bounds by the common analytic disk of
integrand §1, including fixed derivatives.

Cut the occupied series at total connected length
$c_L b$ using a fixed small constant, after including
the argument paths. Keep lengths of the fixed
instruction buffers in the support, taking the
coupling delay large enough. Assign a common
rectangle about each root to all its short terms
with radius at most $C b$ in output sites, with $C$
fixed before $L$; the cut constant can be decreased
for this. The selector tests of radius
$O_L(1+\log(1/t))$ fit inside. Use the remote
test of §11.1 for a short curvature term, including
the $600b$ protection of that rectangle and the
full classification margin. On success all relevant
intact-sector arguments use unaltered links by
repair (3), with good selectors, tree slice and
admitted charts. Use there the ordinary unmasked
formula with $\chi_{\rm out}$ of (11.8), in the
axial gauge on that hull. Rotate the exterior slots
back to their own sites by the inverse axial frames.
Keep these paths and the original decisions. The
rotation costs fixed representation constants
for at most two legs. The profiles equal one on
the broad charts of the intact sector. On a failed
remote test the support meets its deciding seed.
Keep the whole bounded expression there with hard
protectors on all regular fine arguments. It may
be included in the incident seed product. There
are at most $C_L(1+b)^4$ such roots per seed.

Here is a real-variable verification of the jet bound
needed in place of analyticity of a smooth clipping.
On the protected rectangle all relevant axial
logarithms and rotated $a$'s have size at most
$2r_{\rm out}=C_L(1+b)^j t$. Even on the radial
segments to zero the fine and coarse defects and
the comparison discrepancies in every short
stencil are at most $C_L r_{\rm out}$; the
clippings are inactive there. Extend the axial
arguments outside the rectangle by identity
coordinates for evaluating a short kernel. The
two global fields then have defects at most
$C_L r_{\rm out}$, including across the boundary,
and obey the compatible cap after delay. Use
curved transfer §§2–4 on this extension. The
summed derivative bounds through eight, in the
unscaled arguments, are at most $C_L(1+b)^C$.
Indeed differentiation of a term inserts only
a fixed number of marks on its connected kernel
and on the tree paths, both paid by the spare
length rate. Auxiliary graph and curvature rows
are differentiated path products with the same
bound. A fixed number of axial frame derivatives
has polynomial cost. This proves the finite
Taylor bounds directly, including for a bare
fine projection. No holomorphic link extension
of an indicator is used.

For the short zero-wave occupied exponent keep
its degrees one, two and remainder of degrees at
least three in these logarithms, each with the
same outer profile. They have respective hit
bounds $pg,pg^2,pg^3$ through the six output
derivatives. For example a term vanishing to
order $j$ retains $r_{\rm out}^{j-i}$ after $i<j$
argument derivatives. Each differentiated argument
costs $C_L(1+b)^C t$ by (10.20), or by
$a=\log(V\overline V^{-1})$ on a held coordinate
with $\overline V$ the copied coarse link. Higher
argument orders have the same required number
of factors of $t$. A profile derivative costs
$r_{\rm out}^{-1}$ paired with a differentiated
argument. The output value and derivatives of
the wave difference cost $p|z|$. At long length
the hit is at most $C_{L,h}e^{-c'_L b}$ with
all derivative and cover costs, using hard
fine protectors and good output branches in a
regular term. The real smooth clipping of the
compatible link then has uniformly bounded
fixed derivatives at fixed $L$, and the external
repair is inactive on regular output reads.
The short failure and long cases use no common
chart for disconnected weak neighborhoods.

For the incoming $E$ expand the exterior exponential
with its actual factorial. At each occurrence keep
the coefficient on its own domain, then the open,
send and acceptance decorations of regions §2.
Their complete paths and tests count in the
eligibility decision. Make the decisions on whole
site tensors, with all spin and color components and
the same path record. Sending, acceptance and any
ordering of individual slot coordinates are only
used in the absolute estimate after the tensor
expression has been fixed. At remote occurrences use
the principal term with $\chi_{\rm int}$ in (11.6)
on the complete list of fine arguments. Apply
this split **linearly** to each occurrence, with
the product of hard protectors in its raw value.
The principal uses smooth kernels on the plateau,
where the raw independent fine reference coincides
with its unrepaired argument and the compatible
clipping is inactive by Lemma 10.8 and repair (3).
For this check use the strict margin for the full
lists including neighbor and tree stencils. Outside
the plateau the principal is zero or still inside
the same smooth domain. Its companion is raw
minus principal. A failed remote test gives a
raw term incident to a seed. For a short base
support include the common comparison rectangle
of §13 and, for short decorations, its fixed
enlargement. For longer decorations use a union
of neighborhoods along the attached paths.
The whole list gets its indicator and argument
halos. The interest of this version is that an
isolated principal term can be differentiated at
fixed $Z$ with no hard fine variable. It is
valid also for a send to another occurrence:
the sender tests only its own kernel and target,
and actual acceptance remains a joint condition.
Every incoming $K$ is kept with its original
predicates as in integrand §3 and touches a
required seed product. The value bounds on
$K$ suffice when every possible input link of
the hard occurrence is held fixed.

## 4. Counting and differentiating

The following estimates explain why the gauges,
words and rare events can use the same component
sum. Let $n$ be the old cover, $d$ the number
of incoming slots, $D$ the sum of the additional
connected kernel lengths. From (11.7) and
regions (4), with the full margins just specified,
the output cover is at most
$$
                 C(1+n/L)+C d+C D/b.                               \tag{2}
$$
A fixed neighborhood of every point of an attached
walk uses a bounded number of $b$-balls per segment
of length $b$. The fixed repair and tree stencils
fit inside these neighborhoods. The bound includes
the empty walk at each slot. In particular the
constants multiplying $n/L,d$ are fixed before
$L$. For a prescribed exponent $A$ take
$AC/L<1/2$. The cover charge per slot is at most
$e^{C A}$ and the remaining length charge fits
the exponential kernel bounds after delay.
Use regions (2) with the target specifying the
signed coordinate and list, so that even after
this increase the cost per input slot is at
most $C_A L^{-3/2}<1/2$. This uses $h$ chosen
after $L$. Fixed marked derivatives and all
powers of $1+d$ are affordable in this bound
in the rough estimate. At a prescribed hit use
the possible anchors within distance
$C_L(1+b)(1+n+d)+C_L D$, and the spare exponent
in $n,d,D$. The factor for choosing a rare
representative is also polynomial in these
quantities, since the number of protected
coordinates is bounded by the number of sites
in the enlarged cover times $C_L$. Hence the
incoming hit bounds are $p\eta$ and $p\|K\|$.

The compulsory product with $m$ seeds has the
pointwise gain (11.5) in §2's variables.
Every comparison region lies in its assigned
stencils by repair §3. Integrand §2 applies
to the ordered comparisons even after deletion
of tests. Use regions (3)–(4) and sum the
decorated generators **at this seed product**.
The scalar and graph short failures of §3
have bounded sum $C_{L,h}$ per root, giving
a further exponential by their factorial series.
Together with all fixed support costs, placements
from (12.10) and possible fixed derivative losses
$g^{-C}$ from (12.8), the resulting bound is
$$
  \exp[-c_L S_y^2 m+
           C_{L,h,A}\{(1+b)^C+1+\log y\}m]\le e^{-c'_L S_y^2 m}.     \tag{3}
$$
For a hit on a path far from the seed use the
remaining exponential rate from that path to the
seed support as in regions §3. Give each failed
short root to one incident product by a fixed
local priority and retain its complete query
support, or overcount the possible assignments
in this positive bound. The order of the
comparisons has just one probability law.
Other seed products read on a path meet the
path. There is no sum of conditional costs over
all their possible relative orderings.

For a companion in §3 use the ordered telescoping
of §11.1(5). Its value and differentiated terms
vanish inside the strict smaller plateau. Require
one event $|Z_i|\ge c_L S_y$ at its representative.
Group all occurrences using the **same physical**
coordinate, retaining their individual input
weights and the bounded multiplicity of the
background complements. With $q$ distinct
representatives the real comparison Gaussian
has probability at most $C_L^q e^{-c_L S_y^2 q}$:
its restricted covariance has bounded operator
norm by Lemma 10.6, so exponential Markov
applied to the sum of the $q$ squared norms
gives this bound. Use (12.5) on that single law,
putting the ratio product in fourth moment,
the event in the fourth root, the density
score and Gaussian polynomials in second moment.
Each ordered ratio label in (10.27) is selected
at most once. Its endpoints can coincide or be
shared with other labels. All weights in (3)
and all undifferentiated
bounded factors use supremum. The complex
marginal costs only the cover loss in §2.

For a regular component the set $J_\Gamma$ in
(12.6) includes every possible hard fine argument
of a clipped column, selected change, projector,
predicate, incoming factor or its companion.
Its protector is the compulsory chart or the
inserted hard chart. The latter equals one on
the broad chart, and also on the support of
the interior profile. Use the extra hold chart
in §12.1 with compact containment. Fine repairs
and hard tests are fixed in these variables.
The only new coarse dependence in a hard term
is through good output links, the copied field,
smooth clipping, and the local covered kernels.
All their derivatives have the bounds above.
Where an interior profile is used, variations of
the unheld fine links cost at most a polynomial
times their input direction weights by Lemmas
10.6 and 10.8, acting on **whole** direction
arrays for each incoming differential. Positive
derivatives of the marginal bring (12.7).
At most six factors receive such marks, and
the position moment of the final slots costs
at most the square of one plus the full support
diameter. At an assigned output flag use value
only. This proves (12.9) with (3), the decorated
incoming and occupied weights, and the small
additional cover loss of §2. Differentiation
under each integral is justified by the reserved
Gaussian decay of (10.27) and the compact held
charts as in §12.1. This argument never
differentiates an indicator across its boundary.

## 5. Rescaling the connected sums

Take enough cover reserves in (2) for (12.9),
the two tree sums and the restoration of
exclusions, with fixed additional reserves for
subsequent changes of representation. The
preliminary site sum is at most $pg$ after
these allowances. Apply regions (5), then
the intersection logarithm (12.14) in the
even exterior algebra, with the Penrose
bound of §12.2. The independent decorations
majorize the matching sum before either
tree bound. In the integrated sum each
occurrence has the factorial of its own
exponential; labeling the collections and
summing their types gives the common
exponential divisor by the multinomial
identity. Distinct-label restrictions only
decrease this bound. The prefactor on each
component in (12.9) is one fixed polynomial,
absorbed by a cover reserve and the remaining
scale polynomial. Thus the two sums retain
$pg$ at the required exponents, since
$(1+b)^j pg\to0$ for every fixed $j$.
The series with absolute integral bounds
justify the truncation limit in integrand
§3 by the fixed-volume exponential bound
of §12.2. The integrated gas and its
logarithm have the same identity there,
by power series continuation with the
stated convergence margin.

A component with an output flag contains
a product in (3). One can multiply its
weight by $e^{c''_L S_y^2}$ before summation
for small enough positive $c''_L$, using
the rate reserve. Undo this once for
each flagged component. Restore the
exclusions as in integrand §3 by the same
tree estimate with the regular clusters.
Every nontrivial new component has a
flagged vertex, so another reduced positive
rate survives. The same reasoning permits
a fixed number of later changes of masks:
for $X\subset Y$ replace
$\mathbf1_{G_X}F$ by $\mathbf1_{G_Y}F$
and keep $(\mathbf1_{G_X}-\mathbf1_{G_Y})F$
in an additional exponential. It uses only
the old good chart and the full enlarged
tests. Each nonzero additional occurrence
meets a flag. It suffices that the full
enlarged hit of each such family times
every fixed power of $1+b$ tends to zero
with the required cover reserves. Preserve
the actual assigned sets and negative tests
under merging. A change to a nonnested
indicator can pass through the union when the
two required formulas are bounded on their own
good domains and coincide on the common domain.

For a term with one inherited occurrence
and a second small factor use (13.3),
multiplying each incoming $E$ majorant by
$\epsilon_*/\eta$ and all other small
weights by $\epsilon_*/g$, where
$\epsilon_*=c[C_{L,h}(1+b+S_y)]^{-M}$
with $M$ large for both trees. If $\eta=0$
there is nothing to bound. Two inherited
occurrences cost at most $p\eta^2\le pg\eta$.
A required seed or one tail group also
supplies the second factor. This proves
item 2, since an ineligible or companion
term cannot remain isolated. In a singleton
the input exponential contributes its
linear coefficient.

Finally with $z=0,E=0$ use the grading of
(14.1), adding the three occupied grades of
§3 inside the profiled exponential. Multiply
a regular component containing a seed, tail
event, long occupied term or any of the
exceptions of (14.1) by an extra $\zeta^3$
once. The absolute bounds still converge
on $|\zeta|\le c g^{-1}[C_{L,h}(1+b+S_y)]^{-M}$
with a margin. The exceptional gain beats
every fixed inverse power of $g$; the
short occupied terms cost $pg^j|\zeta|^j$
in grade $j$. Cauchy on each label as in
(14.2) gives $pg^3$ for all remaining orders.
The two retained orders in the **positive**
regular logarithm, with $T_{j,\gamma}$ now
the signed exponent coefficients, are
$$
 \sum_{\substack{\gamma\\\mathrm{short\ labels}}}
     \mathbb E(T_{1,\gamma}+T_{2,\gamma})
 +\tfrac12\sum_{\substack{\gamma,\gamma'\\\mathrm{short\ pairs}}}
        \operatorname{Cov}(T_{1,\gamma},T_{1,\gamma'}).             \tag{4}
$$
Use each singleton's full good indicator
and the union indicator for each pair.
The expectation includes the common
no-hole marginal and common tree tags.
This includes a repeated label by its
exponential divisor. Disjoint covariances
are zero. In particular an incoming $K$
cannot contribute to (4). The same bounds
on fixed tests justify local uniform
holomorphic convergence by dominated
integration of the finite lists followed
by their absolutely majorized sums.
A sharp comparison of (4) and the principal
inherited expectation is still needed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
