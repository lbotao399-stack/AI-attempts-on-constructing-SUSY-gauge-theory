# The massless physical integral with finitely many marked words

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We use the periodic Wilson gauge
law with smooth collar, the adjoint half-overlap with spin
sign $(-1)^{\sum w_\mu}$ for winding vector $w$, and trivial center
background. There is no mass parameter. The assertion concerns the
unnormalized integral as an exterior vector, including evaluations
that saturate exact zero modes.

## 1. Estimate and data propagated

Use the real sampling and flat subtraction of
[Integrand (1)](../overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md),
with the extension of [Deleted tests §§1–5](deleted-tests.md)
on partial selections. Fix all stencil families, allowed cover
reserves and differentiation orders before their ratios. At the step
$s+1\to s$ put
\[
 j=J_{s+1},\qquad D=J_s\in\{j-1,j\},\qquad
 L=L(j),\qquad y=x_{s+1}=x_s+\frac{11}{3\pi^2}\log L,\qquad
 g=y^{-1/2},\qquad w_s=g t_s .
\]
Here $b_i=\lceil\log^2 x_i\rceil$, $S_i=\exp((\log\log x_i)^2)$,
$t_i=x_i^{-1/2}S_i$, $b=b_s$, $S=S_{s+1}$. Use $j$ gauge and
$j-1$ spin averages. Take the levels, thresholds, allowed sides,
two physical reading momenta and coupling strip of
[Step §§1–2](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
Use the $P=D-2$ moment of the farthest slot, derivative orders
through $R=D+1$ with direction envelope
$t_i(1+d(o,e))^P$ at link $e$ relative to anchor $o$, and
weight $h=h_{s+1}$ for a slot at either end. On output one can
decrease $h$ to $h_s$. Use the connected ball cover of the
entire reading set, including predicates, with incoming exponent
one for the unmarked terms and two for a marked term.
Measure the old unmarked regular exponent $E$ at fixed anchor,
the exceptional packing $K$ in value summed over terms meeting a
fixed site. Require bounds $\eta\le16w_s$
and $16w_s$, respectively, with the symmetries, assignments and short zeros of
[Integration §1](../overlap_adjoint_20261205/overlap_order_integration_dec26.md).
These are induction hypotheses on a finite history. The first
step has no old graph. Coefficients from the collar initialize
the history as below.

Write $p$ for bounds of the form $C_{L,h}(1+b+S)^C$, allowing
fixed neighboring parameters. The leading $C_j$
below is fixed before the large ratio of that step. After delay
the regular anchored exponent $F$ above the prescribed comparison
and before readings satisfies
\[
 \begin{split}
 \|F(0)\|_A
 &\le (C_j/L+o(1))\eta+
       C_{L,h}(1+b)^C g^2+p g^3 ,\\
 h^2|z_s| &\le C_j w_s/L,\qquad
 \|E_s\|_A+\|K_s\|_A\le w_s/1000,\qquad
 |\Delta_s|\le(\log x_s)^{1/100}/S_s .                         \tag{1}
 \end{split}
\]
Here $A$ is any of the reserved output exponents, $0$ denotes
zero trial wave, $z_s$ the actual wave after solving the spin
reading and $\Delta_s$ the correction subtracted in the coupling
update. Keep the scalar of [Reset (7)](../overlap_adjoint_20261205/overlap_occupied_reset_dec24.md)
including its branch. Its increment is bounded by
$C_{L,h} n_s^4(1+\log y)$ at output side $n_s$ in sites.

For a marked input the assertions are the linear and reading
bounds of [Columns (2)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
and the connected multilinear bound, including scalar extraction,
\[
        \frac1{k!}\|D^k{\cal T}(0)[G_1,\ldots,G_k]\|
                 \le p^{k-1}\prod_\nu d_\nu,\qquad k\ge2 .       \tag{2}
\]
Here $\mathcal T$ is the source-dependent increment with the
source-free fit **fixed**, $d_\nu$ are the input bounds of
[Fixed marks §§1–3](../overlap_adjoint_20261205/overlap_order_marks_dec26.md),
with one specified label or output anchor. The derivative notation
means a polarized coefficient with independent ordered labels,
including Koszul signs. Use the actual diagonal contact stencils
and joint profile norm there. At bounded order these estimates
need no convergence in a physical source.

## 2. One step of the actual integral

At the bare end use [Bare rows §§1–4](bare-rows.md). The gauge
parameter at the physical links is $\beta_N-2\kappa$.
After moving the collar slope, the regular remainder divided
by $w_N$ is bounded by a fixed polynomial in $1+b_N$ times
\[
 \sqrt{x_{N+1}/x_N}\left(
 x_N^{-1/2} S_N^4+x_N^{1/2}S_N^2 e^{-c b_N}
                 +x_N^{-1} S_N^3\right)=o((1+b_N)^{-a})
\]
for every fixed $a$ at fixed neighboring ratios.
Its short value and Hessian vanish and it has no
slots. Each assigned bad site has exponential gain in $S_N^2$.
The spin state and its full left action are unchanged. Thus these
are admissible initial data even at a change of order.

Keep the independent tree, site, priority and bond
samples with their actual probabilities. [Quaternion frame](quaternion-frame.md)
gives the real orientations and conditional link chart, including
the density on the admitted domain. The gauge slice includes
the bond measurement of [Stationary input §§1–2](stationary-input.md).
Its completion and the cut kernels are supplied by [Gauge completion](gauge-completion.md)
and [Window floor](window-floor.md). In particular the lower bound
holds on every restriction of the actual symmetrized covariance.
Restricting the precision to the coordinates used by one insertion
and inverting there would usually give a different answer.

Use the compulsory rosters of
[Fixed generator §1](../mass_gap_u1_post_map140_actual_sources_20261229/notes/U10-851-original-Fixed-marks-integrated-generator-all-history-dec30.md)
on the actual seed partition. In particular the uncovered good test
outside the union of selected old supports is still present before
deleting defaults. A nonempty old assignment meets a bad plaquette
and hence a nondefault, even if a subsequent expansion removes other
plaquette tests. The frozen-link inverse normalizers and the local
fallback likelihoods belong to their unique intersecting seed
component. A change on a hybrid patch uses the whole patch with its
assigned halo. For a distant path reaching it the first meeting is
sufficient for attachment. This is the last estimate of
[Deleted tests §6](deleted-tests.md), including the cost of all the
ordered changes. On the intact term the product telescopes to the
physical column and the original ordered spin comparison. No inverse
of the vacuum amplitude occurs.

For a finite selection take the marginal (5) of Deleted tests
on the union of the actual reads, after matching. Give the product
of ratio differences its fourth norm, the grouped tails their
fourth norm and the combined polynomial its second norm. The
pointwise exponential for the first factor is bounded by
$C_R\rho_y(|I|+\|Z_I\|^2)$ in the logarithm in
[Adaptive reads §3](adaptive-read.md). Together with the absolute
mass of the complex marginal this costs at most
$\exp(C_R(\rho_y+(1+\log y)^{-60})|I|)$ times the individual
small factors. A ball reads at most $C_L(1+b)^4$ active coordinates,
so this exponent uses an arbitrarily small cover reserve. A tail
represented more than once uses a single probability for the
set of distinct representatives. Use the same color-complete union
in the change to held physical coordinates for hard inputs.
The score polynomial from all $R$ strikes has degree at most $2R$
in the Gaussian coordinates for the density part. Its second norm
has only a fixed power of the number of reads and $1+b+S$.
For choices by first failure the disjoint answer sets are summed
before dropping restrictions. This argument also applies to negative
answers. It does not differentiate an assigned hard test.

## 3. Absolute summation on this law

We give details of the input to the two connected sums because
the number of labels need not be bounded along this history.
Use the following costs after a prescribed hit, before summing the
connected families.

* For $m\ge1$ mandatory seeds [Sector energy §§2–4](sector-energy.md)
leaves $e^{-c_L S^2m}$ on the same arguments. With $m$ fixed,
walk twice round an ordered tree joining their projected sites.
The types and the bounded-radius choices give at most
$[C_L(1+b)^4]^{2m+1}$ placements including the root. The
normalizations, hybrid changes, held costs and full halo covers
together cost at most $\exp(C_{L,h}(1+b)^C(1+\log y)m)$ by
Deleted tests §§3,6 and [Regions §§2–4](../overlap_adjoint_20261205/overlap_occupied_regions_dec24.md).
The positive exponent is $o(S^2 m)$. This uses the entire
mandatory product once.
* In the old exponential an occurrence of $E$ costs $p\eta$,
and in the packing $K$ costs at most $16p w_s$ with its mandatory
incidence. Indeed an anchored old cover $n$ meeting a given
point has at most $C_L(1+b)^4(1+n)^4$ possible anchors. A
derivative change of origin and a change of slot origin together
cost at most a power $P(R+1)$ of one plus the joined diameter.
When using the weaker value estimate for $K$ one can pay the whole
output distance in this way. The cover and slot reserves below
absorb the size dependence.
* For a regular short row the actual input $a,B$ on its inspected
rectangle is bounded by $C_L(1+b)^C t_{s+1}$ in a common frame,
by [Remote response §§3–4](remote-response.md), including the
guard margins. The same bound with one fixed polynomial in
the selected Gaussian norm holds on each struck argument.
The cut versus full affine term has an exponential window
error by [Rooted germs §§2–4](rooted-germs.md).
The classical remainder after its own quadratic subtraction
therefore costs in orders one, two and higher respectively
$C_L(1+b)^C|\beta|t_{s+1}^a$ for $a=3,4,5$.
For an unscaled quadratic row take $a=2,3$ without $\beta$.
For the occupied row after flat subtraction take $a=1,2,3$
by Rooted germs §5. These are $pg,pg^2,pg^3$ at their assigned
grades. Indeed the coefficient majorants with exponential tree
weight sum on a fixed disk. On differentiating a remainder of
order $a$, $i$ argument hits leave order $(a-i)_+$, and the
hits supply $i$ weak factors. A derivative of a profile with
width proportional to $t_{s+1}$ uses up its own weak factor.
On the unbroken set this calculation uses the full guard
before extending the paths. The other alternatives have their
own assigned event. At a trial wave the additional cost
after separating the flat scalar is $p|z|$ by the analytic
wave column on its fixed disk.
* A path beyond the protected radius spends part of its length
exponent for a factor $e^{-c_L b}$. For determinant and affine
errors the same conclusion follows by telescoping a single
missing window tail before the inverse expansions, using Window
floor §§3–4. For a ratio label use the square root of its
endpoint price with the joint tilt in §2. These exponential
gains absorb any fixed power of $y$. For a tail decision use
the fourth norm in §2, with gain $e^{-c_L S^2}$ per distinct
large coordinate. At the level of the two local cumulants even
a threshold $c_L S/(1+b)^C$ on a bounded cover suffices to pay
any fixed inverse power of $g$. A repeated decision can require
a gain on the whole component only once.

For the slot factors project a cover to the next level before
summing lengths. The cover of a term with $d$ slots and added
connected length $\ell$ is at most
$C_j(1+n/L+d+\ell/b)$ by [Integration (5)](../overlap_adjoint_20261205/overlap_order_integration_dec26.md).
Indeed the inspected stencils fit in a bounded number of balls
after delay, and the projected paths connecting successive old
centers cost a constant per $L$ old centers. A changed seed
region uses the preceding separate halo cost. Thus one quarter
of the old exponent and a fraction of the length rate suffice,
choosing the ratio and then the delay. By Integration (6)
the farthest-slot moment is paid once, up to the individual
open end displacement weights. For each send keep the entire
signed target and list. A valid reduction accepts it exactly
once. With $v=\sqrt{b_L}/h$ for the acceptance the sum per slot
is bounded, including the fixed cover charge, by
\[
      C_j\big(L^{-3/2}+b_L/(v h^2)+v\big)
             \le C'_j L^{-3/2}<1/2 .
\]
Here $b_L$ bounds the contraction sums for all lists and
$b_L/h^2\le L^{-j-3}$. For finitely many struck factors take
the bounded sums at fixed ratio and the polynomial choice of
the strikes. The remaining geometric decay in slot number,
cover and length pays all fixed size polynomials. This includes
the score in §2. No inverse lower bound on an individual
matrix entry is used.

Consequently the unmarked hit $B$ with one more cover reserve
is bounded by $p(g+\eta+w_s)\le p'g$. At either connected
sum its rooted majorant is
\[
          B\sum_{a\ge0}\big[4(2b+1)^4 B\big]^a .                  \tag{3}
\]
For the first sum drop compatibility after assigning the
mandatory products and contracting. For the regular logarithm
partition connected subgraphs of the intersection graph by
their breadth-first tree with least available parents.
At each vertex edges to the preceding layer before that
parent are forbidden, edges to later parents and in the
same layer are optional, and all other additional edges
are forbidden. The alternating sum on each interval thus has
modulus at most one. For either tree sum a cover $n$ with
$q$ children pays $n^q e^{-n}\le q!$ for ordering them,
leaving $(2b+1)^{4q}$ possible hit sites. The labeled exponential
divisor cancels the remaining vertex order, and plane trees
are bounded by $4^a$. These arguments hold on finite truncations.
With the designated reserves (3) has ratio below $1/2$ at every
use. Locally uniform absolute convergence and the disjoint
identity of Deleted tests §6 give the cofinal limit. At fixed
finite period the global absolute exponential also converges
since its logarithmic majorant is bounded by the hit sum times
the number of sites.

For a forced packing restore the unrestricted regular
exponential by subtracting the sum of all regular clusters
intersecting its union, counting each once irrespective of the
number of contacts. Apply (3) rooted at an incidence. A change
of mask uses the union of the two masks as intermediate, so
each discrepancy meets a supplying flag. Inflate the mandatory
weights first by $e^{c'_L S^2}$ per seed, using less than half
the rate, then recover at least one gain on a forced output.
This gives the exceptional estimate $C_{L,h}e^{-c'_L S^2}$.
The same tests are held during variation in the complex strip.
Keeping a strict margin in (3) and in the positive Gaussian
form proves local domination there.

## 4. The estimate needed for iteration

The hit bound $pg$ is too large to iterate. At $z=0$ rescale
old regular occurrences to
$\epsilon=(C_{L,h}(1+b+S))^{-M}$ in place of $\eta$,
and other small vertices by $\epsilon/g$. Use the same
rescaling at all the sums, choosing $M$ sufficiently large
for the finite list of losses. Undoing it for a term with
one old occurrence and another vertex costs at most
$p(\eta^2+g\eta)\le p'g\eta$, with the zero case immediate.
Here an attachment due to a tail or mandatory test gains
the required smallness on the whole group. The principal old
occurrence must be kept in anchored norm.

For the latter, covers with $n^3\ge L$ absorb $L^5$ in
the spare exponential. At smaller covers the $L^4$ old
anchors leave $C_j/L^2$ with at least four slots and
$C_j L^4 b_L/h^2$ with two contracted ones. A single
pair left open has opposite signs by the unmarked symmetry.
Transport its two indices to the old root. The tensor
change costs $C_j/L^2$ before the $L^{-3}$ end sums by
[Root gauge §§1–5](root-gauge.md), thus $C_j/L$ in total.
At the constant tensor the value and first differences
cancel only on the **summed** projected short input, after
completing the two flat end sums. For displacement $d\le L$
the second difference estimate in
[Integration §6](../overlap_adjoint_20261205/overlap_order_integration_dec26.md)
costs $C_j d^2/L$ after counting anchors. For $d>L$ the
raw term and its two subtractions cost at most
$C_j L(1+d/L)^P\le C'_j(1+d)^P/L$ for $P\ge2$.
The scalar costs $C_j/L^5$ before counting anchors by
the two short zeros and Root gauge (1). For these estimates
the extra errors have fixed-ratio bounds
$C_{L,h}(1+b)^C(t_{s+1}+S^{-1}+e^{-c_L b})=o(1)$.
Indicator differences use §3. This proves the first term
of (1) without converting a principal estimate to a hit.

At $E=z=0$ insert a bookkeeping variable for the three grades
in §3 on the **same** Mayer label. A genuinely rare, cut or
forced group outside the graded short calculation can pay grade
three once by §3. Keep the selected real tests unchanged.
On the circle of radius $\epsilon/g$ the three costs are at
most $p\epsilon^i$, $i=1,2,3$, so the absolute rooted estimate
remains bounded with a sufficiently large $M$. This includes
the exponential within each unbroken label. Cauchy summation
from degree three gives $pg^3$ at the physical value one.
The first two coefficients are the first expectation and
second connected expectation of the actual short exponent,
including the diagonal half-square within a single label.
One can see this by expanding the product before taking its
logarithm on each finite truncation. The uniform estimates in
§3 pass both coefficients to the limit.

For the pure gauge part use the
[finite coefficient comparison §§1–5](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Lemma14-1-actual-gauge-two-cumulant-stationary-comparison-dec30.md)
followed by [the curvature conversion §§1–6](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Step6-gauge-curvature-elimination-actual-root-remainder-dec30.md).
Their three inputs here have the following concrete origins.

1. The fine Hessian is the full slice Hessian at fixed bond
   measurement, with the root-copy term in its linear source.
   Its inverse and the one-window errors are those of Gauge
   completion and Window floor, before any restriction in §2.
2. [Rooted germs (1), §§3,6,7](rooted-germs.md) gives the
   degree-two cancellations for the individual rows and the
   estimates including a change of one tree, with the fixed
   index allowed on that tree. Thus passage from conditional
   moments to a covariance of conditional means costs a
   connected weighted sum. In particular the tree correction
   cannot introduce a free volume factor.
3. The prescribed stationary and loop arrays used in the
   subtraction are generated by Stationary input §§2–4 and
   [Schedule comparison §§2–4](schedule-comparison.md), including
   the fourth order exchange on the actual gauge slice. The
   inherited loop bound at a joint includes the adjacent ratio.
   The curvature conversion uses these **summed** jets.
   It raises the remaining degree by plaquette exchange and
   nonlinear Bianchi identities, keeping the signed mask
   differences of §3. The grade-two square of a cubic requires
   comparison through six external arguments.

For the occupied part use the link degrees $W_1,W_2$ of
[Mixed (1)](../overlap_adjoint_20261205/overlap_occupied_mixed_dec24.md) and $R_3$ of
the positive residual action. The additional terms are
\[
 \mathbf E(W_1+W_2)-\beta\,\operatorname{Cov}(W_1,R_3)
              +\tfrac12\operatorname{Cov}(W_1,W_1).
\]
Use the same conditional Gaussian followed by the same tag
average. At a fixed tag Wick contraction uses $C_0/\beta$
in link units. At power $\beta^r$ retain degrees through
$2+2r$ in the external arguments. Each internal pairing lowers
both $r$ by one and that degree by two. In particular the
unjoined product in the mixed covariance cancels conditionally.
By Rooted germs §7 the ideal conditional means at first order
have zero tree covariance after summing the gauge roots.
Their cut errors are exponentially local. The shift of the
affine mean in $W_1$ and the single cross contraction with
$R_3$ give
\[
   (\partial_a W_1)\big(\nu_2-C_0\partial_a R_3(a_{\rm lin},B)\big)
             =(\partial_a W_1)a_2 .
\]
The contracted adjoint covector at zero field vanishes by
color symmetry. This recovers the actual stationary evaluation
through degree two, including the logarithm of the rectangular
scalar on the same column, as in
[Occupied estimate §1](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U03-851-original-occupied-F0-sharp-no-old-cap-dec30.md).
No second mean correction is to be added.

At $r=-1$ the retained term has no external link arguments.
It includes the connected contraction with **four** open
letters. Its norm before multiplication by $\beta^{-1}$ is
at most $C_{L,h}(1+b)^C$ by Rooted germs (1), with the actual
slot weights. Restoring inverse color transports costs the
same bound because a positive derivative carries $t_s$.
For the pure gauge terms the same count applies to the flat
vacuum contraction. Thus the price is $C_{L,h}g^2(1+b)^C$
with no $S$. For the discarded degrees use the hit argument
of §3 with $a=3+2r$. The cost $C_{L,h}(1+b)^C y^r t_s^{3+2r}$
is at most $p g^3$. The replacement of profiles for these
bounded moments and the spin winding errors obey the same
estimate by §3 and the side thresholds. This proves the
first line of (1). This finite Taylor estimate controls an
error in a real integral at each step. No expansion in the
number of instantons has been made.

## 5. Both readings and the next short cutoff

Since $g^2/w_s=\sqrt{x_s/y}/S_s$ and $p g\to0$, (1) gives
$\|F(0)\|_A\le C_j w_s/L$. Use the two-variable disk of
[the wave estimate](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U03-851-original-complex-trial-wave-two-variable-normalization-source-dec30.md)
on the **output** band. After extracting its scalar, the flat
derivative has symbol $-(1-P(p))P_+P(p)$. Denote its stencil
by $\mathcal D$ and the actual spin reading by $W$. On the
short branch any change from the flat derivative has a weak
factor, the tail is exponentially small, and a second wave
power costs $p|z|^2$. On old data use the fixed smaller disk
for variation of the column, keeping their original norm.
Together with (3) this gives
\[
 \|F(z)-F(0)-z\mathcal D\|_A\le p g |z|,\quad
 |1+W(\mathcal D)|\le C_j q_{f,s},\quad
 \|W\|\le C_w h^{-2}.
\]
The last two bounds use the two moment estimates of
[Step (7)](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md). For
$r_z=32 C_w C_j w_s/(Lh^2)$ the map $z\mapsto z+W(F(z))$
has modulus at most $3r_z/32$ on the disk of radius $r_z<g/2$.
Thus on the half disk the derivative has modulus at most $3/16$.
This gives the unique small wave, holomorphic on admissible
trial lines, and a regular bound $\alpha=C'_j w_s/L$ after
adjustment, with a pre-ratio constant.

Take $m=\lceil L(J_s)^{1/3}\rceil$, which can differ from the
incoming short threshold. Move the short first spin moment by
opposite copies of the same stencil, one enlarged to cover $m$.
Its cost including enlargement is at most
$C_j e^{Am}(q_{f,s}+e^{-Am})\alpha$ by Step §3. This leaves
the full reading unchanged. Extract the short constants by
\[
              \chi f=c+\chi(f-c)-(1-\chi)c,\qquad c=f(1).
\]
The last term meets a flag. Align the short affine Hessians on
their curl representatives before taking the kinetic subtraction.
Their coefficient $d_{\rm loc}$ costs $C_j\alpha/t_s^2$.
The remainder has zero short Hessians, so its gauge sine reading
divided by the unit response costs
$C_j t_s^{-2}(q_{g,s}+e^{-Am})\alpha$ by
[the physical reset](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U03-851-original-Step5-wave-scalar-gauge-actual-reset-dec30.md).
Use the negative of this signed quotient for $d_q$ and put the
new short supports at cover $m$. Since $Am\le L(J_s)$ and both
$q$'s are at most $e^{-L(J_s)}$, all these operations together
cost $C_j\alpha$. The net change of the action coefficient in
the correction exponent is $-d_{\rm loc}+d_q$. Thus the
coupling update subtracts $\Delta_s=d_{\rm loc}-d_q$ in
the convention of Step (8), bounded by $C_j/(L S_s)$.
Even the preliminary hits of the clipping changes tend to
zero with every fixed power of $b$. Restore their exclusions
by §3. Choose the ratios so that the regular price is at most
$w_s/2000$, then delay for the exceptional price. This proves
(1), including the zeros required at the next step. The scalar
bound follows from Reset (7) by summing over $4 n_s^4$ coarse
links and $(3 L^4+1)n_s^4$ active fine links. Each chart or
normalizing determinant has bounded logarithm per coordinate
up to $C_{L,h}(1+\log y)$ by the two spectral bounds. The
incident wave and extracted constants use the same sum of
sites. This completes the unmarked induction.

## 6. Several sources, including the physical start

Polarize a list of words by adjoining one square-zero variable
of matching parity per occurrence. Distinct variables stay
distinct for identical words. Keep the raw centered letters
on the left as a third list. Order the variables on the left
of the whole coefficient when reading it, so $o$ odd factors
give the sign $(-1)^{o(o-1)/2}$ before the permutation of
the source indices. The combined factors are even. All the
connected sums are consequently applicable after the actual
word reductions, including contractions across two different
insertions. The exact finite marginal identity of §2 applies
coefficient by coefficient.

Use groups of at most $a$ labels with fixed field dimension
bound $\Delta$, and take
$D\ge\max(5,4+\lceil a\max(\Delta-4,0)\rceil)$ when the
full estimates are needed. On a bare stencil with $n$ clovers
and $k$ letters the factors $t_N^{-n}h_N^{-k}$ are paid on
good links by the clover and signed slot bounds in
[Fixed marks §2](../overlap_adjoint_20261205/overlap_order_marks_dec26.md). On failure
assign the first incident failed site with all its predecessors.
At most $(2C_D+1)^4$ possible anchors see that site. Each
carries at most $a$ nonempty occurrences, by the group
degree or disjointness of the closed profile supports. This
includes pure gauge words and profiles differentiated on the
diagonal. Thus the cost at $m'$ distinct failures is at most
\[
             (C_{D,a}t_N^{-D a(2C_D+1)^4})^{m'} .
\]
Its logarithm is $O_{D,a}(m'\log x_N)$ and the actual startup
gain pays it before dropping restrictions on the readings.
At an intermediate start a failure instead sets to zero the
entry defined with its test. The change of indicator joins
the supplying flag as in §3. For the later substitutions one
uses the signed ket maps with their waves. Projecting a raw
letter onto the occupied input band at birth would change
the physical insertion.

To see that a general joint test has the same constant as a
product test, apply the first coefficient functional with the
remaining positions fixed. In the sum of absolute values of
ordered derivatives in the remaining positions realize the
sum by phases at that point. Apply the first bound to the
linear combination with those phases held constant. For the
chosen lengths, concatenation gives distinct ordered
derivatives in the original joint norm. Each position uses
its own allowance through $D+1$. This also pays diagonal
restriction by the chain rule. Thus no factor depending
exponentially on the total number of derivative positions
is needed. The spin signs on the short lifts have modulus one.

In each use of (3) root at the occurrence containing the
specified label, or sum the placement shares of the incident
marked anchors. There are at most $L^4$ fine anchors for the
prescribed parent. The change of anchor has the same degree
$P(R+1)$ as in §3 because profile derivatives are already
included in $d_\nu$. For $k$ distinct input lists inflate or
deflate the positive cost of each by $\epsilon/(k d_\nu)$,
omitting the trivial zero cases. The total rescaled marked
cost before conversion is $\epsilon$. With $M$ large the
successive rooted sums, including the extracted constant and
the missing clusters incident to any forced marked vertex,
are bounded by one. Here one first fixes a finite set of
source labels. Each admissible assignment of them to
occurrences of an input is counted with its actual exponential
divisor. Removing any requirement on occurrence order **in the
positive bound** can only enlarge this sum. The coefficient with
each input once, divided by $k!$, costs at most
$k^k\epsilon^{-k}\prod d_\nu/k!$. Since $k^k/k!\le e^k$
and $k\le2(k-1)$ for $k\ge2$, this proves (2).
For the linear term the additional unmarked attachments
cost $p g d_1$ by the one-occurrence rescaling of §4.
Scalar extraction is linear on the same indicator, with
the negative correction retained. Previously extracted
scalars pass outside unchanged.

For a single child the long cover and contracted-pair cases
cost $C_j L^{-j-2}d_1$ by the spare cover and
$b_L/h^2\le L^{-j-3}$. For the short terms, use the same
frame on the entire aligned sum. [Root gauge §5](root-gauge.md)
removes the lattice gradients and proves the deterministic
and highest derivative bounds through $D+1$ in even parity,
$D+1/2$ in odd parity. If all readings below $w$ vanish the
cost is therefore at most $C_j L^{-w}d_1$. To evaluate the
leading coefficient at an eligible $w$, subtract the compact
representative of that reading and use the estimate at $w+1$
on the remainder. On the compact representative the projected
polynomials have degree at most $D-3$ in each argument.
The nonprincipal aliases vanish to the required orders by
[Spin history §§2–3](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md) and
Schedule comparison §3. A potential of degree $r+1$ contributes
$L^{-2-r} t_s/t_{s+1}$ and a spin argument of degree $l$
contributes $L^{-3/2-l}h_s/h_{s+1}$. Derivatives of a multiplier
use lower readings, which vanish. This gives Columns (2) with
the actual diagonal multiplier, also across a change of plateau.
This calculation uses the list of lower readings together.
It requires no covariance assertion for an isolated reading
on an arbitrary unscreened array.

Equations (1)–(2) give a step of the physical finite-history
calculation before any vacuum division. They do not control a
limit by themselves. The remaining operations include fixing
one bare trajectory, renormalizing the insertions by ordered
inversion and bounding the common physical denominator.
