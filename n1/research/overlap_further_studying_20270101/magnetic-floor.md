> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# A positive magnetic pair with the physical A calibration

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We prove a uniform lower bound on
one fixed probe torus. We use the **increasing** prescription
of [Same vacuum §§3–4](same-vacuum.md), including its single
A bare trajectory. We do not solve any fitting equations on
the probe. Our proof uses [Band](../mass_gap_20261227/gap_twisted_band_dec27.md)
and [Variable pair](../dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/B7-actual-variable-schedule-P-Band-and-pure-calibrated-magnetic-pair-lower-dec31.md)
with the corrected support and graph estimates below. It
suffices to choose the two profiles. This avoids a unique
continuation assumption or a smallness condition on the
entire high-slot part of a normalized column.

## 1. The box and the claim

Use periodic spin, color transitions by $\mathrm i\sigma_1$,
$\mathrm i\sigma_2$ and identity in the last two directions.
Take $x=x_0$ at the reference level of the increasing
schedule sufficiently large after the fixed initial data.
Put $S_x=\exp((\log\log x)^2)$, and take
\[
 n=\min\{32\cdot 3^k: k\ge0,\ 32\cdot 3^k\ge x^{1/4}S_x^{-3/8}\},
 \qquad d=n a_0,\quad n_s=n M_{0,s},\quad V_s=n_s^4 .
\]
All A periods on the final tail are multiples of $d$ by
the common bare spacing of Same vacuum §4. Indeed $a_0$
is a spacing of the fixed prescription, whose first
mesh is $32$ times a power of three per unit length.
The estimates use
\[
  (n^2 t_0)^{-1}\le S_x^{-1/4},\quad
  n^4 w_0=O(S_x^{-1/2}),\quad n^4/x=O(S_x^{-3/2}),                 \tag{1}
\]
where $t_0=x^{-1/2}S_x$, $w_0=x_1^{-1/2}t_0$.
In particular $b_0^C/(n^2 t_0)\to0$ for each fixed
$C$, since $b_0$ grows at most as a polynomial in
$1+\log x$. These comparisons are for choosing **one**
fixed box. It is held fixed in both physical limits.

Let $u^A[P]$ be the A vacuum scalar with its per-site
terms summed over the corresponding P sites at each
scale, including the common bare scalar. For some
smooth nonnegative $f,g$ on the unit torus with
separated closed supports in small balls, let
$\mathcal Z_P(f,g)$ be the bare P integral with the
two insertions (2) of [Pure chiral mass](pure-chiral.md)
of plus type, using $f(\cdot/d),g(\cdot/d)$, including
both $Z_T$ factors. Then for some fixed $0<c<C$,
\[
 \begin{split}
   c\le e^{-u^A[P]}\mathcal Z_P &\le C,\\
   c\le e^{-u^A[P]}\mathcal Z_P(f,g)&\le C.                         \tag{2}
 \end{split}
\]
This holds for the retained A periods and all
sufficiently fine cutoffs on each. The constants
can depend on the chosen $x,d$. The same conclusion
holds after rescaling each profile to physical
integral one.

## 2. Four directions and a strictly positive test

We give details on the continuum input of Band §1.
On the flat magnetic bundle over the unit torus
insert the degree-one clutching map $g_0$ of a
small round three-sphere in a ball, using the inner
connection $r^2 g_0^{-1}dg_0/(r^2+\rho^2)$ and the
outer connection $-\rho^2(dg_0)g_0^{-1}/(r^2+\rho^2)$
in their respective gauges. Cut the latter smoothly
to zero between $R$ and $2R$ with $R$ fixed. Indeed
for $\theta=g_0^{-1}dg_0$, $A=u\theta$ has
$F=u'dr\wedge\theta+(u^2-u)\theta^2$ and
$ru'=2u(1-u)$ before the cutoff. With the three
unit quaternion forms orthonormal on the unit sphere
this is of one duality. On the cutoff annulus
the opposite component is $O_R(\rho^2)$.
For clarity, the index four here can be checked
directly. For the smooth skew Dirac operator $D_c$
use $-D_c^2=\nabla^*\nabla-B$, $B=\tfrac12\gamma^\mu
\gamma^\nu F_{\mu\nu}$ in adjoint color. Anticommutation
with chirality pairs all nonzero eigenvalues of
$-D_c^2$ between the two chiralities, so the spin
supertrace of its heat operator is the index.
In flat coordinates the only term contributing
to this trace as time tends to zero is
$(4\pi)^{-2}\int\operatorname{str}(B^2/2)$.
Here is a short justification on this bundle.
In a fixed small neighborhood of the diagonal
multiply the Gaussian by $\sum_{j=0}^3 t^j U_j(y,z)$,
with $U_0$ straight parallel transport, and solve
\[
 (j+(y-z)\cdot\nabla_y)U_j=(\nabla_y^2+B(y))U_{j-1}
\]
by integration on each segment with weight
$\sigma^{j-1}$ and back transport to the endpoint.
The coefficients are smooth and intrinsic. Cutting
off inside this neighborhood contributes only an
exponentially small residual. The other heat
equation residual is bounded in sup norm by $C t$
by the Gaussian bound. Its convolution in time with
the heat semigroup has sup norm $O(t^2)$, since the
pointwise norm estimate follows by applying the
maximum principle to the squared norm with potential
bounded by $2\|B\|_\infty$. The parametrix has delta
initial data, so this also estimates the diagonal
error. Through $U_2$ fewer than two $B$ factors
give vanishing spin supertrace, and two factors
give $B^2/2$ on the diagonal. This proves the
claimed formula, using only the ordinary spectral
resolution of the smooth elliptic Laplacian on
the compact torus bundle.

Tracing the four gamma matrices with chirality gives
$\pm4\epsilon_{\mu\nu\rho\sigma}$, hence the absolute
index is $|\int\operatorname{tr}_{\rm ad}F\wedge F|/(8\pi^2)$.
In the inner frame the cutoff means $u$ reaches
one near the boundary. Thus the fundamental integral
is $\int_0^1 2(u^2-u)\,du$ times
$\int\operatorname{tr}_{2}\theta^3$. The latter has
absolute value $12\cdot 2\pi^2$ by the three imaginary
unit quaternions. The adjoint trace multiplies
the invariant quadratic form by four, directly
from eigenvalues $0,\pm 2z$ against $\pm z$.
This gives four even on the nonliftable bundle,
since curvature vanishes outside the ball.

On a cylinder of volume $s>0$ consisting of the
first two circles times a rectangle avoiding the
ball, each color has a half shift on one of these
circles. Therefore $\pi\|v\|_{2,\rm cyl}\le
\|\nabla v\|_2$. The scalar Poincaré bound for
$|v|$ with constant $1/(2\pi)$ controls its mean
by $3\|\nabla v\|_2/(2\pi\sqrt{s})$ by restriction
to the cylinder. Choose $\rho$ so the opposite
curvature costs less than half the resulting
kinetic lower bound. Then one chirality has zero
kernel and the other has dimension four. Choose
orientation to make the latter plus.

For a paired orthonormal frame $v$ of these four
smooth solutions let $H(y)=v(y)^*v(y)$. The function
\[
     b(y,z)=\tau H(y)\,\tau H(z)-\tau(H(y)H(z))
\]
is nonnegative by Pure chiral mass §4. It integrates
to $2^2-2=2$ by orthonormality. The diagonal has
measure zero. There are disjoint small balls on
whose product $b$ is strictly positive. Fix smooth
nonnegative unit-side bumps $f,g$, each of integral
one in one of these balls. Write
$B_*=\int f(y)g(z)b(y,z)\,dy\,dz>0$.
The balls need not lie in a single small chart.
All large-separation comparisons below use torus
distance. A later Ward movement can take place
in several charts.

## 3. Uniformity of the actual terminal graph

Sample the connection of §2 on the $n$ grid and
allow independent link perturbations of chord
$\le n^{-4}$. Use ordered lifts of the chart
transition at each vertex and the magnetic covering
links for the exterior. Each plaquette can be
evaluated in a common chart and has chord $O(n^{-2})$.
By (1) every local test of weakness on a fixed
power of $b_0$ around a root is good, including
the terminal repair test.

The projection $H$ in the terminal evaluation is
the transported projection with the full filter
of [Spin history (1)–(5)](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md).
At $M=M_{0,T}$ it uses, with $m_t=J_t-1$,
\[
 h_M(q)^{m_1}\prod_{t=2}^T
          h_{M_{t-1,T}}(q)^{m_t-m_{t-1}} .
\]
Each increment is zero or one. In the alias
coordinate $q=(p+2\pi r)/M$ the product after the
first factor costs at most $\exp(|\mathrm{Im}\,p|_1/4)$
by $\sum_{t\ge2} M_{0,t-1}^{-1}\le1/2$. The
nonprincipal sum in the free graph is bounded
uniformly by the summable product of
$(1+|r_\mu|)^{-2}$, and the principal multiplier
is $1+O(|p|^2)$ near zero. The pole removal of
Spin history §3 therefore applies with constants
of the **initial** smoothing index. In particular
the free projection has a positive exponential
moment and the free operator $P_+H+P_-(1-H)$
has value zero and derivative $\mathrm i\gamma_\mu/2$
at zero. Its singular value on the real cube
is at least $c|p|$, since the graph vector has
size at most $C/|p|$ there. All path transports
in the local charts are unitary. The square of
the transported involution differs from one by
$O(n^{-2})$ in absolute row and column norm by
exchanging paths with the second length moment.
A full-period mismatch costs an exponential tail
by keeping the actual path labels. The polar
correction costs the same $O(n^{-2})$ by the
inverse square root series.

Let $C_0=(1-H)G_0H$ now denote the stationary graph
correction, distinct from the mass matrix in Pure
chiral mass. Its estimate uses the two rows of
[Stationary history §§1–3](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
at the terminal index, with the actual stationary
comparison of [Stationary input](stationary-input.md).
Their absolute exponential bounds are fixed at
that index before the slot weight. Each nonwinding
monomial contains one or two curvatures. The
enclosed area losses are paid by the length
moments, and a period label with bounded Lie
coordinate has exponentially small coefficient.
Consequently $\|C_0\|_{\rm abs}\le C_L n^{-2}$.
For the projection $F$ on $(1+C_0)\operatorname{ran}H$
the same bound holds on $F-H$ by inserting
$(1+C_0^*C_0)^{-1}$ on the occupied space.
Here $L$ in constants allows the initial fixed
ratio data. No constant in this paragraph grows
with the number of subsequent widths.

For use in the terminal summation we spell out the
consequences for $D_F=P_+F+P_-(1-F)$. For each fixed
smooth section $v'$, $J_n v'(o)=n^{-2}v'(o/n)$
in the site frames satisfies
\[
 \|D_FJ_n v'-(2n)^{-1}J_nD_c v'\|_2\le C_{L,v'} n^{-2}.
\]
Indeed the free moments just computed give the
first two Taylor terms in the common chart.
The path Taylor remainder uses the second moment,
the link perturbation the first, and the polar
and graph changes the absolute bounds above.
The adjoint has the corresponding estimate with
$D_c^*$. For a smooth cutoff $\chi$ in a chart the
free singular bound applied to the extended
$\chi u$ gives
\[
 \|\nabla_{\rm lat}(\chi u)\|_2\le C(\|D_Fu\|_2+n^{-1}\|u\|_2)
\]
using the first moment for the cutoff commutator and
the $O(1/n)$ links in that chart. The margin to the
chart edge pays the exponential tail. These two
inequalities hold on the entire perturbation patch.

Hence the minus singular values and the fifth
singular value are at least $c/n$ by compactness.
Otherwise multilinear interpolation of $n^2 u$
for unit columns with $n D_Fu\to0$ has bounded
first derivatives in physical $L^2$ and differs
from its step version by $O(1/n)$ in that norm
of values. Strong compactness on each of finitely
many charts preserves orthogonality. Testing with
the adjoint samples puts the limits in the
continuum kernel, contradicting §2 in either case.
The four plus samples have norm ratios $O_L(n^{-2})$.
Since $D_F=(1+\gamma_5(2F-1))/2$ is normal, the
two spin blocks of $D_FD_F^*$ are $P_+FP_+$ and
$P_-(1-F)P_-$. For an eigenvalue $\lambda\in(0,1)$
on plus, the map $P_-F$ has norm ratio
$\sqrt{\lambda(1-\lambda)}$ and gives the same
eigenvalue on minus. Thus **all four are zero**.
Their space $E$ equals $\operatorname{ran}P_+\cap\ker F$.

On $E^\perp$ the lattice Fourier bound on each
chart with integrable weight $|\hat p|^{-2}$ in
four dimensions now gives $\|u\|_\infty\le
C\|D_Fu\|_2$. Project the four samples onto $E$
and normalize by their Gram inverse square root.
For the paired frame $E_n$ and $V_n=(1-H)E_n$
we get
\[
  \|V_n-J_n v\|_2\le C_L/n,\qquad
  \|V_n\|_\infty\le C_L n^{-2}.                                    \tag{3}
\]
Indeed the complementary samples have these bounds
by the spectral gap and the last Fourier estimate.
The Gram error is $O_L(1/n)$ by smooth sampling and
$\|HE_n\|_2\le C_L n^{-2}$ since $FE_n=0$.
The projection onto plus from $(1+C_0)\operatorname{ran}H$
is bijective onto the complement of $E$ in plus by the
minus bound. Let $A(U)$ be its determinant from the
original occupied basis after $1+C_0$ to that complement
in paired bases. Then $A(U)\ge(c/n)^{6n^4-4}$ since
$1+C_0$ does not decrease norms on the occupied space
and the determinant of the paired unitary factor is one.
The inverse graph $X$ over this complement and its
adjoint have bounded coordinate columns. In fact
$1+X^*X$ there is the inverse of $P_+FP_+$, and the
minus analogue holds for $1+XX^*$. Use the last
Fourier estimate on the reduced inverse and duality.
Extend $X$ by zero on $E$ and on minus. Factoring out
$\bigwedge(1+X)$ to the left conjugates creation
columns by $1-X$ and removal columns by $1+X^*$,
as in Band (9). Their norms for projected sites
are at most $C_L$. At least four creations must
use $E$ even in a word with removals. Their components
are bounded by (3), since $P_E X=0$. Expanding the
choice of creations gives for every ordered word
$W$ of $k$ slots
\[
 \big|\langle\Omega_+,W\bigwedge(1+C_0)\Psi_H\rangle\big|
       \le A(U) C_L n^{-8} c_L^k.                                  \tag{4}
\]
Both constants precede the choice of the terminal
slot weight. This bound is relative to the actual
determinant, even when it is very small.

## 4. Actual return to the magnetic box

We prove the bounds on held rows used below, with
all couplings, waves, shifts and inverses kept at
their A values on **every** step. Use the variable
step of [Physical step §§2–6](physical-step.md)
and the side comparison of Same vacuum §4. We
describe the additional P argument since estimates
for a difference of fits alone would not suffice.

Put $\nu_s=n_s/b_s$ and $R_s=\nu_s^{3/4}$. Compare
complete support lists **before** projecting or
forgetting a scalar. For cover below $\kappa_j\nu_s$
including paths, halos and dependency lists, choose
a common lift of the whole connected set. Here
$j=J_{s+1}$, and $\kappa_j$ is chosen small for
the finite support constants of this step.
We verify the magnetic identifications of
[Complete lifts §§1–3](../actual_corrected_common_gap_original_antecedents_20261231/magnetic-complete-lift-negative-tests-and-frames.md)
in the comparison as follows.

* Each fundamental cycle from lifting along a tree
  has length less than half the smaller period. Use
  the actual covering links as Haar variables. In
  section coordinates choose the transition at each
  site once, including its fundamental sign. The
  sheet matrices conjugate color, and spin signs
  are endpoint factors. Closed short paths have
  the same lifted products. A full-period path
  retains its transition with its length charge.
* Conditional on the links use the same local
  Haar frames after absorbing the site gauge on
  the right. The actual arguments, including those
  of any Borel tie rule, then coincide. Raw and
  repaired tree transformations have a common
  root factor, so the **relative** change and its
  exterior action in [Root gauge](root-gauge.md)
  are carried by the site frames. No equality of
  two different tree transports is required.
  With [Deleted tests §§4–6](deleted-tests.md)
  both the failures and negative answers and all
  send endpoints are present. A short restriction
  of the cyclic instructions cannot close around
  the torus, so its joint marginal is the common
  open restriction as in Same vacuum §4. Repeated
  queries use the same variables.
* The same lifted frames apply to all active and
  unused window rows before taking the Gaussian
  restriction. Winding and long kernel terms are
  costed with their spare length or cover exponent.
  For an inverse restricted to the window use the
  boundary residual of Same vacuum §4 at a fraction
  of the smaller period. This includes diagonal
  scalar logarithms by the same contour argument.
  The analytic projection of §3 and stationary
  rows use absolute path norms, unchanged by
  the unitary crossing matrices. No global sign
  or rank predicate is evaluated on a short
  approximation. The last exterior pairing is
  always on the actual P space.

For precision, let $D_s$ be the per-root difference
of the regular and forced arrays in units $w_s$,
including the long pieces in the difference norm.
Let $\Delta_s$ be the discrepancy of the emitted
scalar per root. On the common inputs long records
and stationary winding terms cost
$p_s(e^{-c_j\nu_s}+e^{-c_j n_s^{3/4}})$,
where $p_s=C'_j x_s^{C'_j}$ allows reciprocal
widths and the local constants after ratio choice.
For a discrepancy on the same lists, telescope
the entries retaining one distinguished occurrence.
The scalar principal term costs at most a constant
times $L^4$ including preimages, the constant pair
at most $C_j L$ and open words the absolute
undifferenced bounds of Physical step. Terms with
another hit or a forced incidence have the small
hit or seed reserve of Physical step §§3–4. This
is [Magnetic denominators (3)](magnetic-denominators.md)
at the current pair of widths before any cancellation
of the distinguished input. In particular a P
reading which does not vanish remains in its regular
row with the good indicator. The step has no
derivative of an independently chosen P adjustment.
Since the $w$ ratio is bounded this proves
\[
 D_s+|\Delta_s|\le p_s\left(D_{s+1}
                  +e^{-c_j\nu_s}+e^{-c_j n_s^{3/4}}\right).          \tag{5}
\]
The bare scalar is common. At startup the long
projection terms obey the corresponding tail bound.

Choose initial size and delays so $R_{s+1}\ge
3R_s$, $\log p_s\le R_s/4$ and the two new costs
without $p_s$ are each at most $e^{-3R_s}$.
For the second this uses $b_s^{3/4}\to\infty$.
For each fixed neighboring order these requirements
follow from the lower side growth and can be
included before entry to that order, as in
[Schedule comparison](schedule-comparison.md).
Downward substitution gives $D_s+|\Delta_s|
\le e^{-R_s}$. It closes the input balls on which
the estimate of extra occurrences was made.
In particular the P arrays cost $O(w_s)$ and
$\sum_s V_s|\Delta_s|\le C n^4 e^{-R_0/2}$
by geometric growth. This proves transfer of
the **A scalar per site** without a factor repeated
once per site at each step of (5).

## 5. Two real marks and the two patches

On the larger A side extend the two P profiles
periodically. Use the rooted norm rather than
their extensive sum. At level $s$ the single
A input has per-root bound
$C a_0^4 M_{0,s}^{-1+\epsilon}$ for any fixed
small $\epsilon>0$ by [Fixed period §2](fixed-period.md)
on the lowest column and Pure chiral mass (4).
The test lengths $b_s^2 a_s$ on these profiles
cost $b_s^2/n_s$ per derivative, hence are bounded.
Only fixed low derivative orders are needed for
these mass columns. In these same units, the
P difference satisfies (5) with an additional
$p_s D_{s+1}$ on the right and with $p_s$ enlarged.
In fact one mark has at most $L^4$ child choices
at the parent, the coefficient of the distinguished
unmarked replacement has the same hit sum as in
Physical step §6, and the unit change is a single
ratio power. At bare birth the coefficients of
(2) of Pure chiral mass are literally common.
Use again the induction of (5), allowing a smaller
constant in the exponential. This gives difference
$O(e^{-cR_s})$ in the stated units. Neither
geometry has a charged singleton scalar since the
index is zero modulo four and the character is
$-1$ as in Magnetic denominators §2.

There is no cross contact or pair mark at the
bare end. A new joint term at $s$ uses two
singletons and costs at most
$C a_0^8 p_s M_{0,s+1}^{-2+2\epsilon}$ per root
by the two-input bound of Physical step §6.
The complete support before scalar extraction
contains both groups of descendants. Since the
test supports are separated by a fixed fraction
of the side it costs an additional
$e^{-c_j'\nu_s}$ after spending the spare cover
exponent. Cell diameters can be absorbed since
$n_s/b_s^2$ is large even at zero. An old joint
term is transported linearly with at most $p_s$
including short scalars. Thus (5) with this
forcing bounds the sum of terminal joint costs
and all emitted joint numbers by
$C a_0^8 n^4 e^{-cR_0}$, summing over $V_s$
for the latter. All these estimates precede
division by a vacuum.

On the patch of §3 the only terminal coefficients
needed are now the regular ones, since the
mandatory tests for an unrepaired failure are
absent. The weight-three A column on the constant
test with vector $v_+$ has norm $\le K$ per root
with a spare cover exponent and slot weight
$h=h_0$, by Fixed period §2. There $K$ is fixed
before $L=L(J_0)$ and $h$, because the compact
two-slot representatives carry $h^{-2}$ and the
remainder uses the zero-reading contraction.
The matrices use the complete average of children.
The flat short two-slot test reads exactly $v_+$
including $h^2$. Character forbids zero slots and
parity leaves only even slot counts. These are
the column inputs of [Terminal four §§1–3](terminal-four.md).

After extracting $a_0^4$, each true mark differs
in the terminal weighted norm from this constant
column times the root profile by $o(1)$ per root
at fixed initial ratios and weights. Indeed the
P difference was just bounded, $G_{T,0}-1=o(1)$
by (4) of Pure chiral mass with initial delays,
and subtraction of the profile value uses the
factor $b_0^2/n$ in the profile norm. On a lifted
support spend a cover unit for the diameter,
on a winding one use its tail. The constants
are uniform in $T$. The full regular unmarked
exponential minus one costs
$\exp(C n^4 w_0)-1=o(1)$ in the slot norm on
this patch. Use (4) for all these errors and
the joint cost above, paying for at most $n^8$
choices of roots.

For explicit control of the remaining constant
columns put $m_0=\lceil L^{1/3}\rceil$. Equations
(3)–(4) allow precisely the argument of Terminal
four (2). For $k>4$ slots, $h^4(c_L/h)^k\le
c_L^6/h^2$ since $k\ge6$, $h\ge c_L$. For four
slots first discard cover above $(1+\log n)^2$.
In replacing $V_n$ by $J_n v$, the total absolute
error of one shifted slot summed over roots at
a fixed displacement is at most $C_L n$ by
(3) and Cauchy–Schwarz. Summing the polynomially
many displacements in $1+\log n$, the other
three bounds $C_L n^{-2}$ and the second root
give $O_L((1+\log n)^{C_L}/n)$. Only **after**
this replacement charge the cover $\ge m_0$
by $C_*e^{-m_0}$ using the continuum sup norm,
so $C_*$ is fixed before $L$. On the short terms
the radial link chords are bounded by
$C_L(1+b_0)^2/n^2$ by exchanging plaquettes.
Flatten the links in the coefficient only, using
the weak derivative norm at cost
$C_{L,h}(1+b_0)^C/(n^2 t_0)=o(1)$ by (1).
Move the smooth samples to the root in these
frames for an additional $O_L((1+b_0)^C/n)$.

The flat reading now fills two plus slots per
mark. Undo $h^2$ once each and use the polarized
wedge of Pure chiral mass §4 with the sampled
frame. The Riemann sum tends to $B_*$. The
resulting pair coefficient divided by
$A(U)a_0^8 h^{-4}$, apart from the real common
scalar density, is
\[
             B_*+O(C_*e^{-m_0})+O(C'_L h^{-2})+o(1).
\]
First choose $L$ and then $h$ to make each fixed
error less than $B_*/6$. Then take $x$ and the
entry delays large enough for the remaining error
to be less than $B_*/6$. Higher plateau choices
use the neighboring ratios of Physical step and
never alter the constants of §3. This order is
allowed in the selection of Same vacuum. It is
not an adjustment at a measured cutoff.
For the vacuum use instead links within $1/x$ of
identity in the flat covering frames. Each color
has a half shift, so the smallest free momentum
is at least $\pi/n$. The dyadic estimate
$n^{-4}\sum_p |p|^{-2}\le C$ bounds each site
column of the free graph and adjoint, as in
Same vacuum §2. The absolute perturbation of
the projection is $O_L(1/x)$ by its first moment
and polar series. Thus the plus singular values
stay above $c/n$ and the graph changes by
$O_L(n^2/x)$ by the inverse identity, identifying
the two nearby ranges by the restriction of the
new projection. The graph correction in the
exponent costs $O_L(n^4/x)$ and the remaining
exponential costs $O(n^4 w_0)$ in the same norm
before exponentiating. The slot conjugation has
fixed site bounds by the graph comparison, covered
by the initial $h$. Hence the vacuum reading on
this patch is at least half the unexcited
overlap for the perturbed projection, itself at
least $(c/n)^{6n^4}$.

Finally the real compensated gauge and stationary
scalar on either patch is at least
$\exp(-C_{L,h}(1+x)n^4)$ by Same vacuum §2 and (5).
The patch Haar masses are at least
$(c_1 n^{-12})^{4n^4}$ and $(c_1 x^{-3})^{4n^4}$
respectively. Outside each patch the corresponding
**marginal** is nonnegative. Indeed the bare
vacuum and pair have that sign by the paired
orientation and Pure chiral mass §4. The
conditional gauge kernels are positive of mass
one, and each rectangular transfer preserves
the empty bra on every exterior argument by
[Physical step §2](physical-step.md). This
identifies the marginal after averaging the
auxiliary tags, including saturated coefficients.
There is no positivity assertion for separate
terms of a support expansion. Integrating on the
two patches proves the lower bounds of (2).
For the upper bounds use the absolute terminal
estimate of Same vacuum §2 with (5), the two
total costs $C a_0^4 n^4$ of the singletons and
the bounded joint cost. This finishes (2).

Thus a positive number can be read on P uniformly
in the original cutoffs with the common A marks.
The identity of that number with (7) of Pure
chiral mass still requires comparison of local
fields and Ward operations on P.
