# One bare trajectory and one denominator for the current tests

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We propagate [the physical step](physical-step.md)
to the comparison of two prescriptions. Use the original
[trajectory §1](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md)
with the common small constants of
[the corrected representation §§1–3](../actual_C16_analytic_revalidation_20261231/C16-corrected-unmarked-analytic-clauses.md)
chosen before the fit. The gauge links are periodic, the center
twist is trivial and the spin signs are all negative. The mass
is identically zero. A bare coupling here refers to one choice
at each pair of regulators. It need not be constant as the
period changes.

## 1. The original normalization

First use the fixed ratio $L=3^k$ with four spin averages.
For clarity about the orders used in this application of Physical
step, take six link derivatives and two displacement moments
in its §§2–5, and use its §6 only for the low pair below.
The two moment uses for the old exponent were the second
difference and the affine comparison. The latter uses the
scalar part of [Root gauge §§3–4](root-gauge.md) at that
order, with the second difference remainder divided by the
direction envelope $(1+d)^2$. No assertion at the top odd
weight of an increasing schedule is needed here. The spin
end estimates through two differences use exactly the fixed
four-filter bounds of [Spin Gaussian §5](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md).
The gauge convolution order and other fixed choices are
those of the original stationary hierarchy. All neighboring
ratios now coincide. The original spin and gauge readings use
$q_f=\pi/n_0$, $q_g=2\pi/n_0$ at outputs, where $n_0$ is
$32$ times a power of three between $C_L b(x)$ and
$3C_L b(x)$. For sufficiently large $x$ these satisfy all
the smallness requirements of Physical step §5.

Take $x_s=x+s\ell$, $\ell=11\log L/(3\pi^2)$,
$r_s=x_s/(1+\log x_s)^{30}$,
$m_s=u_{g,s}+u_{f,s}$ and $c_s=x-\sum_{l<s}m_l$.
[Stationary input §4](stationary-input.md) gives the gauge
endpoint estimate. The spin part uses
[Screening (8)](../overlap_adjoint_20261205/overlap_occupied_screening_dec24.md)
on the stationary calibration. The ordinary fixed spin
column and its first two derivatives on the regular chart
are unchanged by the off-domain extension in Deleted tests.
The four spin signs affect the periodization of the lifted
terms as in [Hierarchy §2](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md).
Thus $c_s=x+3s\log L/\pi^2+O_L(1)$ uniformly in the bare depth.
This distinction between the two slopes is needed even in
the first prescription.

On the product of the trial disks $|\beta_s-c_s|<3r_s$ the
physical step yields $\Delta_l$ holomorphic in the *later*
arguments only, with $|\Delta_l|\le d_l=C_L/S_l$. On a trial
one stores the mismatch of the update with the trial output.
For $x$ large $4d_l\le r_{l+1}-r_l$ and
$\sum d_l/r_{l+1}\le1/400$ by comparison to the integral
of $(1+\log v)^{30}\exp(-(\log\log v)^2)/v$.
The map
\[
       \beta_s\longmapsto c_s+\delta+\sum_{l<s}\Delta_l
\]
on full vectors maps the closed radii $r_s$ into themselves
for $|\delta|<r_0/8$. Its Lipschitz constant in the ordinary
supremum norm is at most $1/400$ by Cauchy on each line of
later arguments at radius $r_{l+1}$. Iteration gives the true
trajectory, real for real $\delta$. The deviation of its
increment from the constant vector $\delta'-\delta$ is bounded
by $|\delta'-\delta|/399$ in the same norm. The input of
[Vacuum window §1](vacuum-window.md) uses
$t=8\delta/r_0$ and $b(t)=\beta_N(t)-2\kappa_{\rm collar}$.

In identifying this fit one needs the whole output at fixed
external field. With the later couplings and the trial wave
fixed, undo the exclusions and sum the deleted tests in
Physical step §2. The signed maps at the raw links and the
conditional measure are exactly those of the original fit.
At the external identity and in its weak neighborhood the
reference line is nonzero by the exponential representation
on that germ. The full two-slot coefficient relative to the
line, and the Hessian of the logarithm relative to its
prescribed stationary subtraction, give the two intrinsic
tests of [Readings (2)](../overlap_adjoint_20261205/overlap_occupied_readings_dec24.md).
An extracted constant changes neither. The wave and the
outgoing coupling are therefore fixed by the unexpanded
functionals. This argument is valid also if different
intermediate support tests were used on an identical lattice.
It uses the same physical sampling choices. Nothing is
identified between two different physical sampling rules.

## 2. Existence of the physical division

Put $n=n_0 3^i$, $V=n^4$ and $D_{i,N}(t)=e^{-u_0}\mathcal Z$
using precisely the scalar in §1. The normalized gauge kernels
and the empty bra preserve the full partition function. The
termwise operator norm of each projected creation or removal
is at most one. Exponentiating the regular anchored and forced
hit sums of Physical step, with the clipped gauge rows and the
stationary graph bounds, gives
\[
             |D_{i,N}(t)|\le e^{M V},\qquad |t|<1 .
\]
At a fixed level the same estimate holds on the compensated
ket density with $C_{L,h}(1+x_s)$ in place of $M$ and
the number of sites there. At real displacement the empty
marginal after averaging the tags is nonnegative by the
physical paired orientation and the actual gauge likelihoods.

For $i<k$ restrict the last links to chord less than $1/x$.
On this set every indicator is good. On the free band the
plus singular values are at least $c|p|$ by the four-filter
symbol. Thus the free graph over plus has squared site norms
bounded by $C n^{-4}\sum |p|^{-2}\le C'$ by dyadic shells,
since $|p|\ge2\pi/n$. The projection changes in absolute row
and column norms by $C_L/x$. Restricting it to the flat range
and subtracting inverses of the two plus maps bounds the change
of graph by $C_L n^2/x$. Its vacuum overlap is at least
$(c/(2n))^{6V}$ by multiplication of the singular values.
The conjugation on individual slots in
[Fixed vacuum (2)–(4)](../overlap_adjoint_20261205/overlap_order_vacuum_dec26.md)
therefore still has bounded site cost. The change of the
vacuum coefficient relative to that overlap from the graph
correction and regular exponent has modulus at most
$\exp(V(C_{L,h}/x+w_0/1000))-1\le1/2$. Here $w_0=g t_0$
uses the first input scale, and $n\le C'_L b(x)$.
The Haar mass of each link ball is at least $c_1 x^{-3}$.
The scalar action on this set costs at most $MV$ in the
logarithm. Integration gives $D_{i,N}(t)\ge e^{-A_0 V}$
for real $|t|<1$ on the first $k$ periods.

For $i\ge k$ identify the **same** microscopic lattice at
$(i,N)$ and $(i-k,N+1)$. For real $|y|\le1/8$ in the second
displacement set $t=8(\beta'_1-x)/r_0$. Then $|t|\le1/4$
and the shortened list lies in the first disks by
Fixed vacuum (6). The common raw fits agree inductively from
the common bare end by §1. The adjacent wave radii differ by
at most two and each root lies within $3/32$ of its radius.
Both meshes contain the same pair of reading momenta. At
identity the short constants differ by at most the sum of the
two regular bounds per site, and one extra increment of the
scalar costs at most $C_{L,h}(1+\log x_1)V/L^4$.
Consequently
\[
       D_{i,N}(t)\ge e^{-\eta V}D_{i-k,N+1}(y)                     \tag{1}
\]
with fixed $\eta$. Choose $A\ge A_0$ with
$\theta(M+A)>M+\eta+A/L^4$,
$\theta=1-\log4/\log7>L^{-4}$. If the maximum on the real
eighth interval were below $e^{-AV}$, the three-lines
estimate on $D_{i,N}((e^\zeta+e^{-\zeta})/16)$, for
$0\le\Re\zeta\le\log7$, would bound it by
$\exp((M-\theta(M+A))V)$ on the quarter interval.
Indeed the larger ellipse stays in the unit disk, and
$\cosh(\log4)>2$. Equation (1) at a maximizing $y$
contradicts this by induction on $i$ simultaneously at
every depth.

This proves both preselection inequalities of Vacuum window.
Use its §§2–4 on these functions. There is one full-measure
choice of $t$ and one depth subsequence with an unbounded
sequence of periods on which, after the onset for each period,
\[
                  e^{-u_0}\mathcal Z\ge e^{-H V}.                  \tag{2}
\]
Exclude also the countable exceptional values of the original
local mass test by [Ward §4](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md)
and the nonconstant bare fit of §1. No lower bound for that
test uniform in the cutoff is used for (2). No positive mass
or lower bound for a Pfaffian at all fields is used either.

## 3. The auxiliary pair comparison at the very same cutoff

The new schedule needs a comparison of fitted couplings. We
give the analytic input for the two raw insertions in
[Ratio (1)–(2)](../overlap_adjoint_20261205/overlap_schedule_ratio_dec26.md) before
using them. This will use only a shortened history already
known to lie in the real bands. The following calculation
involves the raw charged and axial pairs of
[Witness (1)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md).
They are low-dimensional probes of the bare measure here.
There is no use of a physical supercharge identity.

Take a box with terminal index $i$ and
$b_i^2\le n_i\le B b_i^2$, $B$ fixed. The small-ball argument
of §2 works with $x_i$ in place of $x$ since now
$V_i\le B^4 b_i^8$, $V_i(C'_j/x_i+w_i)\to0$ after delay.
The filter estimates are [Spin history §§2–3](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md).
This gives
\[
        |\log(e^{-u_i}\mathcal Z)|\le C'_j x_i V_i                  \tag{3}
\]
including at the bare end. This auxiliary division precedes
any comparison of fields across the two prescriptions.

We detail the use of the local comparisons in
[Tangent §§3–5](../overlap_adjoint_20261205/overlap_schedule_tangent_dec26.md).
The normalized pair at level $s$ uses $P_3/h_s^2$.
Thus its step matrix in physical letter units is
$L^3(h_{s+1}/h_s)^2 M_s$ where $M_s$ here is the ordered
weight-three transfer matrix. The conversion takes place
before forming products. The pair and the unmarked comparison
tensors of [Match §§1–2](../overlap_adjoint_20261205/overlap_window_match_dec25.md)
can be localized on the common short rectangles as follows.

* The zeroth pair kernel has the two-end bound at rate zero
  with its second moment, by the projected transfer in Tangent
  §3. Use the smaller positive rate there for the omitted
  lengths after choosing $L$. For its first two derivatives
  use the stationary jets of [Stationary input §§1–3](stationary-input.md),
  the ordinary occupied paths of
  [Rooted germs §5](rooted-germs.md) and the actual projected
  pair at the marked root. More explicitly, adjoining a pair
  on the left of the rectangular map gives a sum over two
  opens or incident pairings. At a marked root there are only
  two distinguished letters. In each term of a derivative of
  order at most two the added kernels form chains of the two
  end maps or the contraction kernel and their derivatives.
  Their analytic sums with length reserve are bounded by
  convolution from the marked root. A derivative of an
  inverse inserts one or two differentiated kernels between
  those same bounded inverses. A change at one tree site
  telescopes on one of the chains and includes that site in
  the joint length. This proves the estimates of Rooted germs
  (1) also for the comparison at a fixed mark. Covariance
  under the change of internal tree coordinates is the same
  because the contracted ends transform inversely, and the
  transformation fixes the output roots. The positive-order
  comparison terms need only fixed-ratio bounds. At the
  physical start use the unprojected raw pair followed by
  the rectangular action on its incoming state.
* At a fixed open pair subtract the flat transported term
  with its actual coarse paths. On the joint read set its
  unused fine profile can be deleted with error
  $p g^{-C}\exp(-c S^2/(1+b)^C)$ by Physical step §2.
  For reads exceeding cover $(1+b)^2$ first spend spare
  cover on that part. The unused coordinates now integrate
  to the very same marginal on all other reads. Hence the
  flat open factor cancels from every connected term with
  an additional vertex, even for common reads. Terms with
  an incident pairing remain. On the cut representatives
  the two coarse jets of the subtracted transport have
  to be restored as in Match §2. A discrepancy of selectors
  or an ordered reference change has its prescribed flag.
  The single allowed insertion can first be reduced by
  $g^4$ in the absolute estimate and restored on these
  exponentially small errors.
* The first two remaining expectations are now those of
  [Loop §§2–3](../overlap_adjoint_20261205/overlap_window_loop_dec25.md). In the
  product of conditional means subtract the common
  tree-independent first coefficient at the marked root.
  For a Gaussian cross contraction sum outwards from
  this root. The cut versus full error uses one
  exponentially small factor with all other moments
  bounded as in Rooted germs §7. In the unmarked part
  keep the four-letter constant of Physical step §4
  in the comparison tensor. With six derivatives the
  terms omitted after these subtractions have three
  weak factors, or one weak factor times a wave or
  comparison correction of cost $pg^2$. The loss is
  $p g^3$. This last estimate follows by applying the
  argument-hit count of Physical step §3 to the subtracted
  Taylor remainder with two additional available kernel
  derivatives. The unmarked scalar is allowed its full
  $O(w_s)$ bound. Its interaction with the open constant
  has just canceled. A closed axial term on an indicator
  uses the extraction of Physical step §5. Its linear jet
  vanishes by color symmetry, so the unextracted term
  costs $pg^2$, and generating slots from it requires
  another vertex.

In the notation of Tangent (5) this gives, with
$g=x_{s+1}^{-1/2}$, a bound $p_s/x_s$ for the closed
axial term by iteration, and
\[
 \begin{split}
 \|R_s\|+h_s^2|z_s-\zeta_s|
   &\le \tfrac14\|R_{s+1}\|+p_s g^3,\\
 \|G_s\|+|\widetilde\lambda_s-1-\alpha_s|
   &\le \tfrac14\|G_{s+1}\|+p_s\|R_{s+1}\|+p_s g^3 .
 \end{split}                                                       \tag{4}
\]
Here $R$ is the unmarked positive-slot error, $G$ the
marked error in divided units and $\zeta,\alpha$ the wave
and pair readings of the indicated comparison.
For the leading terms use the two unmarked zeros and the
zero marked reading. The marked remainder costs $C_j L^{-4}$
per child and the uniform insertion has factor $L^{-1}$
before summing $L^4$ children. Both gains are thus $C_j/L$
even after the fixed normalization of the pair. The measured
wave and the two opposite wave stencils use Physical step
§5, so no ratio of neighboring $h$'s accumulates. This
justifies the constants $1/4$ after ratio choice. Error
terms start at zero. Taking $p_s g^{1/4}$ small yields
$\|R_s\|\le x_s^{-11/8}$ and $\|G_s\|\le x_s^{-5/4}$,
including the stated logarithmic error of Tangent (6).

The passage to the interval sum in Tangent (7)–(9)
uses the [single joint gauge law and endpoint proof](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U03-851-original-Tangent-one-pole-common-cut-response-dec30.md).
The two evaluations there use the Hessian completed on
the actual slice in Stationary input §1. At positive folded
cut the change to a transverse field plus a gradient is
invertible and its constant Jacobian cancels. The occupied
jets and unmarked scalar needed there are exactly those
in (4). In particular the one-pole cancellation is applied
to a normalized coefficient on the weak chart only. At
successive levels the common cut is multiplied by the actual
ratio. The two endpoint terms telescope on any finite interval
before taking the cut away. Together with
[Stationary history §§3–5](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
this gives the mass logarithm $\log(\beta_t/\beta_i)$
and zero axial logarithm, both up to
\[
 C\left(\frac{(1+\log x_i)^{1/100}}{n_i}
            +\frac{(1+\log x_i)^2}{S_i}\right).
\]
Indeed summing (4)'s log errors costs $O(x_i^{-1/4})$,
and the replacement of center increments costs a sum
bounded by the tail integral of
$\exp(-v^2+1.01v)$ at $v=\log\log x_i$.
The first term is the comparison at the smallest allowed
opposite diagonal momenta. In the mass doublet use the
orientation bound of Tangent §2. Its sign-changing entries
need a change of occupation or a nonprincipal flag, controlled
by Physical step §§2–3.

Now Ratio §§3–6 applies on this box. The two-input bound
is Physical step (2) and the single-child zero-reading
gain is Physical step §6. In the comparison to flat
propagation the regular contraction is $M-P$ for the
two projections of Ratio §5, retaining the subtraction
of $P$. It uses $PM=M, MP=P$ on that chart. The graded
errors along a plateau of length $O(K)$ cost at most
$p_q^{C K}x_q^{-1/2}$ for $K=\lceil\sqrt{\log x_q}\rceil$,
which is $o(S_q^{-1/2})$. The lower part of the history
uses (3). Its volume price is absorbed by
$q-i\ge x_i(\log x_i)^{18}$ since $V_i\le B^4 b_i^8$.
The charged means vanish and the axial means vanish by
translation and pair flips. The separated profile integral
multiplying the two leading traces is strictly positive.
Thus the axial denominator is nonzero and the two traces
give the ratio $(-4)3/(-12)=1$ before restoring their
conversion factors. We obtain for the actual raw observable
of Ratio §1, with $\mathsf b=\beta_N$,
\[
 \left|(\beta_q/\mathsf b)^2
     \mathcal R_{n_N,\mathsf b}(a_q/a_N)-1\right|
                \le C S_q^{-1/2}.                                 \tag{5}
\]
The fixed history version uses the same argument with
[Fixed running §§1–4](../overlap_adjoint_20261205/overlap_order_running_dec26.md)
and the original fixed width. In (5) $q$ is interior with
the full plateau window required in Ratio (1). This use of
two bare bilinears is unrelated to the ratio of topological
sector coefficients.

## 4. Comparing the compensated scalars

Use superscripts $1,2$ for the fixed and increasing histories.
Choose $L(j)=L_1^{k_j}$ with $k_j\mid k_{j+1}$. Take a
sufficiently large original level $s_1$ in an infinitely
recurring depth residue modulo the first $k_j$. Start scheme
2 there with $a_0^2=a_{s_1}^1$ and
$x^2=x_*+(3/\pi^2)\log(a_0^1/a_0^2)$. At each plateau take
a cutoff in the retained residue, then an infinitely recurring
subresidue for the next width, then an endpoint beyond that
cutoff in the subresidue. Endpoints can be as far out as
needed for all delays, weight ramps and the requirement that
$x$ grow at least to the cube of its value at plateau entry.
This implements [Common (4)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md).
At matched bare ends impose $\beta_{N_2}^2=\beta_N^1$ exactly.

When changing only the size of a shortened calculation,
the side comparison of Common §2 is needed **per site**.
Here are the details concerning the actual integrated terms.
Use the smaller $n_l$ and $T_l=n_l/b_l$ with $n_i\ge b_i^2$.
At the same trial numbers a lifted label on fewer than
$\kappa_j T_l$ balls sees no full displacement cycle, taking
$\kappa_j$ sufficiently small for the enlarged supports.
Its full instruction marginal is unchanged by
[Fixed vacuum §3](../overlap_adjoint_20261205/overlap_order_vacuum_dec26.md).
For a partial selection the inspection lists of
[Deleted tests §§4–6](deleted-tests.md) include even the
negative answers and the far ends of all sends. Thus the
same claim holds with the corrected comparison order. Shared
Gram rows still use the full window before restriction. Hard
fine variables are held in the common Haar coordinates.
Only the predictor, stationary and window coefficients vary
in the smooth integrands. The cut detector on a fine link
is evaluated on the same held link. Smooth chart profiles
that vary are estimated with their full reciprocal widths.

For a gauge inverse at a fixed spectral shift cut both
columns at a fraction of the smaller side. The interior
difference satisfies the inverse identity with the local
coefficient differences and a boundary residual. By
[Window floor §3](window-floor.md) the latter has exponential
cost in the cut radius. The identical reasoning for analytic
functions uses a contour separated from the fixed spectrum.
It applies to the flat logarithm per diagonal entry of the
extracted scalar. For the gauge stationary data the periodic
list before summing lifts is common by Stationary input §§3–4.
Use the winding error $e^{-n_l^{3/4}}$ of Stationary history
§3 for the spin data. The resolvent and marginal estimates
of [Schedule comparison §4](schedule-comparison.md) apply
linearly to these input errors. In particular the marked
difference on a principal set is taken after restriction.
Each product requires one telescoping difference. The spare
rates of Physical step §3 pay its position. A term extending
beyond the common lift uses spare cover, length, number of
slots or the seed rate there. This costs $e^{-c'_j T_l}$
even before collapsing any equivalent labels.

The trial wave difference costs at most $16/13$ times the
difference on its common disk. The sine and spin tests on
both boxes have the same frequencies with their actual
periodic and antiperiodic phases. On the input difference
use Cauchy as in §1, now also on the line of old arrays
in their $16w_l$ balls with linear short zeros. Thus for
the sum $H_l$ of the normalized lifted array difference
and the coupling difference, and the scalar increment
$v_l$ per output site, the resulting estimate is
\[
 H_l+|v_l-v'_l|\le C'_j x_l^{C'_j}
      (H_{l+1}+e^{-c'_j T_l}+e^{-n_l^{3/4}}).
\]
At the bare level omit the incoming term and use the
startup estimate. Since $T_l\ge b_l$, the logarithm of
the prefactor is at most $T_l^{3/4}/4$ after delay.
Both negative exponents have magnitude at least
$3T_l^{3/4}$ and $T_{l+1}^{3/4}\ge3T_l^{3/4}$.
Backward induction gives $e^{-T_l^{3/4}}$ as bound and
puts the trial on the other box inside the required disks
by Common (6)–(7). The per-site difference at $i$ is
bounded by
$\sum_{l\ge i} M_{i,l}^4 e^{-T_l^{3/4}}$, with
$M_{i,l}=a_i/a_l$. Since $T_l\ge T_i M_{i,l}^{1/2}$ the
summands are at most $C M_{i,l}^{-2}$. The common bare
constant cancels per site.

For completeness consider the first potential obstruction
to running scheme 2 downward, the smallest $\sigma$ reached
within its half radii. Write $s=s(\sigma)$ for the matched
level and $X=x_\sigma^2$. By the stationary endpoint bounds
of §1 and Stationary history (1) the centers, allowing the
original displacement, differ by $O((1+\log X)^{1/100})$,
and $r_s^1/r_\sigma^2\le5/4$ since the limiting maximal
slope ratio is $11/9$. These bounds give initial entry at
the bare end. Compare at a common intermediate side rounded
up to $32$ times a power of three above the larger of the
two $b^2$ scales times the fixed factor of Common §3.
The side ratios are bounded so (3) applies. Put
$H=\lceil X(\log X)^{20}\rceil$. If there are at least
$3H$ remaining finer steps, choose $q=\sigma+H$ or
$\sigma+2H$ with its entire window inside a plateau. At
most one joint can occur since $x_l^2\le X(\log X)^{21}$
on this interval by the delay and the imposed cubic growth.
The windows are disjoint and meet the conditions of (5).
On the auxiliary box the raw pairs in the two descriptions
have identical spacings, bare action and smearing radii
in bare units. Dividing (5) in the two schemes and taking
the positive root gives
$|\beta_q^2-\beta^1_{s(q)}|\le C(1+x_q^2/\sqrt{S_q^2})$
after the return to the original sides. Superscripts on
scale data here index schemes. If fewer steps remain use
the bare equality instead.

Propagating the deviations back only on this interval costs
at most
\[
 C\left((1+\log X)^{1/100}
            +X(\log X)^{21}/\sqrt{S_\sigma^2}\right)
                  \le r_\sigma^2/100
\]
by the $\Delta$ estimates. The original deviation relative to
its displaced center is at most $(r_s^1-r_0^1)/4$. Thus the
second deviation is at most $(5/16+1/100)r_\sigma^2$.
One further physical step would leave relative error at most
$11/30+1/40<1/2$, proving $\sigma=0$. At this endpoint one
can impose $\sum_{l<s_1}d_l^1\le r_{s_1}^1/100$ in advance
since $d_l^1$ decays faster than any inverse power of
$\log x_l^1$. The terminal deviation is therefore at most
$(5/400+1/100) r_0^2<r_0^2/40$. This proves continuation on
the original bare data without refitting those data.

Finally at $s_1,0$ apply (3) on the common intermediate
box of fixed size. The total $\mathcal Z$ on that box is
identical. The difference of the two scalar exponents per
site is bounded independently of depth. Return by the
summable estimate above to the physical period. With
$V_0^2$ denoting the number of terminal sites of scheme 2
and matched site counts on both schemes, (2) and the
finitely many original increments give
\[
     e^{-u_0^2}\mathcal Z
        =e^{u_{s_1}^1-u_0^2}e^{-u_{s_1}^1}\mathcal Z
        \ \ge\ e^{-C V_0^2}.                                       \tag{6}
\]
The analogous lower bound holds at every fixed further
level with its own constant by Physical step (1) and the
scalar increment bound. All equalities use the physical
plus bra after the full undivided source polynomial. Equation
(6) is sufficient for absolute estimates at fixed period.
Its volume dependence by itself is insufficient for taking
that period to infinity.
