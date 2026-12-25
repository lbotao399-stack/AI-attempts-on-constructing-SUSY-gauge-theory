# Uniform ultraviolet induction and continuation of the measured coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Input [joint graphs (1)](overlap_division_graphs_dec25.md)
through **d83f68c80c807e6da08b0cccfcfa3bed58370fb9**
and [unmarked integration](overlap_occupied_trajectory_dec24.md),
blob **861e6c03a5bd8857304e336f339076d1115f7b58**.
We use [November §§119–124, 126–129](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
in the thermal adjoint version proved in this packet.
In particular the local integration and the measured
change of variables have different kernels. We give
the norm for each and the exact connection between them.

## 1. Initial data and reentry

Use the order of choices of [reset §1](overlap_occupied_reset_dec24.md),
with the finite enlarged support reserves of
[tests §2](overlap_division_tests_dec24.md) and
[connected §§1–3](overlap_division_connected_dec24.md).
Take $L=3^{k_0}$ sufficiently large for the indicated
inequalities, then the slot weight and the coupling
delay, and $n_0$ as in [small §1](overlap_division_small_dec24.md).
All are fixed before any depth or period is specified.
Use the common $x_*$ of [target §2](overlap_division_target_dec24.md).
The actual single Majorana has zero bare mass, temporal
antiperiodicity, spatial periodicity, the given smooth
collar, and $\beta_{\rm bare}=\beta_N-2\kappa$ from
trajectory (8). The physical periods are $d=3^i$ and
$a_s=(n_0 L^s)^{-1}$ for $0\le s\le N$. Use the
unmarked trajectory at every cutoff. The integrated
real estimates below use the selection and delays
specified in §4. Initial array bounds and local
integration are independent of that selection.

At each auxiliary step $s+1\to s$ the input comprises
the clipped gauge action, scalar, stationary reference
with its full displacement, regular exponent, and
disjoint packing with all assigned flags. The raw
stencils or marked increments and the pending scalar
subtractions are additional coordinates.
The initial identity is [startup (1)](overlap_occupied_startup_dec24.md)
on the entire positive support, extended by zero
where the gauge product vanishes. Products are on
its left, in the specified order. Use its (2)
for the unmarked estimates. Use the actual word
transfers of [integrand §1](overlap_occupied_integrand_dec24.md)
and the simultaneous fit of trajectory (4). At
$x_s=x+s\ell$ the next regular and exceptional
bounds are $w(x_s)/1000$ in reset (1), with the
short zeros restored, $w(v)=(v+\ell)^{-1/2}\tau(v)$
as in components §1.
The adjacent step admits $16 w(x_{s-1})$.
All masks, actual good tests and the assigned
cover conditions belong to this identity.
The step includes the scalar, graph and contractions
with no bound on the occupied degree. In particular
a coupling fit based only on the quadratic truncation
would not give this map.

Here is the dependence on the input complex
parameters. Take the trial disks
$|\beta_j-c_j|<3r_j$ of trajectory §2, with
$r_j=x_j/(1+\log x_j)^{30}$ **in this paragraph**.
The estimates for their input and the holomorphic
solution at $|\delta|<r_0/8$ are those of trajectory
(4)–(6). The same parameter domains apply
at every step of the local marked integration.

1. Retain the real bond and Lie variables, including
   integration boundaries, tag laws and test sets
   fixed by $x_j$. Use the real positive covariance
   at $\operatorname{Re}\beta$ for absolute estimates.
   By [components §2](overlap_occupied_components_dec24.md)
   the complex cost on a marginal of $m$ real
   coordinates is at most $\exp(9m/(1+\log y)^{60})$
   for $y=x_{s+1}$. At total cover $n$ this is at
   most $\exp(C_L n/(1+\log y)^{52})$. Use the
   fixed spare cover on large $n$, and the factor
   tending to one at bounded $n$. In the latter
   case the covariance still has the same uniform
   Gaussian moments. The zero-fluctuation term
   in a single occurrence uses marginal mass one.
   The ratio estimates with frozen coordinates
   and differentiated densities are the same as
   in components §§2,4. Every seed pays (3)
   there with reduced fixed rate. A raw marked
   endpoint uses the original argument row and
   the same open and contraction estimates in
   absolute matrix sums. In particular the
   constants in [linear (1)](overlap_division_linear_dec24.md)
   are still fixed before $L,h$. Its leading
   linear stencil and reading are unchanged
   since the stationary column uses the fixed
   comparison units. Terms with the wave or
   background changes use their absolute bounds.
2. The link domains are the good **real** charts
   and the actual assigned exceptional branches.
   At regular entries take orders zero through
   six in the weighted left directions
   $\tau(x_j)(1+\operatorname{dist}(o,e))^2$
   about the root $o$. These bounds include
   complex multilinear extensions of each jet:
   at order $p\le6$ split each direction into
   its real and imaginary parts for a factor
   at most $2^p$. One may use real directions
   throughout the iteration and complexify the
   answer at any level. This factor is then
   incurred once. At assigned exceptional
   entries take the value on its stated branch.
   No estimate differentiates a moving flag
   or pastes holomorphic functions across the
   hard tests. The complex domains of the
   auxiliary matrix inversions and the wave
   are those of integrand §1 and [wave §2](overlap_occupied_wave_dec24.md).
   They are used inside their bounds at each
   level. A global holomorphic extension in
   gauge links of a smooth compact collar is
   neither used nor asserted.
3. With fixed tests all contractions and extractions
   are complex multilinear, using the continued
   rows of integrand §1 for removals. Use the
   nonnegative coefficient sums of connected
   (1)–(3) also on the complex domain. They
   only use the absolute estimates in items
   1 and 2. The single projection and inverse
   in [inverse (1)–(3)](overlap_division_inverse_dec24.md)
   use $\|L^w M_s-H_\tau\|\le1/4$,
   $3/4\le H_\tau\le5/4$, so the inverses
   are holomorphic there and
   $\|M_s^{-1}\|\le L^{w+1/100}$.
   The label radii and derivative norms are
   independent of the trial variables. Choose
   the square root for the conversion in
   inverse (6) positive at positive coupling.
   The order-three local Taylor subtraction
   is linear on each scalar entry at its fixed
   support. Hence degree projection, back
   substitution, and finite word integration
   all preserve holomorphy by locally uniform
   convergence of their majorants. This proves
   holomorphy of the compensated unnormalized
   marked integrals for the local arrays.
   Cauchy's formula costs $p!\,\eta^{-p}$
   for $p$ derivatives in a displacement disk
   of interior radius $\eta$, independent of
   depth. This argument does not assert a
   zero-free disk uniform in volume for the
   normalized integrals. The tests using the
   positive square, conditional probabilities
   or the six-run integer $P$ are on the real
   trajectory.

## 2. Accumulation in fixed physical units

Unmarked interactions are **updated** with
the full input. Their successive norms are
not a series of omitted contributions. The
coupling and wave are exact running coordinates.
For an interval of $m$ steps starting at $j$,
trajectory (8)–(9) keep every correction.
Their coupling residual costs at most
$C m/S_{x_j}$, its target sensitivity at most
$1/(399(1+\log x_j))$ by the summable majorant
in trajectory (5). Both wave products per
letter are bounded by $C L^{m/100}$, taking
the corresponding fixed exponent in trajectory
§4. There is no assertion that
$\sum_j 1/S_{x_j}$ or the absolute sum of the
wave logarithms converges. The extensive scalar
increments are extracted as in [tower (1)](overlap_division_tower_dec24.md).
They are never billed as local errors.

For example, even for the unmarked input
arrays a support reaching physical distance
$\Delta>0$ from its anchor or a point it hits
has cover at least $c\Delta L^{19s/20}$ by
tests (1). In unweighted cover sums the tail
on a fixed physical box costs at most
$$
     C_B L^{4s} e^{-c\Delta L^{19s/20}}
                          \le C_{B,\Delta} L^{-s}.                 \tag{1}
$$
For the first bound sum over anchors in the
box or use the exceptional hit there. To
include regular entries intersecting the box
with anchor outside, enlarge by the diameter
at each cover size and spend half the exponent
on the resulting polynomial as in scalar §3.
Use boundedness of the array norms and
$\sup_{u\ge1}u^6 e^{-c\Delta u}<\infty$ for
the last inequality. Thus the assigned masks
and rare branches still give a summable
long-support bound. At distances of order the
current lattice spacing keep the actual local
interaction.

For the current and ordinary color singlet
bilinear use the $24$ and $6$ orientations
of [insertions §2](overlap_division_insertions_dec24.md).
Choose the physical test space of [scalar §1](overlap_division_scalar_dec24.md)
on any fixed compact box, with its spin lifts,
and fixed total physical radius $r/8$ there.
Use the moving radii in [collision (1)](overlap_division_collision_dec24.md).
The physical factor for the bare current
is $a^{1/2}/g$ times inverse (6), or the
same reference reading at the observing
birth of [birth §3](overlap_division_birth_dec25.md).
No independent normalization is available
at intermediate steps. The single transport
$J_s$ starts from these data. The degree-two
increment $H_s$ of collision (9) starts with
the actual diagonal preimage. Here $H_s$ is
a local marked array, distinct from the
measured polynomial of forest. Its regenerated
coordinate has been removed in (4) of collision
and restored with the preimage in (6) there.
The scalar at each step is computed from this
**whole** input, including higher orders and
the degree-two preimage.

At any requested birth, iterating connected
(2) with $p_s\le P L^{s/100}$ gives the
following bounds in the norms of collision
and scalar. The last row uses the absolute
sum over physical positions.
$$
 \begin{array}{c|c}
  \text{part at }s &\text{bound}\\ \hline
       J_s & C r L^{-9s/100}\\
       H_s & C r^2 L^{-2s/25}\\
       [G_s]_{\ge3} & C r^2 L^{-s/25}\\
       W_s-W_s^{\rm loc} & C_B r^2 L^{-11s/25}
 \end{array}                                                       \tag{2}
$$
The sum from $s\ge j$ in each row or (1)
uses the same bound at $j$ divided by
$1-L^{-p}$ for its exponent $p$. Omitting
ancestors at distance at least $l$ in the
preimage coordinate costs the bound in
collision (8) with numerator $L^{-11l/100}$.
The counterterm at an individual birth uses
both profiles on the same site before summing
descendants. Under the scalar prescription
a branch without a common short lift uses
the unsubtracted estimate of scalar (4).
The proof of (2) for $G_s$ includes the
cover exponent two, its slot and derivative
norms, and every assignment in the packing.
The extra sources of [widths §1](overlap_division_widths_dec25.md)
use that note's (4) in their short range.
After delay its scalar bound is at most
$C_{B,R_g}L^{-N/3}$ by widths (3), and the
nonscalar bound at $s$ is at most
$C_{B,R_g}L^{-(4-\alpha)s-(29/10)(N-s)+N/15}$.
Longer measured products use (6) there.
In particular no derivative of order seven
is requested on the next input. This induction
keeps all orders on the same physical ball.
For the local absolute coefficient sums at
half the stated radii the degree tail from
$b$ gains $2^{-b}$.

## 3. What passes to another measured step

Use the actual measured hierarchy of
[the two steps (2)–(5)](overlap_full_activities_sources_dec24.md)
at **every** ternary width through $3^J\le d/(32a)$.
Use the nested elementary norms of joint (1),
the additional fixed-width tests in graphs §1,
and the physical marks of §2 above. In a
coefficient list include their real initialized
laws before projection. The following specifies
a continuation norm in terms of physical tests.

* At depth $k$ allow every ordered continuation
  at the current and later widths, within the
  remaining total budgets and fixed test
  classes. Use the sum of absolute integrated
  coefficients with their product radii, or
  their variations on any declared final
  physical graph measurable at the specified
  observation. Take the supremum over the
  continuations, including the empty one.
  Graphs at earlier widths can be retained as
  external data from their observation onward.
  For uniform estimates fix a common refining
  physical grid as in graphs §1. Its full field
  suffices by contraction under projection.
  Bounds at every fixed physical refinement
  have the constants indicated there.
* Form jointly specified insertion rules on
  the entire list. Restricting a list to fewer
  labels is setting the other variables to zero,
  including in the correction polynomials,
  since each correction uses exactly its own
  sublist. Old coefficients never change.
  Future rows of the actual chain use fresh
  noise only for their **new** steps. On
  extending the list, incident contacts and
  mixed counterterms are formed with the old
  rows before taking their coefficients.
  Thus the carried data include the row and
  support records. An evolving scalar expectation
  by itself would not specify the continuation.
* To pass one step restrict the allowed
  continuations to those using the new and
  later arguments, with the observations made
  on the old step already included. The kernel
  on the new variables integrates to one in
  the absence of further observations. Finite
  Fubini and the ordered change of variables
  in [actual blocking §§1–3](uv20_exact_blocking.md)
  therefore give exactly the same remaining
  readings. A fixed new list consumes its
  share of the radius budget. The sum with
  that list present is bounded by the previous
  supremum by composition of continuations.
  For the full coefficient sum on a union
  of lists use that very union as a test.
  In particular there is no product of
  single-step norm constants.
* To specify the unintegrated Grassmann
  representative introduce fresh independent
  coordinate sources $\eta$ at the current
  measured level, before smearing. Use the
  inverse Berezin transform of the **jointly
  corrected** source polynomial, including
  the removal of contacts incident on the
  $B_t$ letters of the current and pair
  insertions. At each finite cutoff joint (1)
  permits a nonzero multiple of every slot.
  Products of these new variables read all
  complementary coefficients with the Berezin
  sign. Multiplying an old marked density
  by raw fields without the new mixed
  subtraction would in general read different
  coefficients. On gauge links of unresolved
  widths the norm distinguishes precisely the
  readings of the indicated tests. Equivalently
  take the quotient by equality of all these
  readings when calling this a norm. Store
  the actual representative for reentry.
  This is not a bound on the sum of unscaled
  coordinate variations against arbitrary
  cutoff-dependent microscopic gauge functions.

In detail, let $P_k(\eta)$ denote this
polynomial measure on the retained links
for fixed earlier lists. For the next
measured coisometry $Q'$ at those links
and the next link map $\pi$, with fresh
coordinate vector $\eta'$ on its output,
$$
 P_{k+1}(\eta')=
      \exp\big({\eta'}^T C_{k+1}^{-1}\eta'/6\big)\,
           \pi_*\!\left[P_k({Q'}^T\eta'/\sqrt3)\right].
$$
Indeed the independent new noise has
covariance $-C_{k+1}^{-1}/3$ and the left
source exponent uses minus half the covariance.
Every previous noise and every contact with
an old slot is transmitted by the linear
part. In particular the removed cross
contact with the auxiliary $B_t$ row is
linear on the new source leg, so it obeys
the identical pullback. The $Q'$ inside
the image is evaluated before pushing.
If the fresh coordinate is also an observed
tag use the sum of that tag and the proxy
for the next step, keeping both variables
in the mixed products. This proves the stated
continuation rule on the full coefficient
measure for any later list.

Here is an explicit representative and its
bound. Use the marked occupied history at $t$
of Fourier (1), the ordered linear reading
$\mathcal A_t$, and all incident contacts
subtracted as in [combined (4)](overlap_division_combined_dec25.md).
The pullback of the new stencil has radius
$C_L a_t$ by birth §1. Its reference reading
is independent of the elementary and gauge
lists. Prepare the list of all elementary
columns on that same history. The original
fine ordinary contact, dual-dilated equations
and **shared** birth polynomial are joint (2).
For two noisy slots at widths $h,h'$ the
birth multiplier on the elementary columns is
$a(\min(h,h')-1)/2$. Thus the common fine
contact and noise on the measured coordinate
slots give exactly (5) of the two steps for
arbitrary $h,h'$. All statements are polynomial
before division by the integrated vacuum.
The local axial identity (4) there is unchanged
by taking this longer list: the consecutive
variations obey the same kernel relation,
and the extra variables enter by the ordered
product rule. Under the finite rotation apply
the doubled identity before changing sources,
restore the specified contacts and take the
requested coefficients. Each auxiliary
column is spin blind, all its contractions
preserve the charge rule and its real wave
commutes with the rotation. This retains
the original axial conversion also for the
composite readings. No exact finite-spacing
supersymmetry identity is being assumed.

For the nested rows alone, at every depth
carry the leading measure of [forest (4)](overlap_division_forest_dec25.md)
as $H_k\sigma_k$, where $\sigma_k$ is the
image of the invariant marked representative
for all additional current, pair and invariant
gauge labels. For $k\le l\le J$ one has
$$
       (H_k\sigma_k)_l=H_l\sigma_l,\qquad
       \int H_k\,d\sigma_k=H_J\,\sigma(1).                          \tag{3}
$$
Indeed apply forest (3) on the same unprojected
measure at both depths and compose the images.
The integrated reading follows from independence
of the fully averaged forest from all links.
In the presence of extra fine paths or earlier
graph observations keep instead the **joint**
image of the elementary leading polynomial
times the invariant representative and the
recorded observations. Its successive images
still compose. The common bound on the
continuation tests is graphs (1), which uses
(3) only after estimating the other paths
and keeping their surviving connectors on
the appropriate grid. This order permits
circuits on the endpoint graph.

The deviation from the elementary leading
polynomial before the last comparisons has
the stronger estimate of combined (5) in
the entire original gauge variation, also
for the extra monotone paths. After the
operators of birth (2) and the bounded gauge
exponential, every image of that error has
weighted variation at most $C a^\varepsilon$.
It includes all singular measures by tower §2.
Its sum over $k$ is at most
$C a^{\varepsilon/2}$ by forest (4).
For the other comparisons use graphs (1)
**once** on the entire experiment. The same
estimate applies inside the supremum over
the continuations just defined since its
proof is uniform over the full joint list.
The invariant measure in (3) need never be
bounded in microscopic variation by its
signed mass. In particular using (3) with an
extra multiplier depending on the fine links
would require a new argument.

## 4. Final bound and selection

Use the cutoff subsequence of target §2,
with increasing onsets at each retained
period as in profiles (1), combined (2),
matching §4 and Fourier (2). The finitely
many bounds from the fixed stencils can be
imposed before this choice. For enlarging
test classes use diagonal exhaustion by
integer boxes, radii, derivative bounds and
finite sets of fixed physical meshes.
The estimates hold at each sufficiently
late cutoff for each such class, including
all individual profiles in it. In taking
the subsequence require strictly increasing
$t=\lfloor(\log_L\log y)/8\rfloor$, possible
since $y=x+N\ell$. The physical observations
still use all prescribed finer widths at
each retained cutoff. This is a one-target
construction, with the period dependence
of trajectory (8).

For the continuation norm, including any
specified earlier lists within the budgets,
(2) and (3) and graphs (1) give
$$
 \begin{aligned}
 \|\text{joint readings}\|_{\rm cont}
       &\le C\sup_{\rm lists}\|F_N\|_{\rm phys}+\mathcal R_N,\\
 \sup_{\rm lists}\|F_N\|_{\rm phys}
       &\le \exp\{C_B r^2+(M+w_0+C K r)V_0\},\\
 \mathcal R_N
       &\le C\{ a^{\varepsilon/2}+L^{-N/12}
                         +y^{-6}+L^{-(t-1)/40}\}.                  \tag{4}
 \end{aligned}
$$
Here $F_N$ is the renormalized microscopic
current and pair restriction. The supremum
includes all permitted current and pair
continuations within the budgets. The middle
line is scalar (7). The leading multiplier
in graphs (1) has bounded norm by the orbit
estimate there. On half radii the degree
tail from $b$ gains $2^{-b}$ on the bound
at full radii. Taking distinct commuting
copies gives the power series by spectators
§2. For $N\ge n$ and $t\ge T\ge1$ on the
sequence the sum of the last line of (4)
is at most
$$
 C\left\{
 \frac{n_0^{-\varepsilon/2}L^{-n\varepsilon/2}}{1-L^{-\varepsilon/2}}
 +\frac{L^{-n/12}}{1-L^{-1/12}}
 +(x+n\ell)^{-6}+\frac{(x+n\ell)^{-5}}{5\ell}
 +\frac{L^{-(T-1)/40}}{1-L^{-1/40}}\right\}.                       \tag{5}
$$
For the third term use the decreasing
integral bound. The last term has one
charge per selected experiment, independently
of $J$. No summability of the leading
polynomials themselves was used.

Equations (1)–(5) give the local analytic
induction for arbitrary ultraviolet depth
and its measured continuation at fixed
physical units. The mixed prescription uses
the shrinking birth as stated. It does not
estimate the unsubtracted microscopic clover
multiplied by arbitrary functions at the
finest mesh. There is still a volume cost in
the middle line of (4). Removing it on the
actual thermal ensemble for the complete
renormalized measurements is required for
C14.2 and C18. Neither convergence of the
leading measurements nor a renormalized
Ward identity is implied by a bound on the
tails in (5).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
