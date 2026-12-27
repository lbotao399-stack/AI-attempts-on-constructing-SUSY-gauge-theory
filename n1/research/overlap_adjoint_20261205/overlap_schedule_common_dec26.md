# Continuation of the increasing orders on the selected physical trajectory

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§7–16 and 118–120 with the hypotheses
of the estimates below. We use the selected
four-axis antiperiodic trajectory with the
original periodic links, zero center background,
one adjoint Majorana and its exact local Ward
condition at bare mass zero.

* [Spin history §§1–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1–5](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Integration §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Ratio (1)–(13)](overlap_schedule_ratio_dec26.md)
  **da2614105c391e79be4e5a213805338f0ff91923**.
* [Fixed comparison §§1–5](overlap_order_common_dec26.md)
  **c52916b3d8e57018f014a0f874db2deba93bd059**.
* [Fixed integration §§1–6](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Fixed vacuum §3](overlap_order_vacuum_dec26.md)
  **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
* [Original trajectory §§1–2](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Original hierarchy §§1–4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Original target (1)–(3)](overlap_division_target_dec24.md)
  **6936a3f4221a396b3ca9ba879d862c113940fb99**.
* [Original inversion §§1–2](overlap_occupied_trajectory_dec24.md)
  **861e6c03a5bd8857304e336f339076d1115f7b58**.
* [Original reading (1)–(2)](overlap_occupied_readings_dec24.md)
  **a92a78a081cec9d934485e182e62f6b4763a7286**.
* [Reset (4)–(7)](overlap_occupied_reset_dec24.md)
  **24c9d1a2838b102f244d857bf10b0a29ab61f043**.
* [Spin repair §§1–3](overlap_spin_repair_dec25.md)
  **6bf8084a4db06129c35acf754e2be2dc60282466**.
* [Spin Gaussian §§1–6](overlap_spin_gaussian_dec25.md)
  **212e71e34a99046ca939b7b14b8947b2d1f4d4d5**.

## 1. Exact common spacings

Use superscripts $1,2$ to distinguish the
original prescription and the increasing
one of Integration, respectively. The original
fixed step ratio is $L_1$ in this section.
The terminal reference spacing there is $a_0^1$,
and the selected target is $x_*$. Its fixed
reference is $x^1$, with $\delta=x_*-x^1$.
The original selected periods are powers of
three in physical units. Its one sequence of
cutoff depths is shared by the periods, by
Original trajectory §1.

**Theorem.** We can choose a single schedule
of Integration with $J_s$ unbounded, a fixed
sufficiently large original level $s_1$ and
a subsequence of those original depths so
that
$$
    a_0^2=a_{s_1}^1,\qquad
    x^2=x_*+\frac3{\pi^2}\log(a_0^1/a_0^2),\qquad
    a_{N_2}^2=a_N^1,\qquad
    \beta^2_{N_2}=\beta_N^1 .                                     \tag{1}
$$
Here $N_2$ is the increasing-schedule depth
corresponding to the original $N$. For all
retained periods and depths the decreasing
integration from this common bare end exists
to level zero and satisfies
$$
       |\beta_0^2-x^2|<r_0^2/40,\qquad
       r_l^2=x_l^2/(1+\log x_l^2)^{30}.                            \tag{2}
$$
The superscript $2$ on $r_l^2$ is a scheme
index. On the retained periods beyond the
original onset at each period, with $V_0^2$
the terminal volume in sites of the second
scheme and $\mathcal Z$ the original vacuum,
$$
                         e^{-u_0^2}\mathcal Z\ge e^{-C V_0^2}.       \tag{3}
$$
Here $C$ is independent of period and depth.
The unmarked coupling at the reference in
(2) may depend on both regulators. The
physical fit remains exactly the original
one. The result permits additional finite
pre-ratio, fixed-ratio and delay requirements
at every index as in Integration §1.

**Subsequence.** Choose the new ratios at
index $j$ to be $L(j)=L_1^{k(j)}$ where
$k(j)$ is a positive integer dividing
$k(j+1)$. These choices are possible
successively since each pre-ratio list
is finite and independent of higher
ratios. Choose the remaining fixed-ratio
data and delays of Integration, Ratio and
§2 below. We will use the notation $L_l^2$
for the ratio $L(J_l)$ of the second
scheme from level $l$ to $l-1$.

Select an infinitely recurring residue
of the original depths modulo $k(J_0)$.
Take $s_1$ arbitrarily large in that
residue, with the lower bounds specified
below. Every new level $\sigma$ is
identified with an original level by
$$
      s(\sigma)=s_1+
       \sum_{\substack{1\le l\le \sigma\\\mathrm{steps}}}
                 k(J_l),\qquad a_\sigma^2=a_{s(\sigma)}^1 .         \tag{4}
$$
Suppose the previous plateau has ended
at an original level $b$, with infinitely
many retained depths congruent to $b$
modulo $k(j)$, using $s_1$ for the first
start. Select one of these depths strictly
above $b$ as a cutoff in this plateau.
Choose an infinitely recurring subresidue
modulo $k(j+1)$ among the remaining larger
depths. It is congruent to $b$ modulo
$k(j)$. End the plateau at an original
level in the subresidue, arbitrarily far
beyond the selected cutoff, by adding
enough whole steps of width $k(j)$.
Retain the larger depths in that subresidue
for the next stage. Induction selects one
cutoff per plateau with the last two
equalities in (1), the last by using the
original bare coupling. This also allows
the cutoffs to lie outside the weight ramp
and any final recovery segment.

Make each plateau long enough for all
recoveries and entrance thresholds. Also
require the reference $x_l^2$ immediately
before the next increase of $J$ to be at
least the cube of its value at the first
level of this plateau. This is possible
by extension. In particular there is no
bound on the next needed threshold in
terms of the present one. Every finite
plateau ends, and $N_2$ tends to infinity.

## 2. A change of side on a shortened history

Omit the superscript $2$ in this section.
Use $i\le l\le N_2$ as the working range
and $n_l$ for the smaller of two sides.
Require both sides at $i$ to be $32$ times
a power of three and $n_i\ge b_i^2$.
Keep the same trial lists, fixed data and
original Wilson coefficient $\mathsf b$
at the top. Anchor the centers on the
other side at the given $c_i$, and
continue them by their own increments.
Let $V_l,V'_l$ denote the actual volumes
in sites. If the original side has the
flow to $i$ and $|\beta_i-c_i|\le r_i/2$,
the other flow exists to $i$ and
$$
 \begin{split}
   |\beta_l-\beta'_l|&\le
                   \exp\{-(n_l/b_l)^{3/4}\},\\
   |u_i/V_i-u'_i/V'_i|&\le C .
 \end{split}                                                       \tag{5}
$$
The bound is independent of the choice
of the larger side. It is enough for the
centers on the given side to be those
of the full calculation. The same proof
works from $c_i=x_i$.

Here is the adaptation of Fixed comparison
§2. Let $T_l=n_l/b_l$. Lift all terms of
the smaller flow on a connected cover of
fewer than $\kappa_{J_l} T_l$ balls as in
that proof. The positive $\kappa_{J_l}$
can be fixed for both neighboring steps
after choosing the ratios, including their
read enlargements and the displacement
rules. Its reciprocal is included in
Integration (3). A cycle in a spanning
tree with one additional overlap edge
has length below $n_l$ for this choice.
Thus the lift and its anchor distances
are unambiguous, with the original spin
signs after change of frames. A smaller
competing cover lifts by the same argument.
For kernels given by their endpoints keep
their separate translates. Copy the lifted
labels to their translates on the larger
torus, extending other labels by zero.
This comparison uses the input norm at
one specified anchor or one specified hit.
All terms through the short cutoff at
$l$ are retained since
$\lceil L(J_l)^{1/3}\rceil<\kappa_{J_l}T_l$
after delay. The short scalar and spin
zeros are therefore preserved. Both
sides use the same $Q_l$ of Integration
(2), which divides both sides with odd
quotient. In particular the two finite
readings agree on a lifted short list
repeated with the original spin signs.

Define $D_l$ to be the maximum difference
of the two arrays after that lift in
input norms divided by $w_l$, and put
$H_l=D_l+|\beta'_l-\beta_l|$. Use $C'_j$
for current fixed-ratio constants and
$c'_j>0$ for rates with the delay of
Integration (3). For a step to $l$ take
$j=J_{l+1}$. At the bare end use $j=J_{N_2}$.
For the extracted scalar increments
write $v_l=(u_l-u_{l+1})/V_l$ and likewise
on the other box. The one-step bounds are
$$
 \begin{split}
 H_{N_2}&\le C'_j x_{N_2}^{C'_j}
            (e^{-c'_j T_{N_2}}+e^{-n_{N_2}^{3/4}}),\\
 H_l+|v_l-v'_l|
   &\le C'_j x_l^{C'_j}
         (H_{l+1}+e^{-c'_j T_l}+e^{-n_l^{3/4}}).                      \tag{6}
 \end{split}
$$
To verify all the losses in this estimate,
first compare at the same input coupling
and trial wave, lifting the smaller input.

* In the two connected expansions retain
  the full read lists, including each
  negative decision, exclusion, choice
  of forest and shared variable. For a
  contribution outside the common lift use
  the spare exponential on the old cover,
  lengths, slot count, window covers and
  seed assignments of Fixed integration
  §§2–4 as in Fixed comparison §2 item 1.
  The diameter in units of $b_l$ is at
  most a fixed-ratio constant times their
  total size by the step geometry of
  Integration §2. This gives $e^{-c'_j T_l}$
  before combining any collapsed labels.
  The deletion of a long computed input
  has the spare cover unit in Integration
  (5). At startup use the same reserves
  in the estimate of Fixed integration
  §2. The bare scalar per site is common.
* On a common support the joint laws of
  Spin repair, Fixed vacuum §3 and Spin
  Gaussian agree, including all crossing
  rows and held arguments. In detail a
  displacement-color chain on this support
  sees the same open segments and adjacency,
  since no complete winding cycle fits.
  The truncated gauge rows have their
  whole windows before composition and
  the two copies of each marked coordinate
  of the marginal use one variable. The
  active restrictions of the covariance
  and mean are therefore identical up to
  the input kernel errors dealt with next.
  The gauge laws and spin signs have no
  dependence on a coarser omitted period.
  No derivative of a decision is used.
* The untruncated Wilson rows have the
  periodic lift comparison of Fixed
  comparison §2 item 3, using the inverse
  slice gap on this step. The stationary
  fermionic rows differ by at most
  $\exp(-n_l^{3/4})$ by Stationary history
  §3. Keep that separate exponential
  in (6) also when the side tends to
  infinity at fixed $l$. Each insertion
  of a changed row is bounded by a single
  telescoping difference on the smooth
  factors of that calculation. The
  convergent inverse and logarithm series
  admit a smaller rate for the number of
  possible changed factors. The generator
  series have factorial denominators.
  Raising one distinguished factor to
  the available convergence threshold
  and undoing it costs only fixed powers
  of $x_l$, by Integration (4). All
  decisions are retained on the original
  arguments. The complete matched tails
  between the same length cut and the
  torus scale are included on both sides.
* For the fitted wave the difference of
  the two contraction maps is bounded
  by this same cost, using the average
  on the common modes. Changing to the
  respective fixed points costs a factor
  at most $1/(1-3/16)$. The short shifts
  and gauge test use Integration §3,
  with cost at most a fixed-ratio power
  of $x_l$ including $t_l^{-2}$, the
  support enlargements and the unit
  response. For Reset (7) the counts
  per site are identical, and on the
  flat repeated tree use the contour
  logarithm of the gapped slice precision
  and of the flat Gram matrix as in
  Fixed comparison §2. Their diagonals
  have the lift estimate by cutting at
  a fixed fraction of the side and
  comparing the two resolvents.
* Finally vary the input on the larger
  box from the lifted one to its actual
  value. The arrays lie inside the
  $16 w_l$ ball since $w_{l+1}\le w_l$.
  The short zeros are linear and the
  larger disk of the coupling has a
  margin at least $r_{l+1}$ on this
  comparison by the induction below.
  The Cauchy bound of Integration §§3–4
  on this line and the scalar bound of
  (5) there cost at most $C'_j x_l^{C'_j}$
  after division by $w_l$. All comparisons
  use the actual $h_l$ on each level.

To close the induction, the centers differ by at most
$\sum_{l\ge i}\exp(-n_l^{3/4})$ over
the levels of the shortened calculation
by Stationary history (1) and its third
assertion. They lie strictly within the
real and imaginary allowances of Integration
for the relevant comparisons with the same
trial margins as there.

Indeed by Integration (3) and $T_l\ge b_l$
one may impose
$$
 \begin{split}
 \log(C'_j x_l^{C'_j})&\le T_l^{3/4}/4,\qquad
 \min(c'_jT_l,n_l^{3/4})\ge 3T_l^{3/4},\\
 T_{l+1}&\ge(L_{l+1}/2)T_l,\qquad
               T_{l+1}^{3/4}\ge3T_l^{3/4}.
 \end{split}                                                       \tag{7}
$$
The first left side grows at most as
$C\log x_l(1+\log\log x_l)^{1/10}$,
whereas $T_l^{3/4}\ge(\log x_l)^{3/2}$.
The first ratio in the minimum gains
$T_l^{1/4}$ against the reduced rate.
The last line uses $b_{l+1}\le2b_l$
and the lower ratio bound. Thus (6)
gives $H_l+|v_l-v'_l|\le e^{-T_l^{3/4}}$
by backward induction with its first
line at the top. For the band check on
the known box use Integration (9),
$$
    |\beta_l-c_l|\le r_i/2+(r_l-r_i)/4\le r_l/2.
$$
At the bare end the couplings agree and
the center difference is small. Each
new step requires the band only at the
input. The bound just proved and the
center error then put its output on the
second box within radius $r_l$ before
the next step. This justifies the disk
use in (6) in either order of box sizes.

For the scalar use $V_l/V_i=M_{i,l}^4$
on both boxes. By (7),
$T_l\ge T_i M_{i,l}^{1/2}$, so
$$
 \sum_{\substack{i\le l<N_2\\\mathrm{levels}}}
                M_{i,l}^{4} e^{-T_l^{3/4}}\le C .
$$
For instance bound the exponential by a
constant times $(T_l^{3/4})^{-16}$,
leaving $M_{i,l}^{-2}$. The common bare
constant cancels per site. This proves (5).

## 3. Comparing the two flows

Return to the notation of (1)–(4).
Use the original centers, reference
parameters, radii and $d_l^1=C/S_l^1$
of Fixed comparison (1). For the second
calculation start the centers at $x^2$
and use Integration (8)–(9). At matched
levels put $s=s(\sigma)$ and let $X=x^2_\sigma$
in this section. For sufficiently large
$s_1$ we have uniformly
$$
 \begin{split}
 |c_s^1+\delta-c_\sigma^2|&\le C (1+\log X)^{1/100},\\
 r_s^1&\le(5/4) r_\sigma^2,\qquad
 C^{-1}\le S_s^1/S_\sigma^2\le C,\qquad
 C^{-1}\le b_s^1/b_\sigma^2\le C .
 \end{split}                                                       \tag{8}
$$
The first assertion follows by adding
the two center estimates of Fixed
comparison (1) and Stationary history
(1) with the common spacing ratios of
(4). For the others, $x^1_s$ and $X$
have the same slope $11/(3\pi^2)$ on
the logarithm of $a_0^2/a_\sigma^2$.
On the interval from $a_0^1$ to $a_0^2$
the slopes are $11/(3\pi^2)$ and
$3/\pi^2$ respectively. Thus
$1\le x_s^1/X\le 11/9+C/X$ for large
$s_1$. For the radii use $11/9<5/4$.
The logarithms of the $S$ values then
differ by at most $C\log\log X/\log X$.

Choose $s_1$ in the residue of §1 to
meet the initial delay, and large enough
for all originally required thresholds
at $s_1$ and further lower bounds below.
Require also
$$
       \sum_{\substack{0\le l<s_1\\\mathrm{levels}}}
                  d_l^1\le r_{s_1}^1/100 .                         \tag{9}
$$
This follows by splitting at
$x_l^1=\sqrt{x_{s_1}^1}$ as in Fixed
comparison (7). Below the split there
are at most $C\sqrt{x_{s_1}^1}$ terms
of bounded size. Above it each term is
bounded by $C/S_{\sqrt{x_{s_1}^1}}$
where $S_y=\exp((\log\log y)^2)$.

At any matched levels choose the **same**
intermediate box on the two lattices.
Its side there is the least $32$ times
a power of three at least
$$
                    B_0\max((b_s^1)^2,(b_\sigma^2)^2).
$$
Here $B_0\ge1$ is fixed for the original
side estimate of Fixed comparison §2.
It is above the original mesh size for
large $s_1$, and (8) gives a fixed upper
factor $B$ for both calculations. Use
this $B$ in Ratio (1). These choices
precede the final lower bound on $s_1$.
The physical side in sites even on the
smallest retained period grows at least
as a fixed multiple of $L_1^s$, hence
dominates this choice at all matched
levels. The steps above $s,\sigma$
give identical bare spacing and side
in sites. The original $\mathsf b$
is kept on the intermediate box.

**Location of the comparison.** Let
$\sigma$ be the smallest level to which
the second flow on the physical period
exists within the half radii. At its
bare end this holds by (1), (8) and
Original inversion (4)–(5), since
$$
       |\beta_s^1-c_s^1-\delta|
             \le (r_s^1-r_0^1)/4.                                  \tag{10}
$$
Likewise the whole first flow is inside
its half radii. Write
$H=\lceil X(\log X)^{20}\rceil$.
For $\sigma\le l\le\sigma+3H$ on the
continued schedule one has
$$
 X\le x_l^2\le X(\log X)^{21},\qquad
 0\le s(l)-s(\sigma)\le C X(\log X)^{21}.                           \tag{11}
$$
In fact until a first crossing of the
upper threshold, each increment is at
most $C(1+\log\log(X(\log X)^{21}))^{1/10}$
by Integration (3) imposed also at the
coarser end. Even $3H$ such increments
cannot cross it. The second inequality
then follows directly from the logarithm
in (4). On this interval at most one
index increase can occur, since a whole
intervening plateau would require an
increase to at least $X^3$ by §1.

If $N_2\ge \sigma+3H$, use one of
$q=\sigma+H,\sigma+2H$ whose window (1)
of Ratio is contained in a plateau.
Indeed these windows are disjoint and
interior by (11), so at most one is
excluded. The lower margin in Ratio
holds. At the matched original level
$\bar q=s(q)$ we have $\bar q-s\ge H$
and $N-\bar q\ge H$. These give
$$
       s+x_s^1(\log x_s^1)^{18}
             \le\bar q\le N-3\log x_{\bar q}^1
$$
by (8),(11). Use (5) and Fixed comparison
(2) to change to the intermediate box
at $\sigma,s$ respectively. Its bare
ratio is identical with radius
$\mathsf r=a_q^2/a_{N_2}^2=a_{\bar q}^1/a_N^1$.
Apply Ratio (2) and Fixed comparison (5).
In the latter use the exact regular
pair contraction specified in Ratio §5.
For the original four-box band the
subtracted projection has its analytic
strip by the same fixed-order pole
bounds, so the error estimate there is
unchanged. The positive running couplings,
the two-sided comparability in (8) and
the nonzero denominators give, after
returning to the physical period,
$$
        |\beta_q^2-\beta_{\bar q}^1|
              \le C\big(1+x_q^2 (S_q^2)^{-1/2}\big).               \tag{12}
$$
This follows by dividing the two relative
estimates, taking the positive square
root and using the band upper bound for
$\beta_{\bar q}^1$. The return errors
are bounded by a constant by (5) and
Fixed comparison (2).

If $N_2<\sigma+3H$, take $q=N_2$
and $\bar q=N$. The left side of (12)
is then zero. This case does not require
a plateau window or a small-distance
measurement.

**Continuation past a putative stop.**
By (8) at $q$ and (12), propagating
back over the two intervals gives
$$
 \left|(\beta_\sigma^2-c_\sigma^2)-
                  (\beta_s^1-c_s^1-\delta)\right|
 \le C\left\{(1+\log X)^{1/100}
                  +X(\log X)^{21} (S_\sigma^2)^{-1/2}\right\}.
                                                                    \tag{13}
$$
Indeed the changes of each deviation are
the $\Delta_l$ of its scheme. On the
second interval their sum in modulus
is bounded by
$C H(1+\log X)^{1/100}/S_\sigma^2$
by (11) and Integration (8). The first
interval has bound $C X(\log X)^{21}/S_s^1$.
This also proves (13) in the bare case.

Since $(1+\log X)^{51}(S_\sigma^2)^{-1/2}$
tends to zero as $X$ increases, take $s_1$
large enough that (13) is at most
$r_\sigma^2/100$ uniformly. Together with
(8),(10) this yields
$$
 |\beta_\sigma^2-c_\sigma^2|
      \le(5/16+1/100) r_\sigma^2<r_\sigma^2/3 .
$$
If $\sigma>0$, perform the next integration
on this input. By the adjacent reference
bound $r_\sigma^2/r_{\sigma-1}^2\le11/10$
from Integration §1 and its (9), the new
deviation divided by $r_{\sigma-1}^2$ is
bounded by
$$
                   11/30+1/40=47/120<1/2 .
$$
This contradicts minimality. Thus $\sigma=0$,
and (9) in place of (10) gives
$5/400+1/100<1/40$ for the relative
terminal deviation, proving (2). The
actual list of couplings is the unique
fit of Integration (10) with that terminal
value. The collar shift and bare mass
are unchanged. There is no second selection
of a physical Ward determinant.

## 4. Returning the scalar to the physical period

Use the intermediate box at $s_1,0$.
It has fixed side, independent of the
bare depth. On this box both descriptions
have exactly the same $\mathcal Z$.
The first inequalities of Ratio (2)
and Fixed comparison (5) give
$$
               |u_{s_1}^1-u_0^2|\le C V_0^2
$$
on this box. The vacuum estimates alone
are needed here. Use (5) and Fixed
comparison (2) in per-site units to
return to the physical period. The
two matched volumes are equal there
also, so this bound persists with a
larger fixed $C$. On the period
subsequence and beyond the onset for
each period, Original target (2)–(3)
with Original hierarchy §3 gives
$e^{-u_{s_1}^1}\mathcal Z\ge e^{-C V_0^2}$.
Consequently
$$
 e^{-u_0^2}\mathcal Z=
       e^{u_{s_1}^1-u_0^2}\,e^{-u_{s_1}^1}\mathcal Z
                     \ge e^{-C' V_0^2},
$$
which proves (3). At any further fixed
level use the finitely many increments
of Integration (5), with each site count
divided by the site count at that level.
This gives a positive exponential lower
bound there with a constant allowed to
depend on that level.

All comparisons used the physical plus
pairing and unchanged bare words.
Equality at the common bare mesh includes
the original source polynomial, with
zero-mode saturation on every admitted
rank. Any existing limit on the original
sequence persists along this subsequence.
The proof does not identify the limits
of two different renormalized insertions
merely because their bare measures agree.
A joint choice of columns and of the
coincident subtractions is needed to
construct the higher hierarchy.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
