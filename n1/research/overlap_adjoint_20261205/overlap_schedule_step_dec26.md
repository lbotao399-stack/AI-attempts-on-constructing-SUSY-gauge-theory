# A single sequence of admissible gauge and Majorana integrations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§7–16 in particular §§7.3, 10.2, 10.4, 12.2,
15.1 and 16.1, §48 and §§118–120. Retain the hypotheses
of the cited estimates. We specify the changes at the
joints of the schedule.

* [Spin history §§1–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1–5](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Integration §§1–6](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Normalization §§1–4](overlap_order_normalization_dec26.md)
  **6b5b14e9c0e6589d5c0e25181db3a5b9460f3299**.
* [Kernels §§2–5](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Marks §§1–6](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Integrand §§1–3](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Repair §§1–3](overlap_occupied_repair_dec24.md)
  **675aca93ccc4f06c717cfcd21657901feff34368**.
* [Signed instructions §§1–2](overlap_spin_repair_dec25.md)
  **6bf8084a4db06129c35acf754e2be2dc60282466**.
* [Spin Gaussian §§1–6](overlap_spin_gaussian_dec25.md)
  **212e71e34a99046ca939b7b14b8947b2d1f4d4d5**.
* [Wave §§1–3](overlap_occupied_wave_dec24.md)
  **98e52052436fd601bd05b5449c38bdfced0c89c0**.
* [Reset §§1–4](overlap_occupied_reset_dec24.md)
  **24c9d1a2838b102f244d857bf10b0a29ab61f043**.
* [Trajectory (1)–(6)](overlap_occupied_trajectory_dec24.md)
  **861e6c03a5bd8857304e336f339076d1115f7b58**.
* [Hierarchy §§1–4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Ward §§1, 4](overlap_antiperiodic_ward_dec25.md)
  **6ef50c5fd45efc5c925354a156d48a4df93dede7**.

## 1. A common list of parameters

Take the history and the physical theory of Spin
history §1. Keep the complete source polynomial,
the signs in all four directions and the original
smooth collar. A step $s+1\to s$ has index
$j=J_{s+1}$, ratio $L=L_{s+1}=L(j)$, $m_{s+1}=j-1$
fermion averages, $j$ gauge averages and
$J_s=j$ or $j-1$. As in Stationary history let
$x_s=x+(11/(3\pi^2))\log M_{0,s}$,
$b_s=\lceil(\log x_s)^2\rceil$,
$S_s=\exp((\log\log x_s)^2)$ and $n_s$ be the
side in sites. The level parameters for the
regular direction and slot norms of Integration
§1 are
$$
 D_s=J_s,\qquad R_s=J_s+1,\qquad P_s=J_s-2,\qquad
 t_s=x_s^{-1/2} S_s,\qquad w_s=x_{s+1}^{-1/2}t_s .
$$
At the last level the next reference scale
in this definition is that of the continued
schedule, without another integration. The
exceptional norm is the hit norm in value,
including its slot weight. The incoming cover
exponent for the unmarked norm can be one.
Use the stronger outputs below for the
comparisons. Choose all additional finite
orders of cover reserves, stencils and tests
as in November §48 before choosing the
ratios. At a change of index the step has
the incoming estimates and must return the
orders needed on the coarser side.

Use $h_s$ for the positive slot weight at
level $s$. This is the weight denoted by $h$
in Integration, with physical stencils as
in Marks §2. Choose it after the ratios and
the stationary rate choices. It can be taken
to satisfy
$$
                 1\le h_{s+1}/h_s\le2                              \tag{1}
$$
and every lower bound on $h_{s+1}$ in
Integration §4 and Marks §§2–4, with
$D=j$ there. Indeed take nondecreasing
numbers $h(j)$ above these finite thresholds
for each $j$, including the contraction
sum bound $b_L/h(j)^2\le L^{-j-3}$ with
the constants there. Use $h(j)$ on the
plateau of index $j$ except on a final
finite segment where it is raised by factors
at most two to $h(j+1)$. Take the plateau
longer than that segment plus its required
initial stretch. The weight used at a level
is thus fixed even when the cutoff ends
inside this segment. It has only finitely
many possible values at each index.
A change of this norm never inserts a
wave multiplier.

For level $s$ use the two physical mesh
frequencies of Normalization §2 with
$$
 Q_s=32\cdot3^{k(J_s)},\qquad
 q_{f,s}=\pi/Q_s,\quad q_{g,s}=2\pi/Q_s,\qquad
                       2\pi/Q_s\le e^{-L(J_s)}.                    \tag{2}
$$
Choose the positive integer $k(J_s)$
nondecreasing at the fixed index choices.
We use sides $32$ times a power of three,
$n_s\ge Q_s$ on every employed level.
Thus $n_s/Q_s$ is odd. The two diagonal
spin waves $\pm q_{f,s}(1,1,1,1)$ and
the two axial gauge waves $\pm q_{g,s}e_0$
exist simultaneously, with $e_0$ the
time coordinate vector. This changes a
reading of the auxiliary density on some
levels. The physical mass condition is the
original local Ward condition. No temporal
slice condition is imposed.

We record explicitly the scope of the
choice of delays. At index $j$ use the
finite constants of Stationary history,
including recovery, the choices in (1)–(2)
and the fixed-ratio requirements of the
present step. They and reciprocals of
positive rates and margins can all be
bounded by
$$
          (1+\log\log x_s)^{1/10}                                   \tag{3}
$$
after increasing the entrance thresholds.
This bound is for any prescribed finite
list of constants and powers fixed before
delay, including the ratios themselves.
It can be imposed at the coarser end of
the first step of the new plateau. More
finite lists of this type may be added
before placing the plateaus. In particular
require every $B_j b_s$ side condition of
Stationary history and of Integration to
fit below $b_s^2$, and $Q_s\le b_s$. The
shorter sides $n_s\ge b_s^2$ then satisfy
all tests. The torus with the original
physical period will be larger still.

In estimates below $C_j$ is fixed before
$L$ with the permitted neighboring data,
and $C'_j$ can use these fixed ratios,
weights, widths and finite recovery bounds.
A scale polynomial $p_s$ denotes a bound
$C'_j(1+b_{s+1}+S_{s+1})^{C'_j}$, as in
Integration §1. By (3), after delay,
$$
 \log p_s\le(1+\log\log x_s)^3,\quad
 C'_j(1+b_{s+1})^{C'_j}\le S_s^{1/10},
 \qquad p_s x_s^{-\epsilon}\le x_s^{-\epsilon/2}                   \tag{4}
$$
for each of the finitely many prescribed
$\epsilon>0$ at this index. Indeed the
first two logarithms on the left have
bounds by a constant times
$(1+\log\log x_s)^{21/10}$ and
$(1+\log\log x_s)^{11/10}$ respectively.
Here $x_{s+1}-x_s=(11/(3\pi^2))\log L$,
so $x_{s+1}/x_s$ can be made as close to
one as required. These inequalities are
available for each fixed product of the
specified polynomials. They do not apply
to a product over an unbounded interval.

## 2. Transfer with the actual two levels

**Proposition.** With the choices in §1, for
admissible trials in the larger disks of §4,
the exact recursion of Normalization (8) has
the following form, with $u_s$ the total scalar
of Reset (7), $z_s$ the wave before the output
projection, $E_s$ the regular and $K_s$ the
exceptional correction,
$$
 \begin{aligned}
 \beta_s&=\beta_{s+1}+u_{g,s}+u_{f,s}-\Delta_s,
      &|\Delta_s|&\le d_s=(\log x_s)^{1/100}/S_s,\\
 \|E_s\|+\|K_s\|&\le w_s/1000,
      & h_{s+1}^2|z_s|&\le C_j w_s/L,\\
 W^\chi_{q_{f,s}}(E_s)&=0,\qquad G_{q_{g,s}}(E_s)=0,
      & |u_s-u_{s+1}|&\le C'_j(1+\log x_{s+1}) n_s^4 .
 \end{aligned}                                                       \tag{5}
$$
The first equality is the equation for a true
trajectory. On a trial, its right side is the
new coupling, and the difference from the trial
output is retained separately. The norms in
(5) allow the prescribed finite output cover
reserves, in particular exponent two. All short
zeros hold with the cutoff **for the next step**,
the least integer $m$ with $m^3\ge L(J_s)$.
These statements include the top startup at
any position of the schedule. The input size
range at a step contains the balls of radii
$16w_s$ of Integration §1 in the level $s+1$
norms with the short zeros. The estimates of
the step refer to inputs in these balls, with
the separate top initialization.

**Domains and flat data.** Use the actual
column at this step with its adjusted wave
and positive scalar as in Integrand (1).
There is one reference and one set of repair
instructions at each shared level. Take its
independent cap to meet the requirements of
both adjacent steps in Spin history §4 and
Stationary history §2. The fine clipping in
the column is in the tree gauge of the raw
fine field as in Integrand §1. The constant
widths of the two inspection neighborhoods
fit their balls after delay. On good arguments
the clipping agrees with the identity by
Repair (3). Nothing replaces an actual
physical link in the bare measure. Changes
of reference and slot occupation on all
other arguments are exactly the ordered
changes of Integration §2 with the joint law
of Signed instructions §1. The smooth
auxiliary extension on broken lists uses
the square error and the full lifts of
Integrand §2 with Spin history (5)–(7).
Its derivative bounds come from the two
individual strips and the graph cap, which
are present at both levels. This includes
links read repeatedly at a joint. The
mandatory seed for a difference is in the
fixed inspection neighborhood of this step.

Use the cover exponent and both domain orders
of the outgoing index on the step, increasing
the working cover reserve before each loss.
Incoming derivatives and slots control these
same orders by $R_{s+1}\ge R_s$ and
$P_{s+1}\ge P_s$. The step has the additional
moments for Fields (7) of Spin history §3
through order $D_s-2$, and enough derivatives
through $R_s+2$ on the new kernels. Use
$h=h_{s+1}$ in the estimates at **both**
ends of the step. At the end one may decrease
the slot weight to $h_s$ without changing a
coefficient. Thus the contraction cost
$b_L/h^2$ of Integration §4 is at most
$L^{-j-3}$ while no open slot incurs an
increase of weight. The physical continuum
coordinate used at a source reading will
require a separate change of units.

**Integrated errors.** Apply the two connected
expansions of Integration §§2–4 to this one
step. We give the dependencies where changing
the step could affect those estimates.

* The Wilson source-free inequalities use the
  incoming and outgoing indices of November
  §§7.3, 10–15. Both transitions are allowed
  by §16.1. The quadratic and classical path
  widths and the loop bound are those of
  Stationary history §2. For a lifted read set
  of old cover $n$, total attached kernel length
  $l$ and $d$ slots, the cover cost uses
  $C_j n/L+C_j l/b_s+C_j(1+d)$ of Integration
  (5), with the actual step geometry. The
  neighboring cut radii have ratio at most
  two. The leading coefficient on $n$ can
  thus be paid before choosing $h$, and the
  length loss after choosing the smaller
  positive rates by (3). Each of the open
  factors has weighted sum $C_j L^{-3/2}$
  and weighted reverse sum $C_j L^{5/2}$.
  The occupation changes and contracted pairs
  are counted on the full signed coordinates.
  With temporary weight $\sqrt{b_L}/h$ the
  two costs on a contraction together are
  $2\sqrt{b_L}/h$. The unused slot gain pays
  the constants on $d$. The resulting estimate
  is the same even if the fixed cap at one end
  was decreased to accommodate the neighboring
  step.
* At fixed cut lengths and choices the two
  integrated moments use the genuine marginal
  of Spin Gaussian §§2–4 on the union of read
  rows, including crossing rows. The link
  derivatives on regular terms are bounded
  as in Integration (3)–(4). Powers from
  lifting the anchors and from differentiated
  kernels are bounded at $(P_s,R_s)$ by the
  original fixed powers on this step. The
  unscaled Gaussian moments and their local
  derivatives can cost fixed powers of
  $1+b_{s+1}$. The factors $S_{s+1}$ in the
  weak link units are kept in the additional
  small orders. Held hard arguments still use
  value estimates. The joint comparison has
  the same bounds for all choices, including
  the ordering on shared labels. Thus the
  exceptional contribution is at most
  $C'_j\exp(-c'_j S_{s+1}^2)$ as in Integration
  §1, the nonprincipal cost with a distinguished
  regular input of size $\eta$ is at most
  $p_s x_{s+1}^{-1/2}\eta$, and the remainder
  of the two local cumulants with no old term
  is at most $p_s x_{s+1}^{-3/2}$.
* For the inherited single term the short
  cutoff on the input is exactly
  $\lceil L^{1/3}\rceil$. The scalar argument
  of Integration §5 needs the zero constant
  and affine Hessian there and uses at most
  six incoming derivatives through the first
  four output derivatives. Higher output
  derivatives use the actual arguments.
  For an open pair the summed projected
  zeros at the **incoming** projection of
  Spin history kill the constant and linear
  terms. The Taylor estimate of Integration
  (9)–(12) uses the second differences of
  the actual two ends, available by (7) there
  in Spin history. For displacement $r\le L$
  it costs $C_j r^2/L$, and for $r>L$ the
  bound
  $C_j L^{-1}(1+r)^{P_s}$ follows from
  $P_s\ge2$. No moment of order $P_s+1$
  is used. The residual weak factors cost
  $C'_j(1+b_{s+1})^{C'_j}(t_{s+1}+S_{s+1}^{-1})$
  or the tail gains of Integration §5. By
  (3)–(4) they can be put below $L^{-j-2}$,
  as can $C'_j e^{-c'_j b_s}$ after the
  fixed polynomial losses. This leaves the
  inherited coefficient $C_j/L$ in anchored
  norm, including the $L^4$ preimages.

**New terms without the old correction.** Put
$y=x_{s+1}$, $g=y^{-1/2}$. We need the sharper
estimate
$$
              C'_j g^2(1+b_{s+1})^{C'_j}+p_s g^3                  \tag{6}
$$
at $z=0$ in regular norm. The first power of
$g^2$ cannot carry a power of $S_{s+1}$ here.
For the gauge terms use (14.10), (15.2)–(15.6)
with the orders on the two sides as in §16.1.
The iteration of the loop row of Stationary
history §2 gives a fixed bound also at the end
of a plateau. For the terms with the occupied
action take the two cumulants of Normalization
(2). With $W_1,W_2$ the first two link terms
of the occupied difference and $R_3$ the
classical cubic in the positive action, these
are
$$
  \mathbb E(W_1+W_2)-\beta\operatorname{Cov}(W_1,R_3)
                         +\tfrac12\operatorname{Cov}(W_1,W_1).
$$
Here $\beta=\beta_{s+1}$. In applying the
identity at a step joining different orders
the flat graph at the output is precisely that
obtained by multiplying the incoming filter by
the last $j-1$ factors of this block and summing
aliases. This is Spin history (1)–(2), so both
the zeroth graph and the stationary comparison
are on the required band. The column entering
the scalar is the same column used in the two
link terms.

In the unprofiled moments at power $\beta^r$
retain degrees through $2+2r$ for
$r=-1,0,1$. Profile removal costs at most
$$
     g^{-C'_j}p_s
       \exp\{-c'_j S_{s+1}^2/(1+b_{s+1})^{C'_j}\}
$$
on these bounded covers. Here and below $c'_j$
is a positive constant fixed before the delay.
The common chart remainder at each such power
costs at most
$C'_j(1+b_{s+1})^{C'_j} y^r t_s^{3+2r}$.
These two costs are bounded by $p_s g^3$,
by (3)–(4) and the counting in Normalization
(3). For $r=-1$ the retained coefficient uses
only flat rows and their unscaled covariance,
with inverse paths differentiated on the
regular chart. Every positive derivative of a
path retains at least one $t_s$. Hence its
cost is the first summand of (6). For the
other retained terms the ideal linear and
quadratic coefficients give exactly the
prescribed rooted graph and scalar. Indeed
in the covariance with $R_3$ the differentiation
of the cubic gives the correction from the
quadratic mean to the stationary solution
as in Normalization §1. The paired color
tadpole vanishes, and the disconnected
degree-four term cancels. Both are identities
at the current step. In restoring the full
lifts the error, including winding and
finite support truncation, is at most
$$
 C'_j(1+b_{s+1})^{C'_j}
    \big(e^{-c'_j b_s}+e^{-c'_j n_s}\big)
$$
in ordinary coefficients. Use the smaller
positive current rates of Stationary history.
For tag covariance subtract the tag-independent
ideal rooted value, then sum only over second
roots with intersecting read neighborhoods
as in Normalization §1. This costs another
fixed power of $1+b_{s+1}$. The last bound
times any required fixed power of $y$ is
below $g^3$ after delay, since
$c'_j b_s/\log y$ can be made larger than
all those powers. This establishes (6).

At the top set $\beta_{\rm bare}=\beta_N-2\kappa$
with $\kappa$ the collar slope. The preliminary
regular size divided by $w_N$ is bounded by
$$
 C'_j(1+b_N)^{C'_j}\sqrt{x_{N+1}/x_N}
 \left\{x_N^{-1/2} S_N^4+
      x_N^{1/2} S_N^2 e^{-c'_j b_N}
                      +x_N^{-1} S_N^3\right\}.
$$
This is Integration (1) with $j=J_N$ for
the top step. There is no displacement at
the bare initialization. The price on
$m'$ flagged sites contains the factor
$\exp((-3S_N^2/64+96\kappa)m')$ there.
The collar remainder has zero Hessian.
Thus the top regular and exceptional terms
with the initial short zeros fit the balls
of radius $w_N$ even when $N$ is a transition.
The function $v^{-1/2}\exp((\log\log v)^2)$
decreases for large $v$ since its logarithmic
derivative times $v$ is
$-1/2+2\log\log v/\log v$. In particular
$w_{s+1}\le w_s$. These bounds give the
required startup at level $N-1$.

## 3. The output readings and the next short cutoff

Fix the cover exponents, including the finite
losses of Normalization §§2–3, for **both**
possible incoming indices at each output index.
Write $A$ for such a reserved exponent, and put
$h=h_{s+1}$, $m=\lceil L(J_s)^{1/3}\rceil$.
Require $A m\le L(J_s)$ by the pre-ratio
choice. This uses the two neighboring lists
of orders. In particular an arbitrarily large
incoming ratio at a joint does not increase
$m$. The unit ball cover number refers throughout
to the outgoing $b_s$. Any enlargement up to
$m$ is possible since after delay $10^3 m b_s\le b_s^2$.
Use enlarged read supports and keep the signed
differences of indicators.

Let $F(z)$ be the regular output before
subtractions. By §2 and
$g^2/w_s=\sqrt{x_s/y}/S_s$,
$$
           \|F(0)\|_A\le C_j w_s/L .
$$
Take $\mathcal D$ to be Wave (3) on the
**output** band $P$ of Spin history with the
signed paths and both centered lift choices.
Its flat symbol is $-(1-P(p))P_+P(p)$.
The derivative at $p=0$ is $-T_\mu$, with
$T_\mu=(\mathrm i/2)P_+\gamma_\mu P_-$
as in Normalization §2. These facts and the
pre-ratio strip in Spin history give
$$
 \begin{split}
   \|\mathcal D\|_A&\le C_j h^2,\qquad
   |1+W^\chi_{q_{f,s}}(\mathcal D)|\le C_j q_{f,s},\\
   |W^\chi_{q_{f,s}}(F)|&\le C_w h^{-2}\|F\|_A,\\
   \|F(z)-F(0)-z\mathcal D\|_A&\le p_s g |z|,\qquad |z|\le g .
 \end{split}                                                       \tag{7}
$$
Here $C_w$ belongs to the pre-ratio list.
For the first two lines the two powers of
distance available at $s$ suffice for the
Taylor comparison. The trace against
$T_0^\dagger$ gives the common first derivative
since $\operatorname{tr}T_0^\dagger T_\mu$
is $1/2$ for $\mu=0$ and zero otherwise,
with the factor $(2/3)\cdot3$ of Hierarchy (1).
For the last line use Normalization (5) with
the flat scalar $\log\lambda_z(1,1)$ extracted.
The linear term of the flat transfer is the
displayed symbol at the actual output
projection. Subtract its paths with the same
lift at each end. The short difference has
at least one weak factor, the long one the
cut length gain. The remaining quadratic
wave contribution has bound $p_s |z|^2$.
For changes of the maps multiplying the old
coefficients use Cauchy on the smaller fixed
disk in the separate map variable of
Normalization §2. The disk radius here is
allowed to depend on the step. Its reciprocal
is included in (3). This proves (7) with
the actual derivatives and slot norms.

With $C_j$ in the bound on $F(0)$ at least
one, let $r_z=32 C_w C_j w_s/(Lh^2)$. Take
$C_j q_{f,s}\le1/32$ by ratio choice and
$C_w h^{-2} p_s g\le1/32$, $r_z<g/2$
by delay. Then
$$
 \left|z+W^\chi_{q_{f,s}}(F(z))\right|\le3r_z/32
                         \quad (|z|\le r_z).
$$
Cauchy's derivative bound on the half disk
is $3/16$. Its fixed point $z_s$ kills the
full reading and gives
$h^2|z_s|+\|F(z_s)\|_A\le C_j w_s/L$,
allowing an increase of the pre-ratio
constant. The limit is holomorphic in the
trial parameters.

The derivative coefficient $J_{<}$ on
the short supports in Wave (2) is computed
with the output projection and this $m$.
Since the entire reading vanishes, the two
copies of Wave §3 cost at most
$$
 C_j h^2 e^{A m}|J_{<}|
   \le C_j e^{A m}(q_{f,s}+e^{-A m})\|F(z_s)\|_A
   \le 2 C_j\|F(z_s)\|_A .
$$
The two stencils have opposite signs and
identical arguments. The copy at cover $m$
does not enter the next short test. The
projected constant was already zero by
symmetry. Thus all four short derivatives
vanish and the full reading is unchanged.

Use Reset §§2–3 for the scalar operations.
For the short constant $c_i$ on indicator
$\chi_i$ remove it to the scalar and retain
$-(1-\chi_i)c_i$ with the forced terms.
Let $\alpha\le C_j w_s/L$ bound the regular
array after the spin adjustment. The short
affine Hessians cost $C_j\alpha/t_s^2$ on
unit curls. Their clover representatives
give the coefficient $d_{\rm loc}$ of
Reset (2) after alignment of indicators,
$|d_{\rm loc}|\le C_j\alpha/t_s^2$. In
the correction exponent subtract
$d_{\rm loc}S_{\rm cl}$, with $S_{\rm cl}$
the extracted classical action of unit
coefficient. Combine the removed clovers
with this subtraction as in Reset (3).
The path estimate at this step is
$$
    (C_j t_s^2+C'_j t_s^3)|d_{\rm loc}|
                             \le C_j\alpha .
$$
The first term uses the quadratic metric
with its pre-ratio bounds, the second uses
the higher rows after delay. All short
scalar terms now have zero affine Hessian.

For the resulting array $E_1$, take $q=q_{g,s}$.
The sine test of Reset (4) has error bounded
by $Cq(1+d)^2$ relative to its affine term
at distance $d$ on a short support, and
on a reset of its periodic gauge costs at
most $C n_s/q\le C n_s^2$ with $d\ge n_s/2-1$.
The unit response $\kappa_q$ has a positive
lower bound by the flat metric and
$2\sin^2(q/2)/q^2\ge2/\pi^2$. Thus
$$
 d_q=-G_q(E_1)/\kappa_q,\qquad
 |d_q|\le C_j t_s^{-2}(q+e^{-A m})\|E_1\|_A .
$$
Add $d_q S_{\rm cl}$ in the correction
exponent, placing every new short atom at
cover $m$. Its total regular cost at $A$ is
at most $C_j t_s^2 e^{A m}|d_q|\le C_j\alpha$.
By the sign of the extracted action the net
change to its coefficient is
$-d_{\rm loc}+d_q$. Both zero readings and
the necessary short zeros now hold. In
particular
$$
       \Delta_s=d_{\rm loc}-d_q,\qquad
       |\Delta_s|\le C_j w_s/(Lt_s^2)
         \le C_j\sqrt{x_s/y}/(L S_s)\le d_s .                       \tag{8}
$$

Keep the clipping discrepancies on the
actual selectors, with the signs of Reset
§§2–3. At a flag the preliminary hit of
all these changes is bounded by
$C'_j(1+b_{s+1})^{C'_j}
(\alpha+|d_{\rm loc}|+|d_q|)$, together with
the spin attachments of the same bound
with $w_s$ in place of $\alpha$. This
tends to zero after (4),(8), preserving the
exponential forced estimate through the
mergers of Integration §4. Choose $L$ so
the final pre-ratio coefficient of $w_s/L$
is at most $L/2000$, and delay for the
forced estimate to be at most $w_s/2000$.
Returning to $h_s$ gives the second line
of (5). For the last bound of (5) use
Reset (7) with $4 n_s^4$ coarse links and
$(3L^4+1)n_s^4$ non-tree fine links. The
bond normalization, chart determinant,
flat Gram change and all short constants
are counted once. Their bounds there apply
to this step, with the allowed fixed-ratio
constants. All signs are fixed on the
repaired and unrepaired arguments before
varying the complex trial couplings. This
proves (5).

## 4. Simultaneous inversion

On a complete history with $N\ge1$ take
$c_0=x$ and the centers of Stationary
history (1). Set $Z(v)=1+\log v$,
$r_s=x_s/Z(x_s)^{30}$ and
$\ell_s=x_{s+1}-x_s$. The trial domain is
$|\beta_s-c_s|<3r_s$ on all coordinates.
By $3x_s/4\le c_s\le3x_s/2$ and delay
it lies in the real and imaginary bands
of Integration §1. Use the same domain
starting at an intermediate level $i$ with
$c_i=x_i$ if only a shortened calculation
is needed. In that case Stationary history
(1) applied from $i$ gives the same bands.

The downward array updates on this domain
are defined for every trial by (5) and
$w_{s+1}\le w_s$. At each step use the
prescribed input coupling and retain the
mismatch with the output of (5). Thus
$\Delta_s$ is a holomorphic function of
$\beta_{s+1},\ldots,\beta_N$ on the indicated
disks. There is no derivative of a cut radius
or an indicator with respect to the trial
coordinates. After delay, at every level
$$
 \begin{split}
   400d_s Z(x_{s+1})^{32}&\le \ell_s,\\
   4d_s&\le r_{s+1}-r_s,\\
   400 d_s/r_{s+1}&\le
                 Z(x_s)^{-1}-Z(x_{s+1})^{-1}.
 \end{split}                                                       \tag{9}
$$
The first follows from $Z(x_{s+1})\le2Z(x_s)$,
the positive lower bound for $\ell_s$ and
the definition of $d_s$. Use
$(v/Z(v)^{30})'\ge Z(v)^{-30}/2$ and
$\log(x_{s+1}/x_s)\ge \ell_s/x_{s+1}$ for
the other two.

For $|\delta|<r_0/8$ impose $\beta_0=x+\delta$
by the equations
$$
        \Phi_\delta(\boldsymbol\beta)_t
          =c_t+\delta+
             \sum_{\substack{0\le s<t\\\mathrm{levels}}}
                   \Delta_s(\boldsymbol\beta),\qquad
        \boldsymbol\beta=\Phi_\delta(\boldsymbol\beta).             \tag{10}
$$
Adjacent differences are exactly the coupling
equations of (5). The right hand side lies
within $r_0/8+(r_t-r_0)/4$ of $c_t$.
On a segment in the closed disks of radii
$r_t$, a complex line in a unit direction
in maximum norm has radius at least
$r_{s+1}$ for the variables of $\Delta_s$.
Consequently the Lipschitz constant of (10)
is bounded by
$$
  \sum_{\substack{0\le s<N\\\mathrm{levels}}}
    d_s/r_{s+1}\le 1/(400 Z(x)).
$$
The fixed point is unique in the closed
disks, holomorphic in $\delta$, real for
real $\delta$. As in Trajectory (6), the
difference from response one in every
coordinate is at most $1/399$ and
$$
 \frac{398}{399}\le
     \frac{d\beta_{\rm bare}}{d\delta}\le\frac{400}{399}
$$
on the real interval. With the local
$Z(x_i)$ in (9) the corresponding calculation
works on a shortened history. Nothing in
(9) requires absolute summability of the
undivided $\Delta_s$.

The filled-line evaluation of Trajectory (2)
at the terminal gauge test and the projected
wave evaluation use the actual density, now
with (2) of this note. The auxiliary insertions
integrate to the identity on the physical
bra even after any prescribed word. The
same-type mass pairs vanish by charge modulo
four in all ranks. At the original links use
the local probe, support and difference
operators of Ward (1)–(3), (10). Its mass
reading is zero at bare mass zero whenever
$-c_2\tau_1\ne0$ in the notation of that
test. At the fixed periods satisfying the
Ward thresholds the exceptional couplings
can be excluded for all depths by the strict
response and analyticity just proved and
Ward §4. No uniform lower bound on the
Ward determinant follows. The normalization
at $x+\delta$ in (10) does not yet identify
this schedule with the sequence selected by
the previous physical fit. That requires a
comparison with the original bare coupling
and a normalized integral estimate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
