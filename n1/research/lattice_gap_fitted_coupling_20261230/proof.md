# From local estimates to trial corrections

## 1. Inputs and precise scope

All source links in this note are at scientific input
`18d7a830358f7ff2000460fe08fa192d3bf68301`. We use the massless SU(2)
adjoint-overlap trajectory on a finite periodic box, with the stationary
history, boundary choice, clipping predicates, supports and prior orders
fixed during each analytic test. We keep the original convention for the
positive logarithm of the correction. See the following source locations.

- [Components §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/overlap_adjoint_20261205/overlap_occupied_components_dec24.md#1-parameters-and-conclusion) for $x,y,\tau,w$ and the order of summation in the regular and exceptional norms.
- [Reset §§1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/overlap_adjoint_20261205/overlap_occupied_reset_dec24.md) for reentry (1), the short removal (2), the per-volume test (4), the bounds (5)–(6) and the fixed lists on admissible domains.
- [Trajectory §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md#2-solving-all-levels-together) for the finer-coordinate dependence and simultaneous equations (3)–(5).
- [Stationary trial history](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/mass_gap_u03_actual_scalar_log_offset_dec29/ActualStationaryTrialHistory948.lean#L16-L57) for `TrialSource`, `array`, `delta`, `actual_array_step` and `actual_delta_step`. We use [the existing physical step](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/mass_gap_u03_actual_scalar_log_offset_dec29/ActualStationaryTrialHistory948.lean#L100-L118).
- [Two real readings](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/mass_gap_u03_actual_scalar_log_offset_dec29/ActualU03ResetTwoReads948.lean) and [long supports](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/mass_gap_u03_actual_scalar_log_offset_dec29/ActualU03ResetLongSupport948.lean) for the placement convention. [Original fit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/mass_gap_u03_actual_overlap_fitted_trajectory_20261229/ActualU03TrajectoryPacket948.lean) and [superlog delay](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/mass_gap_u03_actual_overlap_fitted_trajectory_20261229/ActualU03SuperlogDelay948.lean) supply the packet notation and $S_x$.

Fix arbitrary $N\ge0$, $c\in\mathbb C^{N+1}$ with $\bar c=c$ and
positive radii $r_s$. For $0\le j<N$ put

$$
D_s=\{v:|v-c_s|<3r_s\},\qquad
B_j=\{b:b_s\in D_s\ \text{for every }s>j\}.
$$

The following are the local hypotheses. They specify an implication to
be applied at each cutoff and period. Any constants claimed uniform in
those indices have to be chosen **before** those applications.

1. Use one complex Banach state space $E$ with isometric additive
   involution, and admissible sets $A_s$ in it. Each is a norm budget
   intersected with a reflection-stable constraint set. The latter may
   encode covariance, support and short zeros. For scale-dependent
   spaces one needs a compatible realization of the states and
   reflection in such a space throughout this finite walk.
2. Startup on $D_N$ and the outgoing state of step $j$ on
   $D_{j+1}\times A_{j+1}$ are sums of labels as in §2 below. Their
   finite sums pay the state budgets at $N$ and $j$, respectively.
   Membership of the sums in the remaining constraint sets is required.
   The startup includes the microscopic input with the prescribed
   collar $\beta_{\mathrm{bare}}=\beta_N-2\kappa$.
3. On that **same** step domain take a short reading and the gauge
   reading *after* short removal, supplied by label sums with budgets
   $H_j,G_j$. Take the real response $\kappa_{q,j}\ge k_j>0$ of the unit
   action. The budget test is $H_j+G_j/k_j\le d_j$. The denominator here
   is distinct from the microscopic collar slope. Section 3 gives a
   construction from one regular array and the scale calculation.
4. `Presents` identifies startup and the **pair** returned by each local
   `T.reset` with these expansions on their local domains. It imposes
   no equality outside them. `LocalArrays.source` is the canonical
   implementation when the expansions specify the source.

In particular the hypotheses never ask for a bound or holomorphy of the
composed map $b\mapsto T.\mathrm{delta}(b,j)$.

## 2. A sum of analytic labels with the physical order of norms

For labels $a_i(p)$ on one local domain, suppose all finite sublists
$F$ at the same argument obey

$$
\left\|\sum_{i\in F}a_i(p)\right\|\le M,\qquad
\sum_{i\in F}\|a_i(p)\|\le B(p)<\infty .
$$

The second constant need only exist at the given input, cutoff and
period. For example, take $a_i(p)$ valued in a finite product indexed
by anchors $o$, with the maximum norm. Suppose
$\sum_{i\in F}\|a_i(p)_o\|\le M$ for each anchor separately.
The first bound follows by the coordinate triangle inequality. For
the second, majorize the maximum by the sum over sites and interchange
two finite sums to obtain $B(p)=\#\{o\}M$. Only $M$ survives in the
bound on the completed array. This is `anchor_budget`. Weights, chart
derivatives and monomial norms must be included in the supplied
coordinate estimates.

Require the index set fixed during variation of the analytic arguments.
Reflection may use a fixed permutation $\pi$ of labels, with
$a_{\pi i}(\bar p)=\overline{a_i(p)}$. Reindexing the absolutely
convergent family proves this law for the sum.

On a holomorphic input path suppose each label is holomorphic. The
second estimate gives pointwise convergence of the net of finite sums
$f_F$ to $f$. For a disk $B(z,R)$ in the parameter domain, Schwarz
applied after subtracting the center value gives

$$
\|f_F(w)-f_F(z)\|\le \frac{2M+1}{R}|w-z|.
$$

The radius $2M+1$ gives strict inclusion in the target ball. The same
estimate passes to the pointwise limit. Choose a small neighborhood
of $z$ on which each of these oscillations costs less than
$\epsilon/3$. Convergence at $z$ pays the last third. Thus the net
converges locally uniformly, so the sum is holomorphic. This argument
does not require a summable list of suprema in the trial parameter.

**Why affine line tests suffice in a chart.** In an open analytic
neighborhood where $\|g\|\le M$ and all affine restrictions are
holomorphic, apply the preceding Schwarz estimate to
$w\mapsto g(y+w(x-y))$ with radius $r/\|x-y\|$, where
$B(y,r)$ lies inside the neighborhood and $\|x-y\|<r$. At $w=1$
this bounds the change of $g$ by $(2M+1)\|x-y\|/r$. The case $x=y$
is immediate. Near a point of a holomorphic curve, compare the curve
with its affine tangent. A fixed smaller radius works around every
nearby tangent value. Thus the change after applying $g$ is still
$o(|u-z|)$, and the tangent restriction supplies the derivative.
This use of tangent comparison is related to
[the draft's argument for the contracted update](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3d33ae40ba5152704ccb1af67692cca728fc53b7/n1/research/overlap_adjoint_20261205/SelectedSector/Representatives/CurveFit.lean).
Here the Lipschitz estimate for one label comes from the line test and
its local bound, before construction of any fit.

`Labels.ofLines` uses the singleton budget for that bound. If the
admissible set has a boundary or equality constraints, supply a valid
open chart in the analytic variables, or establish `Labels.test`
directly on the permitted paths. This makes no holomorphic extension
claim about a hard selector as a function of the physical links.

## 3. The two signs and the common constant

The second shift is $d_q=-G_q(E_1)/\kappa_q$. It cancels the gauge
reading. The signed term subtracted in the recursion is therefore
$\Delta=d_{\mathrm{loc}}-d_q$. Its absolute value is at most
$H_j+G_j/k_j$. The denominator is real and positive, so it preserves
the reflection law and division is holomorphic.

One sufficient realization of these data uses bounded complex-linear
readings $H,G$ compatible with the real structures, and real placements
$L,S$ with $H(L)=1$, $H(S)=0$, $G(S)=\kappa_q$. Put
$P(v)=v-H(v)L$. On a common pre-subtraction array $v$, project the
same labels by $H$ and $G\circ P$. Absolute convergence permits
interchange with these maps. The cost is at most

$$
\left(\|H\|+\frac{\|G\circ P\|}{k_j}\right) M_j,
$$

where $M_j$ is the array budget. Both $H$ and $G$ vanish on
$P(v)+d_q S$. This calculation is on identity germs. Physical clipping,
old-mask differences and long support placement must still match the
actual reset. The direct label formulation also permits separate,
sharper estimates for the two reads.

Write $y=x+\ell$, $S_x=\exp((\log\log x)^2)$,
$t'=\tau(x)=S_x/\sqrt{x}$ and $w(x)=t'/\sqrt{y}$. Then

$$
0\le \frac{w(x)}{(t')^2}
=\frac{\sqrt{x}}{\sqrt{x+\ell}}\frac1{S_x}\le \frac1{S_x}.
$$

For constants $H_*,G_*\ge0$, $\kappa_0>0$, suppose at level $j$
the short and gauge budgets are bounded respectively by $H_*$ and
$G_*$ times this unit cost at $x_j=x+j\ell$, and $k_j\ge\kappa_0$.
`fromLocalCosts` gives exactly $d_j=C/S_{x_j}$ with
$C=H_*+G_*/\kappa_0$. No sum over the other levels occurs here.

## 4. The reverse walk and the domain of comparison

For $b\in B_j$ set $a_s(b)=T.\mathrm{array}(b,N-s)$. At the last
slot, $b_N\in D_N$. Startup gives $a_N\in A_N$, the reflection
identity and holomorphy along a path of the finer coordinates.
Suppose these hold at $s+1$. The input $(b_{s+1},a_{s+1})$ is
admissible for the next step, as is its reflection. The local
expansions give all three properties for $a_s$ when $s>j$.
Stop after obtaining $a_{j+1}$. The scalar of that very next reset is

$$
T.\mathrm{delta}(b,j)
=\bigl(T.\mathrm{reset}(j,b_{j+1},a_{j+1}(b))\bigr).\Delta .
$$

The local reading estimate, reflection and holomorphic path tests
therefore hold on $B_j$, without a hypothesis on any $b_s$ for
$s\le j$. In particular the ray domain for the affine line through
any two trials is open, and restriction gives `correction_line`.
At depth zero there are no correction indices, and the state assertion
reduces to startup.

Finally take a packet $P$ using those same data. On its closed trial
box, the larger open tails contain every point because $r_s>0$.
Agreement there for $j<N$ makes the two finite sums in $\Phi_z$
identical, even if the extensions differ elsewhere. Uniqueness of
the packet solution gives `same_solution`. For an already holomorphic
fitted trial, apply the same state induction down to $s=0$ on the open
displacement disk. The identification of each `physicalStep` requires
only the fixed equation and thus includes the closed displacement rim.

## 5. Remaining input

This proves the implication from admissible local analytic data. It
does not construct the regular and exceptional labels of the original
interacting law, establish their uniform anchor budgets and reentry
on generated histories, or verify the stationary estimates, gauge
response, collar and paired physical step for all boxes. In particular
a formal choice of arrays satisfying the hypotheses cannot certify the
physical history. The fitted disk, its subtraction, matching and the
remaining estimates in the energy programme still have to use the same
physical inputs.
