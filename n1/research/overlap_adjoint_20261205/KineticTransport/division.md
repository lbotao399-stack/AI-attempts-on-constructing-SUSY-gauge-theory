# Moving the two massless calculations before adding the sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 and C16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 7a86c1a741db3f520b0188c5baca552b234e377e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7a86c1a741db3f520b0188c5baca552b234e377e).

Use the hypotheses and domain of [Fit](fit.md). Use $\lambda$
first as a free small displacement in the **original** massless
target. The scalar depending on the mass is restored in §3.
No estimate below uses a Taylor bound on the ratio of two
uncompensated microscopic partition functions.

## 1. One bare coefficient and two histories

Superscripts $1,2$ denote the original and the increasing
prescriptions of [Common (1)–(4)](../overlap_schedule_common_dec26.md).
Hold all thresholds, characteristic functions and stationary
data fixed. The unperturbed increasing target is its actual
$\beta_0^2$ of Common (2). For either prescription consider
the increment in the Wilson coefficient at its bare end
as a function of the displacement of its own massless target.
By [Trajectory (6)](../overlap_occupied_trajectory_dec24.md) and
[Step (9)–(10)](../overlap_schedule_step_dec26.md), these functions
equal displacement plus an analytic error, zero at zero and
Lipschitz with constant $1/399$. These are complex estimates.
In the increasing prescription there is a fixed positive
disk left by $|\beta_0^2-x^2|<r_0^2/40$ inside radius $r_0^2/8$.
The superscript here still identifies the prescription.

Take a smaller common disk $|\lambda|\le r$ with $2r$
admissible for the second displacement. Subtract the error
of prescription 2 from the increment of prescription 1
and iterate on that second disk. Its image has modulus at
most $(400+2)r/399<2r$, and differences contract by $1/399$.
The unique solution is holomorphic by uniform convergence
and real on the real interval. If $\lambda_2$ is this
second displacement, then
$$
 \beta_N^2(\lambda_2)=\beta_n^1(\lambda),\qquad
 |\lambda_2|\le\frac{400}{398}|\lambda|,\qquad
 \max_{j,\ \mathrm{either\ history}}
       |\beta_j(\lambda)-\beta_j(0)|\le
       \frac{400^2}{399\cdot398}|\lambda|.                          \tag{1}
$$
In the last expression the increasing solution is composed
with $\lambda_2$. Subtraction of $2\kappa$ gives identical
microscopic gauge weights in the two schemes. This does not
identify their auxiliary laws. The extra last wave in Fit
belongs to the original kinetic tests only.

## 2. A disk at each fixed period

For either massless history, write $\mathcal Z_0(\lambda)$
for the common vacuum, $u_s(\lambda)$ for the corresponding
extracted logarithm through level $s$, and $V_s$ for its
number of sites. The zero subscript of $\mathcal Z$ indicates
the mass. At a fixed retained period $d$, the holomorphic
function
$$
                  e^{-u_0(\lambda)}\mathcal Z_0(\lambda)
$$
is bounded by $\exp(C_0 V_0)$ on a smaller disk, uniformly
in the allowed depth. At zero displacement its value is
at least $\exp(-C V_0)$ beyond the period onset by
[Target (2)](../overlap_division_target_dec24.md) and
[Common (3)](../overlap_schedule_common_dec26.md).
For the upper bound use [First boxes (1)](../overlap_division_small_dec24.md)
on history 1. For history 2 apply its argument at the fixed
bottom level to [Step (5)](../overlap_schedule_step_dec26.md).
In detail, after (1) the complex array bounds of that step
are unchanged. The classical prices are clipped, the
retained stationary graph and the loop rows have bounded
sums per site at this level, and the sum of the absolute
regular costs and gas hits is bounded by $C_0 V_0$.
Dropping disjointness gives the claimed exponential.
All tests are on real links and the integrated expression
is holomorphic since the domains are fixed. This argument
also works with $s$ in place of zero at a fixed level.

Cauchy's inequality on the initial disk bounds the derivative
of each bottom function on its half disk by
$2\exp(C_0V_0)/r$. Taking the smaller radius for the two
prescriptions, choose $r_d>0$ so the change there costs
at most half the respective lower bound. Thus on
$|\lambda|\le r_d$ one has
$$
       |e^{-u_0(\lambda)}\mathcal Z_0(\lambda)|
                               \ge \tfrac12\exp(-C V_0).             \tag{2}
$$
The same bound with the finite additional scalar costs of
[Target (3)](../overlap_division_target_dec24.md) or Step (5)
holds through each fixed $s$. The loss $\log2$ at the bottom
can be paid by one constant per bottom site. The **radius**
may depend on $d$. No new target selection over periods
has been used.

At a fixed $s,d$, the measure of the entire retained massless
ket and all lower draws, divided by its own vacuum, consequently
changes in variation by at most $C_{s,d}|\lambda|$ for
$|\lambda|\le r_d/2$. Indeed use the holomorphic compensated
density at $s$, divide by its own nonzero compensated vacuum,
and use Cauchy in the variation norm. Lower bond densities
and transfers on a fixed number of sites have bounded analytic
norm on a smaller disk by the same trial estimates. The tags
use the original parameter-independent base draws. In case a
repaired link is recorded, use its unchanged deterministic
function of these draws and links. Complex continuation is
applied before any absolute value. This estimate concerns
the integrated density on the retained variables. Propagating
an arbitrary microscopic multiplier by that argument would
require a different bound.

## 3. The sea mass and the two extensive scalars

Use real $\lambda$ from [Fit (2)](fit.md) and both unmarked
histories from (1). In history 2 keep the fixed stop $s$
in the terminal plateau as in [Analytic](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md).
Write $b_N(m/a)$ just in this paragraph for its **additional
numerical exponent** through $s$, distinct from the mass
unit in Fit. Let $P_N$ denote a bound $C(1+N)^M$ with
constants fixed on a plateau, allowing changes by fixed powers.
By Analytic (1)–(3) the remaining nonempty increments at
$j\ge s$ have norm at most $P_N \rho a_j$, and the numerical
increments per site have cost at most $P_N\rho^2 a_j^2$.
These estimates use the actual shifted unmarked arrays.
The linear charged column estimate of
[Probe §2](../overlap_window_probe_dec28.md) uses the same
running bands and the interval bounds of Step, with (1)
and no dependence on a chosen Ward zero. The one-step
constants, masks and derivative budgets of Analytic are
unchanged. Thus at fixed $d$
$$
 \begin{aligned}
 |b_N(m/a)|&\le P_N d^4 \rho^2
               \sum_{\substack{s\le j<N\\\mathrm{levels}}}a_j^{-2}
              \le P_N d^4\rho^2 a^{-2}/(L^2-1),\\
 \left|e^{-b_N(m/a)}
       \frac{\mathcal Z_m(\lambda)}{\mathcal Z_0(\lambda)}-1\right|
       &\le P_N\rho .                                                \tag{3}
 \end{aligned}
$$
For the second line, after extracting the numerical exponential
the sum of terms containing a mark is bounded by the unmarked
absolute estimate at $s$ times $\exp(C_sV_sP_N\rho a_s)-1$.
Divide using (2) and the finitely many lower scalar differences.
Reading the empty component gives (3), precisely the division
of Analytic (4)–(5). The first line alone has no small upper
bound. The factor $e^{u_s(\lambda)-u_s(0)}$ is never estimated
by one plus a small error either.

More explicitly, denote by $\omega^m_s(\lambda)$ the vector
measure of the retained ket in the units of its own
$\mathcal Z_m(\lambda)$ on the data $A_s$ of Analytic.
Keep the degree scaling of [Source (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
Combining §2 with (3) gives
$$
 \|\omega^m_s(\lambda)-\omega^0_s(0)\|_{\rm TV}
         \le P_N\rho+C_{s,d}|\lambda| .                            \tag{4}
$$
Indeed division by a scalar within $\eta\le1/2$ of one
costs at most two and the change of reciprocal costs at
most $2\eta$. The degree scaling costs $C_{s,d}m$ in this
fixed space. Every division is after the finer integrations.
The complete-line bound on the real law uses the same
positive evaluation of [Variation §4](../overlap_joint_schedule_variation_dec26.md)
and Source (5) as in Analytic. In particular the bound on
the retained vector in (4) does not supply a pointwise
comparison of high-degree microscopic coefficients.
