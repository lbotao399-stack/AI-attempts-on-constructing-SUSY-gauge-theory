# The margins on an increasing schedule

All choices here precede the sampling and the final
coupling equation. We check in particular that there
is no extra bound on how far one can step back through
a change of index. Use [Stationary §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md#L33-L122)
and [Step §§1, 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md#L48-L170).
Write $j$ for the **level**, $J_j$ for its data index,
$d$ for the fixed physical side, $a_j$ for its spacing,
and $M_{i,j}=a_i/a_j$.

## 1. Coupling, lengths and orientation rules

Use $x_j=x_0+(11/(3\pi^2))\log M_{0,j}$,
$b_j=\lceil(\log x_j)^2\rceil$,
$S_j=\exp((\log\log x_j)^2)$ and $t_j=S_j/\sqrt{x_j}$.
The reference $x_0$ is fixed. The $b_j$ here is a
range parameter. Denote the positive linear coefficient
of the direct action by $b(J_j)$, following
[November §16.1, p. 194](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
In a step $j\to j-1$ the two linear coefficients
are $b(J_j),b(J_{j-1})$. The rule is also indexed by
the endpoint for $c_d$ and $r_{\rm sel}$. The **output**
action of one step and the **input** action of the next
therefore share exactly the data at that level. Carry
the same physical taper through this identification,
with the same endpoint positions and transformed
channel labels. An oriented channel shift is included
in its position. A different finite path truncation
is covered by [the tail estimate](weighted.md).
Changing a threshold or selector without a proof of its
cost would not have this property.

For the original fitted trajectory use
[Step (9)–(10)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md#L628-L697)
with its complete histories. It gives
$|\beta_j-c_j|\le x_j/(1+\log x_j)^{30}$
for the centers $c_j$ in Stationary (1). The bound
on $c_j-c_0$ there gives
$$
 \beta_j=\frac3{\pi^2}\log(1/a_j)+o(x_j),\qquad
 \beta_j\asymp x_j .
$$
The estimates are uniform in the later endpoint
$N\ge j$. The contribution of $c_0$, $x_0$ and
$\log a_0$ at fixed reference data is bounded.
Use this directly for the coefficient at each actual
square and the noise of the actual step.

Write $c_{\rm col}$ for the fixed collar slope.
[Step at the top](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md#L425-L443)
uses $\beta_{\rm bare}=\beta_N-2c_{\rm col}$.
Thus the $z_W$ in the Wilson split is $\beta_N$.
This is distinct from the coefficient in `gaugeDensity`.
At any matrix $U$ coming from $SU(2)$ one has the exact
identity, including zeros of the collar $w$,
$$
 e^{\beta_{\rm bare}\operatorname{Tr}U/2}w(U)
 = e^{\beta_{\rm bare}} w(1)\,
   e^{-z_W r(U)^2/2}
   \left(\frac{w(U)}{w(1)}e^{c_{\rm col} r(U)^2}\right).
$$
The last factor is retained. The common positive
factor cancels before taking expectations. See the
[actual row](TransportBare.lean), [gauge product](TransportLaw.lean)
and [normalized original sea](TransportSea.lean).
Neither $c_{\rm col}$ nor the noise stiffness is the
probe parameter $\kappa_{\rm probe}$.

## 2. Scale of the boxes

Fix the strict action slack first. At each index use
the fixed data before the ratio as in Stationary and
Step, including the neighboring data and the fractions
in [Weighted §2](weighted.md). In particular $1/16$
is chosen **before** imposing the large-ratio requirement
on the losses in (10.14). Use the original subsequent
order of choices of the large-noise profile and the
remaining positive energy constants. At fixed data
choose the path cutoff $p_0$ and averaging width $B$
in [Clipping](clipping.md) to meet the two fixed
slack bounds in (17). All constants left at this point
are finite. The prescribed order at the next index
includes both neighboring transitions.

Use the freedom in [Step (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md#L127-L170).
In the finite lists for the entrance delays include
the ratios, the inverse linear coefficients and
remaining reserve rates, the range constants for
the cuts, the constants of (11)–(19), (24)–(26) if
using the separate strong estimate, and (29)–(40),
and the needed fixed powers and products. The
averaging width and path cutoff can be included as
well. Require the bound of (3) at the **coarser**
end of the first step of each plateau. It suffices
to bound each such constant by a fixed power of
$1+\log\log x_j$. For a possibly index-dependent
power of $1+b_j$ in a support price use the second
bound in (4). This is the additional finite delay
condition on the trajectory used here. It uses
no constants growing with the number of centers,
the period or the later cutoff.

In the notation of [Application](application.md),
$R_j=x_j^{1/4}S_j^{-3/8}$. A neighboring value of $x$
differs by $O(\log L)$ with the actual ratio $L$.
Hence the two $x$'s and the two $S$'s have ratio
$1+o(1)$, including at a transition. In particular
$\widehat R_j/R_j\le S_j^{1/16}$ eventually,
$R_j\ge x_j^{1/5}$, $t_j R_j^2=S_j^{1/4}$ and
$\widehat R_j^4\le x_j S_j^{-5/4}$. The full side
$d/a_j$ grows exponentially in $x_j$ for fixed
physical data. Every buffer in the comparison fits.
Take $K_j=16/\min b(J_j)$ in the full-action version.
Then the discarded term of Clipping is
$O(C_{p_0,B,j}K_j S_j^{-1/4})=o(1)$.
All selected fixed constants multiplying a negative
power of $R_j$ give vanishing errors. The sequential
thresholds in [Stability](stability.md) depend on the
strict margin and dimension, not on these stage constants.

## 3. All steps of the short marked interval

Let $x=x_j$ at the observation, also for $j=N$.
The original taper size in sites is between $x^{1/5}$
and $O(x^{1/4})$. Within $\lceil\log x\rceil$ steps
it would be reduced below $x^{1/16}$ because the ratios
are at least three. These steps exist for all sufficiently
late $j$. Indeed
$\log M_{0,j}\le j\max_{i\le j}\log L_i$
and the maximum is $O(1+\log\log x)$, whereas
$\log M_{0,j}$ is of order $x$. Over the whole interval
the accumulated change of $x_i$ is
$O((1+\log\log x)\log x)=o(x)$.
Consequently $x_i/x\to1$, $S_i/S_j\to1$ and
$\beta_i/\beta_j\to1$ uniformly. The middle assertion
uses the derivative of $(\log\log x)^2$.
In particular the ratio $(9/10)\beta_j/\beta_i$
is at most $15/16$ after delay.

At the last step the output length $D$ is at least
$x^{1/16}$ divided by that step's ratio. For all
steps $D\ge x^{1/16-o(1)}$ and $r=O((\log x)^2)$
up to the allowed step constants. Exponential tails
with these rates are smaller than every required
fixed power by the delay bound on their reciprocals.
With $M_0$ counting all oriented rows and numerical
buffers, its largest contribution in a step with no
small factor of $t$ is bounded by
$$
 C'_J(1+b_{i+1})^{C'_J}(1+\widehat R_j^4)
       =O(x S_j^{-5/4+1/10}).
$$
Here include the fixed enlargement factors in the
constants before the delay, and use $S_i/S_j\to1$.
A fixed polynomial in $S_i$ or $1/t_i$ **outside**
the exponential costs only a logarithm. The bound
does not allow that polynomial as a multiplicative
price on the logarithmic cost per anchor. The two
remaining errors after division by $\beta_j$ are
bounded by $x^{-1/16+o(1)}$ and $x^{-1/2+o(1)}$
as in [Iteration §3](iteration.md). All three bounds
are still small when summed over the interval.
The endpoint supremum costs $x^{-1/4+o(1)}$ in
action units. This proves the numerical schedule
requirements used in the argument.

Indices with high unmarked derivative orders are
allowed. The extra source uses the six derivatives
and two moments of [Local §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_division_local_dec24.md#L53-L80).
If an ordinary operation uses the higher original
orders in Step, retain those in the **ordinary**
estimates. Fixed orders at index $J$ can also be
used for the struck factors of the extra mark by
including their constants and moment powers in the
delay list. Their polynomial losses are paid once,
as in [Component §3](component.md).

The schedule calculation starts from the simultaneous
bounds on the generated ordinary arrays and their
prescribed sources. The choice of delays can absorb
fixed constants in such estimates. It cannot supply
an estimate missing on part of the actual history,
and gives no assertion about a preselected schedule
violating the stated margins.
