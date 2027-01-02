# A common radius for currents and pairs

## Which degree-two term is allowed

Use the exponent of [the fixed-list construction](collisions.md)
unchanged. There are 24 clover-spin coordinates of weight $7/2$
and six pair coordinates of weight 3 per simple factor. At
site $o$ their raw lifts in reading units are respectively
$F_p\cdot X_\alpha/(t_s h_s)$ and
$X_\alpha\cdot X_\beta/h_s^2$. In physical units retain
the original $g_0$ or the corresponding $g_s$ in expressing
the clover operator, with the conversion of [the readings](marks.md).
Clover and letters use the same gauge draw.

Write $\delta_I=4-w_I$, the sum of $1/2$ per current and
one per pair. For two currents $w_I=3$ and the full six
dimensional field projection is needed, including every
charge allowed by the actual cyclic operator. For two pairs
$w_I=2$ and there is **no** allowed field projection. The
mixed pair-current weight is $5/2$. At all higher degrees
$w_I\le5/2$. Thus the only nonsingleton field lift at
the start is for two currents. In particular adding a
weight-three pair field for two pair labels would violate
the common bound even when their charges permit it.
At $w_I<w_0$ the recurrence and the scalar rule make
sense from every start, including below the nominal
list reference. They use no inverse there.

Give each label $i$ a nonnegative budget $q_i$ with sum
at most one. At level $s$ use radii

$$
 r_{s,i}=r q_i H_s^{4(4-\Delta_i)/5},\qquad H_s=M_{0,s}.
$$

In the norm take the supremum over roots **after** the sum
over nonempty label sets of their absolute costs times
the product of the radii. Use the ordered test norm of
[the placements](marks.md) with six derivatives per
position. Changing to the parent radii costs exactly
$R^{-4\delta_I/5}$. This distinction between the two
label types is useful on two pairs. Use $p_s\le P H_s^{1/100}$
in the nonlinear estimate by the delays. The positions
assigned to a connected entry remain on its support.
The number of possible incident anchors in an average
does not give an additional factorial. Bound the share
at the prescribed parent by one, then sum the choices
of its incident input using the exponential divisor.
Even if one input contains many labels with that parent,
their total share is at most one.

## Uniform iteration and difference

Denote the singleton array by $J_s^{(1)}$, the two-label
array by $G_s^{(2)}$ and the sum of higher degrees by
$G_s^{(\ge3)}$. These superscripts denote external degree,
independently of slot number. The same estimates below
hold for the changes from the microscopic start to $t$
at $s<t$ with factor $\omega_s=M_{s,t-1}^{-1/20}$.
For singletons and degree two apply the fixed-list estimates
with $\epsilon=1/100$. There are finitely many directions,
and the sums of $q_i$ and of the products $q_i q_j$ on
distinct unordered labels are at most one and $1/2$.
Thus with one constant $K_1$ independent of label count,

$$
 \|J_s^{(1)}\|\le K_1 r H_s^{-9/100},\qquad
 \|G_s^{(2)}\|\le K_1 r^2 H_s^{-19/100}.
$$

The respective exponents follow from
$-\delta_I/5+1/100$. In the current-current ascent one
may keep the weaker target $H_s^{-8/100}$. A reverse
step costs $R^{-1+1/100+4/5}=R^{-19/100}$ by
[the ordered inverse](columns.md). Consequently terms
from ancestors at least $d$ steps back have summed cost
at most $C r^2 H_s^{-8/100}3^{-11d/100}/(1-3^{-11/100})$
in the numerical coefficients. The returned lift and
its subsequent emissions are included.

At degree at least three the ordinary linear sum costs
at most $C_j R^{1-4(3/2)/5}=C_jR^{-1/5}$ including the
change of radii. Take $K>2K_1$ and use the target
$K r H_s^{-1/25}$ for the whole increment. The nonlinear
bound with the larger radii at the input is at most
$P K^2 r^2 H_s^{-7/100}$, after increasing $P$ for
the geometric sum. The linear multiplier on
$H_s^{-1/25}$ is at most $C_j R^{-1/5-1/25}$.
For a difference multiply that by $R^{1/20}$.
Choose the ratios to make it at most $1/4$.
For the nonlinear difference the distinguished sum for
$u=p_s\|G\|\le1/4$ costs

$$
 \sum_{\substack{q\ge2\\\mathrm{input\ counts}}}q u^{q-1}
       =(1-u)^{-2}-1\le4u .
$$

Here and below take the larger of the two input bounds.
The extra $R^{1/20}$ is paid at a forcing term by the
delays. More explicitly choose $P$ from the outset so
$p_s(1+R^{1/20})\le P H_s^{1/100}$. In units
$r^2 H_s^{-1/25}\omega_s$ the part from the two lower
degrees is bounded by $C P K K_1$. The multiplier on
the changed higher degrees is at most $4 P K r$.
Choose the higher-degree constants above four times the
forcing bounds and both separate bounds needed at $t-1$,
then $r$ so the last multiplier is at most $1/4$ and
the whole target holds. Starting with zero higher terms
in the exponent gives

$$
 \|G_s^{(\ge3)}\|\le K_2 r^2 H_s^{-1/25},\qquad
 \|\Delta G_s^{(\ge3)}\|\le K'_2 r^2 H_s^{-1/25}\omega_s .
$$

This proof uses the original label sums in the connected
estimate. Bounds on a prescribed coefficient with constants
growing in the degree would not imply it. Apply the same
linear and nonlinear estimates to the emitted numbers
$W_s$ of degree at least three. At degree two use the
fixed-list bound on $W_s$, including the returned lift.
Thus the bound on all $[W_s]_{\ge2}$ is
$C r^2 H_s^{-1/25}$, with the same change factor.
At half physical radii the extra factor per term is
$2^{-|I|}H_s^{-4\delta_I/5}$.
A tail from level $d$ with exponent $\lambda>0$ has
sum at most $H_d^{-\lambda}/(1-3^{-\lambda})$.

## Physical sums and the two starts

Use the **actual** diagonal Taylor order $w_I$ on even lists
of at least two labels with $\delta_I\le4$, subtract nothing
on $\delta_I>4$, and subtract the full singleton numbers.
On all nonzero scalars $\delta_I$ is integral. For
$\delta_I\le5$ there are at most ten labels. For these
terms use the fixed-list scalar calculation, allowing the
maximum of the finitely many direction and degree constants.
The ordered norm at six derivatives per position contains
the required Taylor tests. In particular for a product of
unit profiles with bounded derivatives through six its
ordered norm on these lists has a fixed bound, since there
are at most 60 differentiations. The estimate also works
with four derivatives per individual argument by performing
the same test calculation at four throughout, since on this
list the only field lift needs one and the scalar Taylor gain
needs at most four. All required constants are fixed before
the ratios. Sum the products of the $q_i$ on each degree
$k$ with bound $1/k!$. This gives the uniform bound
$C_B r^2 H_s^{-9/10}$ on the summed spatial remainder
for $\delta_I\le5$, including changes with factor $\omega_s$.

For the unbounded tail one needs care with the joint test
norm. Use the product of individual unit tests, taking
the multilinear supremum on each recorded support. The
bounds just proved for the summed higher arrays hold also
in this norm. In fact restriction is contractive, the product
estimate is immediate, the first two degrees use the
fixed comparison of norms just given, and every higher
linear step uses the lowest numerical weight without any
profile cancellation. The inequalities on the two expansions
therefore repeat with the same powers. Equivalently on
degrees above ten this weaker requirement can be used
from the start with the lower finite part already bounded.
For the physical profiles take half radii, allowing one
further fixed reduction for profile norm conversion.
At $\delta_I\ge6$ the direct sum with the contributing
root count $C_B a_s^{-4}(1+n)^4$ is at most

$$
 C_B r^2 H_s^{4-24/5-1/25}=C_B r^2 H_s^{-21/25}.
$$

Here spare cover pays the powers of $1+n$. Combining the
two estimates and using
$\omega_s=H_s^{1/20}H_{t-1}^{-1/20}$ gives

$$
\begin{aligned}
 \sum_{\substack{s\ge d\\\mathrm{levels}}}
 \|W_s-W_s^{\rm loc}\|_{\rm phys}
 &\le C_B r^2 H_d^{-21/25}/(1-3^{-21/25}),\\
 \left\|\Delta\sum_{\substack{s<T\\\mathrm{levels}}}
 (W_s-W_s^{\rm loc})\right\|_{\rm phys}
 &\le C'_B r^2 H_{t-1}^{-1/20}.
\end{aligned}
$$

In the second expression use $T$ appropriate to each start.
The exponent $-21/25$ uses the simple-factor dimensions.
It is independent of the number of current and pair labels.
For a fixed positive physical distance $\Delta$ a term
whose determining cover spans that distance costs at most
$C_B H_s^4 e^{-c\Delta H_s^{19/20}}\le C_{B,\Delta}H_s^{-1}$
after summing roots. The estimate uses the actual guards
and old negative reads.

At a fixed period let $F_T$ denote the normalized evaluations
of this source family. Sum the regular exponent and the
absolute packing majorant, using [the scalar lower](vacuum.md).
Interpolate the exponents and telescope one changed packing
entry. The total terminal change costs $V_0$ times the
rooted change. This yields

$$
\begin{aligned}
 \|F_N\|_{\rm phys}&\le
       \exp\{C_B r^2+(M+C_*+C K r)V_0\},\\
 \|F_t-F_N\|_{\rm phys}&\le
    C_B r(1+V_0)e^{C'_B(1+C_*)V_0}H_{t-1}^{-1/20}.
\end{aligned}
$$

At a fixed stop $s<t$ the same proof bounds the integrated
absolute open ket with $V_s,M_{s,t-1}$ in place of
$V_0,H_{t-1}$ and a constant depending on $s$, for numbers
already applied. Keep pending lower numbers at their own
levels. Without compensation the observation at $t$ has
weighted sum of operator norms at most $e^{C V_t}$.
Indeed the masked raw letters have bounded cost, the starting
exponent contains only degrees one and two, and the unsubtracted
local numbers have at most eight positions for nonsingletons
and Taylor order at most three. Their absolute cost per level
is at most $C r V_s$ with spare cover. Sum
$V_s/V_t=M_{s,t}^{-4}$ before exponentiation.

For other interacting sectors apply [the winding estimate](sectors.md)
to the exponent with these radii. For its comparison of
scalar remainders a long record uses the **reference** local
subtraction, hence only the actual full difference of emissions
must be bounded there. A sector obeys the fixed-period absolute
bound relative to the reference vacuum. Dividing by a sector
vacuum is never needed. The estimate with volume still in
the exponential is used only before the volume comparison.
