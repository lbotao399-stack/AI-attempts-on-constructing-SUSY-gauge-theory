# Locality of the differentiated marginal

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the rotation estimates (1)–(3)](overlap_neutral_decay_rotations_dec24.md)
through **4d3e2469dda072c5df0e21fbe138692d13392889**.
Assume [target (1)–(3)](overlap_neutral_decay_target_dec24.md).
Write $d=d_b$. Derivatives of products below have total
order at most two, including derivatives inside the entries.

## 1. Products with an integrable margin

Use the following entries, with a list $T$ of locations
for each one. All entries are in the descending frames.

* $B_{uv}$, with both end cells, or its complex conjugate.
* A nonempty ordered derivative of $\log f$ for the original
  Haar density $f$ in rotations §2.
* An entry of $D_m$ with its two ends, a component $X^i$
  of a hard logarithm with its own cell, or a bounded
  smooth local function of the links at a face, with the
  cells of those links.

Use also derivatives, including every derivative cell in $T$.
Here the rotations of the preceding note are allowed, as
are smooth real hard coordinate derivatives cut off inside
$|X_e|<1$ and equal to the usual derivative for $|X_e|\le1/2$.
For $X^i$ itself use these latter derivatives only.
Face functions have fixed bounds on the necessary derivatives.
Repeated locations are allowed. In particular $\partial\log f$
is counted at order one. A function of the prescribed coarse
links alone is fixed in any hard comparison.

Write $P$ for a product of $s$ entries of total order $k$,
and $T_P$ for their combined list. Use exponents
$$
 \begin{array}{c|ccc}
 k&0&1&2\\ \hline
 p_k &\infty &9/4&9/8\\
 q_k & 64 &17/8&17/16
 \end{array}
$$
The value $64$ can be replaced by any fixed finite exponent.
In the following estimates $C,c>0$ are independent of $s$
for the indicated families with common local bounds. By
rotations (3) and Hölder,
$$
                 \|P\|_{p_k}\le C^s\beta^{24}.                      \tag{1}
$$
At order zero use the uniform bounds, and at positive order
use $b\le\beta^{\kappa/1000}$ in rotations (3).
For products of conditional moments the same proof works,
applying Jensen at the corresponding orders and using
$\infty$ at order zero.

For a single entry $F$, and for products $P_1,P_2$ of
combined length $s$ and total order $k$, one has
$$
 \boxed{\begin{aligned}
 \|F\|_{q_k}
    &\le C\beta^{40}e^{-c\,\operatorname{diam}T},\\
 \|\operatorname{Cov}_c(P_1,P_2)\|_{q_k}
    &\le C^s\beta^{40}
                       e^{-c d(T_{P_1},T_{P_2})/b^8}.
 \end{aligned}}                                                       \tag{2}
$$
In the first line $k$ is the order of $F$. In the second
one may also multiply the paired difference product inside
the two-history identity by **any** indicator measurable
in the paired data of [freeze §2](overlap_neutral_decay_freeze_dec24.md),
before the signs and ball variables. This means a bound
for half the conditional mean of this modified product.

## 2. Truncating a comparison, without changing the law

Fix $H\ge0$ and restrict the paired data to the event
$h(Y)\le H$ for all the indicated locations, with the height
of [inverse (2)](overlap_neutral_decay_inverse_dec24.md).
The complementary probability is at most $C s e^{-cH}$.
Indeed a positive height $h(Y)>H$ puts $Y$ in a frozen
component of diameter at least $\min(H,N/(2b))$ by a ball
containing $Y$. For heights beyond the period this diameter
alone is insufficient. More directly sum over all centers
$X$ and the dyadic radii $R_X$ satisfying
$$
                      M R_X>H+d(X,Y).
$$
The single-ball estimate in [freeze §3](overlap_neutral_decay_freeze_dec24.md)
costs $e^{-cR_X}$ even at radii covering the torus.
There are at most $C_M(1+R_X)^4$ possible centers per
radius. This proves the claim for every height.

For the differentiated log collar terms require in addition
that all affected faces made of fixed and frozen links have
inverse margin at most $C_0 e^H$ on both alternatives.
Faces with no remaining hard variable use at most one
frozen component. This is an event of the paired data.
The extra probability cost is at most $C b^4 e^{-cH}$
by [integral (1)](overlap_growing_pins_integral_dec24.md)
on the two original marginals, taking $C_0>4/s_*$ with
the collar parameter of lift §1. All faces involving
a remaining variable already have bounded inverse margin
on the doubled balls. For an empty derivative list on
$\log f$ no such entry is used.

On the resulting event, for every assignment and completion,
a single entry satisfies
$$
 \begin{aligned}
 |F|&\le C\beta^{10}e^{C H} e^{-c\operatorname{diam}T},\\
 |\partial_e F|&\le C\beta^{10}e^{C H}
                  e^{-c\operatorname{diam}(T\cup\{x(e)\})},\\
 |\Delta_i F|&\le C\beta^{10}e^{C H}
        \sum_{Y\in I_i\ \mathrm{cells}}
                       e^{-c\operatorname{diam}(T\cup\{Y\})}.
 \end{aligned}                                                       \tag{3}
$$
The second line uses a remaining link, the third a whole
frozen swap. At order zero one also has the unconditional
uniform value bound. To prove (3) differentiate the inverse
identity and the log trace in [changes §1](overlap_neutral_decay_changes_dec24.md).
The latter is always differentiated at least once.
For a difference use telescoping and
$L_1^{-1}-L_0^{-1}=-L_1^{-1}(L_1-L_0)L_0^{-1}$.
At most four inverses occur. In a chain visiting a
prescribed location of height at most $H$ each inverse
endpoint has height at most $H$ plus the chain length.
Thus (2) of inverse permits the loss $e^{4\alpha H/1000}$
and consumes at most $4/1000$ of the common decay rate
from the intervening distances. All indicated locations
are visited, with a swap counted at its changed cell.
The Wilson insertions have the same fixed rates by
changes §1, decreasing $\alpha$ there if necessary.
Sum free cells by the remaining exponent. There are at
most $12b^4$ slots in a trace block and at most four
powers of $Cb$ from inverses. The local face terms use
bounded incidence, the margin test and the angular
estimate of rotations §2. A whole interface has at most
$C b^4$ incident faces. The chart cutoffs are bounded local
factors. The logarithm itself, as a coordinate $X^i$,
has bounded values on the principal chart and is Lipschitz
on remaining balls. This proves (3).

For a product of the entries, bounds on one remaining
derivative or one swap follow by the product rule or
telescoping. Use the actual uniform bound on all unchanged
order-zero factors. More precisely the factors of positive
order cost at most $C\beta^2 e^{CH}$ each from the same
proof of (3), since $b^8\le\beta$, and the changed factor
costs at most this as well. Thus one can take cell weights
in [balls §2](overlap_neutral_decay_balls_dec24.md) of the form
$$
           C^s\beta^{6}e^{CH}
               \sum_{Y\in T_P\ \mathrm{locations}}e^{-c d(X,Y)}
                                                                    \tag{4}
$$
at cell $X$, with the exponent of $H$ independent of $s$.

For the first line of (2) choose $H$ a small fixed multiple
of $\operatorname{diam}T$. Use (3) on the event, and
(1) with Hölder on its complement. For the covariance use
$H$ a small fixed multiple of $d(T_{P_1},T_{P_2})/b^8$.
The complement costs at most
$$
       C^s\beta^{24}(C s b^4 e^{-cH})^{1/q_k-1/p_k}
$$
by the difference product, Hölder on the two histories
and conditional Jensen. On the event repeat
[mixing §§1–2](overlap_neutral_decay_mixing_dec24.md)
with (4). The data indicator is common to every flip,
so the same martingale estimate applies. After taking
absolute values in the connection bound discard the
indicator. The two fixed-rate kernels sum as in mixing (4).
This gives $C^s\beta^{14}\exp(CH-c\,d(T_{P_1},T_{P_2})/b^8)$.
The choice of the small multiple proves (2) in full,
including an additional data indicator.

## 3. Actual marginal derivatives

For $s$ entries $F_1,\ldots,F_s$ as above and $D_*$
the diameter of their combined locations, we obtain
$$
 \boxed{\displaystyle
   \|\operatorname{cum}_c(F_1,\ldots,F_s)\|_{q_k}
       \le C^s s!\,\beta^{80}e^{-c D_*/(s b^8)}.}                  \tag{5}
$$
If an entry already has diameter at least $D_*/(4s)$
use the first line of (2) on that entry and (1) on
the others. At order zero one can use $L^{64}$ on
the exceptional entry since $1/64<1/q_k-1/p_k$ for
$k=1,2$. At order one combine $L^{17/8}$ with at most
one further $L^{9/4}$ factor if needed. The remaining
order-zero entries cost only a constant each. If all
individual diameters are smaller and $D_*>0$, join
entries having two locations at distance below $D_*/(4s)$.
This graph is disconnected. A simple path would otherwise
bound the diameter by less than $(2s-1)D_*/(4s)$.
In each product of conditional moments replace each
moment by its two restrictions across a disconnected
split. The cumulant of the replaced moments vanishes.
Use the second line of (2) on a telescoped replacement
and (1) on all other factors with the same Hölder choices.
For $D_*=0$ use (1) alone. The count of
[action (3)](overlap_neutral_decay_action_dec24.md)
and at most $s$ telescoping terms give (5).

Let $\mathcal Z$ be the true retained scalar density
relative to coarse Haar, including the constant
$c_b^{6(N/b)^4}$, and $W_J$ the coefficient of action §2
for $n=2r$ slots. For $k=1,2$ prescribed ordered coarse
derivatives with locations included in $D_*$,
$$
 \boxed{\begin{aligned}
     \|\partial_I\log\mathcal Z\|_{q_k}
         &\le C\beta^{80}e^{-c D_*/b^8},\\
     \|\partial_I W_J\|_{q_k}
         &\le C^n n!\,\beta^{80}e^{-c D_*/((n+2)b^8)} .
 \end{aligned}}                                                       \tag{6}
$$
Indeed for a single derivative use the conditional
expectation of $\partial\log f$ in the first line.
For two use
$$
  \partial_u\partial_v\log\mathcal Z
   =E_c\partial_u\partial_v\log f+
       \operatorname{Cov}_c(\partial_u\log f,\partial_v\log f).
                                                                    \tag{7}
$$
In (3) of action each derivative differentiates one
entry or inserts one additional argument $\partial\log f$
in the cumulant. This follows by expanding the formal
log of the joint moment series. For two derivatives one
may first differentiate the undivided retained coefficients
twice and then expand by this rule on $f>0$.
Indeed at a positive point the rule is formal differentiation
of $f$ times the exponential, and all other contributions
are zero almost everywhere by rotations §3. No differentiation
under an integral of a separately singular ratio is needed.
Use (5) on the resulting lists of length at most $r+2$.
There are at most $(r+2)^2$ derivative choices per matching.
The matching count in action §2 proves (6).

For fixed $n$ the displayed spatial estimates are summable
in the free centers and derivative locations at every
covered width. The large factor $\beta^{80}$ in (6) is
only a bound for controlling spatial tails. It gives no
small coupling expansion by itself.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
