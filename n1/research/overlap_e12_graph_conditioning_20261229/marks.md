# Conditional comparison with a microscopic marked product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

## 1. The two readings

Use [Space](space.md), [Families §§1–2](families.md)
and all inputs and sign conventions of
[Chain §§1–2](../overlap_e12_physical_draw_actions_20261229/chain.md).
Use the successive limits on the selected tail.
Consider one deterministic elementary stack $K$,
a fixed resolved graph $x$, a smooth compact joint
profile and a physical polynomial list $I$. Include
the distinguished spin profile in the test. Work
first on tensor tests with the measured positions
first. Write $p$ for their parity. Include the
usual sign for returning to the requested order.
Take $\alpha=L,G$, the signed variations with
primaries $Z_N\mathcal E_1,-Z_N\mathcal E_2$.
Let $L_0\subset I$ denote any subset including the
possibility of the whole list.

Here are two **cutoff** procedures.

1. Use the conditional physical pullback changed
   on the original variables in the **joint**
   elementary integral. Denote by $m_{\alpha,N}(x)$
   the graph density of
   [Marks (4)](../overlap_e12_physical_draw_actions_20261229/marks.md).
   In particular localize by the plateau
   $1-\prod_{i\in L_0}(1-\chi_i(x_i-x_0))$
   before shared substitutions. Include the exact
   elementary and centering changes of
   [Conditional (2)](../overlap_e12_physical_draw_actions_20261229/conditional.md)
   and subtract the jet insertions for the nonempty
   sets disjoint from $L_0$ on the masked profile.
   The physical factor starts at the common $t$.
   The elementary stack and the pure rows start
   at $N$. There is no independently sampled
   elementary factor.
2. Use the physical polynomial list **at $N$**.
   Mark its positions $L_0$ before any transfer, by
   [Marked (1)–(6)](../overlap_adjoint_20261205/overlap_marked_action_dec29.md).
   This uses its connected deletion, earlier
   counterterm changes with the difference of
   indicators, primary incidents and the secondary
   subtraction with the actual complementary
   observation. Use its two calculations for $U_*$
   and $V_J$. Denote their graph densities by
   $a_{*,N}$ and $a_{J,N}$ with this same mark.
   For the original inputs use Marked (8), with
   the gauge sign,
   $$
        a_{L,N}= (Z_N/\beta_*)(a_{*,N}-\lambda_*a_{J,N}),
        \qquad a_{G,N}=-(a_{J,N}+a_{L,N})/q_N .                    \tag{1}
   $$
   In this second procedure insert as a **passive**
   graph multiplier the actual conditional coefficient
   $u_{K,N}=p_{K,N}/v_N$ of
   [Conditioning (2)](conditioning.md). It is
   computed once on the whole elementary list
   from the unvaried graph integrals. Thus this
   procedure uses that particular observed value
   of $x$. Its marked density is
   $(-1)^p u_{K,N}(x)a_{\alpha,N}(x)$.
   The sign moves the odd operation past the
   measurements. In the scalar reading a nonzero
   $u_{K,N}$ already requires even parity.

The two densities are taken relative to the same
probability Haar $dx$. They include their own
original vacuum division. Both empty marks are
zero. Equivalently one may use both readings
relative to the original vacuum graph measure, by
dividing **each** density by $v_N$. Neither procedure
conditions on the value of a retained history.
Use the physical readings of Chain which integrate
the auxiliary history. The stronger norm assertions
for the separate estimates in Families use only
the retained variables allowed there.

## 2. Estimate and limit

Write $\bar a_{\alpha,N}=\int a_{\alpha,N}\,dx$.
At fixed earlier data the following holds for each
fixed $r$ and $P>0$,
$$
 \begin{aligned}
 \|a_{\alpha,N}-\bar a_{\alpha,N}\|_{C^r}
            &\le C_{r,P}a^P,\\
 \|u_{K,N} a_{\alpha,N}-p_{K,N}\bar a_{\alpha,N}\|_{C^r}
            &\le C'_{r,P}a^P.                                    \tag{2}
 \end{aligned}
$$
The first estimate follows from Families §2 items
2–3, using [Weak graph (2)](../overlap_adjoint_20261205/overlap_variation_graph_dec27.md)
as in Marked §3 on the actual sums **before**
taking their limits. There is no attached elementary
path in $a_{\alpha,N}$. The marginal when the graph
is forgotten is exactly $\bar a_{\alpha,N}$. To
obtain the second estimate use
$$
 u_{K,N}(a_{\alpha,N}-\bar a_{\alpha,N})
          + u_{K,N}(1-v_N)\bar a_{\alpha,N}.
$$
Apply the product rule, Conditioning (1)–(3)
and the bounded scalar readings of Marked (6),
(8). Even a polynomial bound at fixed earlier
choices suffices, increasing $P$ in the first
estimate. This is also an estimate for unvaried
polynomial readings in place of the marked ones,
using Graph in Families item 3. The comparison is
with the **finite** measured coefficient. Its own
convergence does not have an arbitrary power rate.

We claim the following agreement for each fixed $r$
on the local observations of Families §1,
$$
 \boxed{\displaystyle
  \lim_{d}\limsup_{N}
       \|m_{\alpha,N}
             -(-1)^p u_{K,N} a_{\alpha,N}\|_{C^r}=0.}              \tag{3}
$$
The inner limit uses the indicated selections at
each period. The same is true for the two vacuum
relative densities. In particular the conclusion
holds on taking any sequence of graph values on
those fixed observations. It is uniform in the
choice of those values. No bound uniform in a
sequence of arbitrary microscopic graphs is used.

To see this let $J(A)$ be the local field and number
insertions of Marks (1)–(3) with their whole
complements and the original shuffles. Put
$$
          T_L=0,\qquad
          T_G=-\sum_{A\cap L_0\ne\varnothing}J(A).
$$
First the joint computation has successive
variation limit $(-1)^p\mathfrak m_K\otimes T_\alpha$
by Marks (2)–(5). It has density convergence by
Families (1). More explicitly one can apply (1)
to the difference with the finite products of
the discrete measured coefficient and the
comparison physical columns at fixed period,
using [Bounds §§1–3](../overlap_e12_physical_draw_actions_20261229/bounds.md).
Use the comparisons on the completed rows and
on the smaller replacement products. For a term
from the transposed graph action use Families §2
item 6. At fixed event levels $q,t$ the new error
in these estimates tends to zero with $N$. The
variation errors tending to zero only with $t$
or $q$ are multiplied by a constant independent
of the event levels. Thus the same order of
choices works. This argument also applies to the
comparison of the actual unvaried density
$p_{K,N}$ with its measured limit $p_K$ by
Conditioning §3.

Separately, by Marked (6)–(8), the successive
limits of $\bar a_{\alpha,N}$ are $T_\alpha$.
The equality of the *local* current used for the
two computations is the detector comparison at
the end of [Current §3](../overlap_adjoint_20261205/overlap_marginal_current_dec27.md).
It is sufficient here. In detail one can first
bound the inner limsup of the difference by the
norm of the difference of the two period limits
on the resolved graph. The first is obtained
using the masked current and the disjoint jets.
The other is the measured density times the
microscopic incident blocks by (2). The two
period readings have the same local limit by
the comparison just stated. This avoids identifying
different finite projections of a null label,
even at a fixed period. Equivalently apply
Families (1) separately to the two sequences
and then use norm equivalence on their common
limiting finite span. The period constant for
this last step is bounded on the fixed observations
of §1 there. This proves (3). The last assertion
uses the uniform $C^r$ bounds on $1/v_N$.

In particular in the second procedure the passive
multiplier can be formed by conditioning on a
sequence of neighborhoods of the graph value in
the original elementary integral. For any nonempty
open neighborhoods shrinking to that value with
diameter tending to zero, the quotient of their
two masses tends to (2) of Conditioning by
continuity and (1) there. In (3) one can even
integrate the difference over any Borel subset
of positive $dx$ measure and divide by its vacuum
mass. The error is at most twice the supremum
in (3), uniformly in that subset. This does not
allow a normalization on an arbitrary signed
spectator of small mean.

## 3. Completing all the marks

With $M$ the marked elementary positions, use
the actual elementary replacements of
[Observations (1)–(5)](../overlap_e12_physical_draw_actions_20261229/observations.md).
For a fixed graph evaluate their **whole**
unvaried densities too, writing
$u_{D_{H,M}K,N}$ and $u_{D_{Y,M}K,N}$ for their
conditional coefficients including the test,
signs and all the unchanged positions. Here $D_H$
replaces each indicated clover in turn by its
equation with the spin profile. $D_Y$ replaces
each indicated ordinary position in turn by its
prescribed clover sum. The new equation belongs
to the one common corrected square.

Let $a_{0,N}$ be the unvaried physical polynomial
density (the unmasked list $I$ at $N$ with its
subtractions). Then the **full** marked densities
in the first procedure, including these elementary
marks, agree in the sense of (3) with
$$
 \begin{aligned}
  L:\quad &(-1)^p u_{K,N} a_{L,N}
                -2d_N\,u_{D_{Y,M}K,N} a_{0,N},\\
  G:\quad &(-1)^p u_{K,N} a_{G,N}
                -2d_N\kappa q_N^{-1}\,u_{D_{H,M}K,N} a_{0,N}.
 \end{aligned}                                                     \tag{4}
$$
Indeed the error of Observations (2) on the
elementary arguments is $O_{t,d}(y^{-1/60})$ in
variation with its prescribed profile bounds.
Apply Families (1), then the unvaried comparison
of [Sewing (2)](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md)
and Bounds, and (2) here on each replaced list.
At increasing period use the same physical
representatives in both readings. For the gauge
stencils and joint graph include their separate
marks by Families §2 items 5–6. These terms vanish
in this norm along the same selection. Take
$-L-q_N G$ for the positive current and apply the
common normalization of
[Action §2](../overlap_e12_physical_draw_actions_20261229/action.md)
after the limit. Multiple incidences are recovered
by inclusion and exclusion as in Marks §4.

In (4) the multiplier of the microscopic physical
mark is passive, even for the gauge operation.
One cannot read a derivative of that multiplier
as the elementary operation. On the two-position
clover and ordinary test of Action §1 the unvaried
elementary reading has odd parity and vanishes
identically. Its derivative as a function of the
graph also vanishes. Yet the two single marks have
opposite nonzero current readings. Their terms
in (4) use two *different* unvaried replacement
lists of even parity.

The estimates extend by the absolutely summable
Fourier tests and square tails of Bounds §§2–3
on each fixed graph as in Conditioning §3. A
joint Borel coefficient is paired with the
densities **after** differentiation. For example
an integrable multiplier on the graph costs its
$L^1(dx)$ norm times the corresponding supremum.
If a deterministic row itself is selected with
a discontinuous coefficient, no derivative of
that selected function is asserted. The weak
graph action is on the original joint test as
in Families. The formulas concern completed
actions in this scheme. They supply no change
of the bare equations or of the collision rules.
