# Joint coefficients with an absolute rate in block distance

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15, C17 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the comparison at scale $b$](overlap_growing_pins_scale_dec24.md)
through **9f2546d7c3848f877fbd4f3971b8db75894a4cbf**.
Use only the original $\Pi=0$ or the stated positive additions,
$P=0$, $M=\varnothing$. Write $p=p_\varnothing$ and
$Z=Z_\varnothing$ for this choice of $\Pi$.

## 1. Full fine and retained coefficients

Use the external matrix $F$ and the contact $B_0$ from
[paths §1](overlap_growing_pins_paths_dec24.md). In addition
allow at most $K_1$ extra rows per $b$-cell, each of Euclidean
norm at most $K_1/\sqrt b$ and supported in that cell, with
no extra contact. Assign its root to each such row. These
rows may depend measurably on the links. Constants may depend
on the fixed $K_1$. Use the enlarged column $\theta$ and
corresponding zero extension of $B_0$ where applicable.
The joint polynomial and the comparison quadratic are
$$
 \mathcal P=e^{\theta^T B_0\theta/2}\mathcal Z_\varnothing(F^T\theta),
 \qquad K_s=B_0+F G_s F^T .
$$
For any $n$ distinct slots $J$, $n$ even, with minimum total
pairing distance $D(J)$ in fine graph steps, one has
$$
 \boxed{\begin{aligned}
 Z^{-1}\int |[\theta_J]\mathcal P|\,d\mu_\beta
       &\le C^n e^{-cD(J)/b},\\
 Z^{-1}\int |[\theta_J]\mathcal P-p\operatorname{Pf}(K_s)_J|
                   \,d\mu_\beta
       &\le C^n e^{-cD(J)/b-c\beta^{3/4}/b^4}.
 \end{aligned}}                                                       \tag{1}
$$
The total variation assertion of
[distance §3](overlap_growing_pins_distance_dec24.md) applies
with this rate. The estimates use the same original thermal
law for $0\le m\le1$. We now check the changes in both factors
of the path proof.

## 2. The direct coefficient at a specified set of ends

Use the cubes of side $b$, one for each physical $b$-cell,
in distance §1. In the two-cube estimate use (5) of scale
with the distance to the second cube truncated by minimum
fine distance, now at exponent $\delta_0/b$. The charge
commutes with $T_s$. All external rows are supported in
their own cubes. The norms of the rows of $F T_s^{-1/2}$
are bounded by a constant except possibly for fine tags at
sites of $\widehat B$, where the bound is $\sqrt b$.
For $J_0$ a subset of the ends let $h(J_0)$ count those
exceptional fine slots in $J_0$. The same exterior product
proof, now at radius $\exp(\delta_0/2)$ with the row bounds
kept separately, gives
$$
 |\operatorname{Pf}(K_s)_{J_0}|
       \le C^{|J_0|} e^{-\delta_0 D(J_0)/(2b)} b^{h(J_0)/2}.          \tag{2}
$$
Indeed the relevant block norms of the middle operator on
that circle are at most $C e^{-\delta_0 r/2}$ at cube
distance $r$, and the least possible exponent is at least
$D(J_0)/b-2|J_0|$. No loss per unit distance depends on
the width.

## 3. The rough pair sum

In paths (1)–(3) replace $B$ by $\widehat B$ and replace
the restriction map $I$ by $b^{-1/2}$ times restriction.
The inverse is now $G_s$, and deleting a set $S$ of
visited pairs produces the scalar
$$
             \operatorname{Pf}\big(C[L_b+\Pi+b^{-1}P_S]\big)
$$
by exactly the same Berezin identity. It is bounded by
the unit site tests on their sites by monotonicity.
By (2) and the weighted inverse of scale §3, each open
matching edge has a deterministic bound
$C b e^{-c d(u,v)/b}$. For the latter assertion conjugate
by distance to one support, using the row norms of $F$,
the scaled restriction, and loss at most $8b$ fine steps
between supports and assigned sites. At half the exponent
each row sum is at most $C b^5$.

Consider a family with $q$ visited pairs and remaining
external set $J_0$. The last factor of (2) is bounded by
$$
 \prod_{u\in J_0\ \mathrm{fine\ slots}}
       (1+\sqrt b\,\mathbf1_{\{u\ \mathrm{over}\ \widehat B\}}).
$$
In its expansion take $h$ fine slots. They and the $q$
visited pairs must all lie over $\widehat B$. A given
site is counted at most eighteen times, even if both lists
use it. With this combined list the greedy argument of
[integral (5)](overlap_growing_pins_integral_dec24.md)
and scale §1 gives the following bound on the integrated
scalar including these indicators, divided by $Z$:
$$
              A^q e^{-c_1\beta^{3/4}(q+h)/b^4}.                    \tag{3}
$$
This costs $A^q$ since only the visited pairs insert masses.
The sum over the $h$ choices, including their weights, then
costs at most
$(1+\sqrt b e^{-c_1\beta^{3/4}/b^4})^n\le2^n$.
For $q=0$ this proves the integrated direct estimate.
For $q\ge1$ retain half the open-edge exponent for the
total distance and use the other half for summation as
in distance §2. After extracting $C^n e^{-cD(J)/b}$ the
remaining series is bounded by
$$
 \sum_{\substack{q\ge1\\\mathrm{visited\ pair\ counts}}}
   [2 A\max(1,C_2 b^5)^2 e^{-c_1\beta^{3/4}/b^4}]^q
       \le e^{-c_3\beta^{3/4}/b^4}.
$$
This proves both lines of (1).

## 4. A joint rough test

The first line of (1) continues to hold with the factor
$$
         \prod_{f\in F_0\ \mathrm{faces}}
                  \big(\mathbf1_{\{E_f\ge\tau\}}e^{c'/s_f}\big)
$$
inside the integral and the additional factor
$e^{-\beta^{3/4}|F_0|/2}$ on the right, for every specified
set of distinct faces $F_0$. Here $2c'$ is at most the $c$
of integral (1). Indeed, in (3) use Cauchy–Schwarz in the
positive measure of the visited-pair scalar. The doubled
face test uses integral (1) and the other factor uses
(3) without the face test. This halves $c_1$ and leaves
the sums convergent. It also proves the corresponding
statement for the error in the second line of (1), with
decreased constants. The sets may overlap the witnesses.
At fixed threshold $\tau_0>0$ below $s_*$ one can instead
use the fixed-threshold part of integral §4 on the first
factor and retain $e^{-c_{\tau_0}\beta |F_0|/2}$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
