# Local gauge averages alongside both resolutions of fermionic sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [matching (12)–(13)](overlap_division_matching_dec25.md)
through **13e774df19b28d0e58e9ef1354460de1fb0d8aed**
and [gauge (1)–(6)](overlap_division_gauge_dec24.md),
blob **92b4963a0321396d236d9174499722f4d308d2a5**.
Keep the bounded gauge readings of
[the two physical steps (2)–(3)](overlap_full_activities_sources_dec24.md).
These are readings on the actual original links.
Any fixed number of ternary lifts of a fixed
smooth gauge stencil still has uniformly bounded
size and the required six derivatives.

## 1. Stopping the additional gauge marks

Take (1) of gauge with $P_N$ bounded uniformly,
including the common compact support and fixed
stencil radius. Use the full exponential in the
commuting labels, whose sum of radii is at most
a fixed $R_g$. We first take it small as in
gauge §2. Use any $1\le t\le t(N)$ of combined
(1), and the observations $\mathcal A_t$ of
[birth (1)–(2)](overlap_division_birth_dec25.md).
Denote by $F_t^Y$ the normalized integral of
the product, with elementary sources absent,
and by $m_j$ the unmarked expectation in gauge
§3. Then
$$
 \boxed{\displaystyle
   \left\| F_t^Y-
       \exp\left(\sum_{\substack{j\\\mathrm{gauge\ sources}}}
                        \zeta_j m_j\right) F_t\right\|
                \le C_{B,R_g} L^{-N/5}.}                           \tag{1}
$$
The norm is the joint physical coefficient
sum on the two lists. The proof also works
with any bounded linear observation chosen
from the links and tags at $t$ with operator
bound (2) of birth. For (1) one integrates
the finer gauge arguments first.

Indeed up to $t$ there are only gauge
sources, so gauge (2) gives
$$
        |E_t|_t\le C R_g L^{-(4-\alpha)t-(29/10)(N-t)} .
$$
The gauge scalar of degree at least two
from the completed steps costs at most
$C_B R_g^2 L^{-\alpha N}$ by gauge (3).
Keep the degree-one scalar, including its
initial constant, for the moment. With
the gauge scalars removed use the two
terminal arrays at $t$ with and without
$E_t$. Use the distinguished-entry estimate
of gauge (5), with the occupied Hilbert
norm at $t$ and [target (3)–(4)](overlap_division_target_dec24.md).
After the operator (2) of birth the cost
of the difference in the physical vacuum
units is at most
$$
   C e^{C(1+x_t+w_0)V_t} V_t R_g
                         L^{-(4-\alpha)t-(29/10)(N-t)}.             \tag{2}
$$
For $m_j$ use the empty observation first,
with norm one, and no other labels. The
discrepancy of the stopped degree-one scalar
from $\sum_j\zeta_j m_j$ (sum on the gauge
labels) costs at most (2), by equality of
the full integral on this degree. This uses
the actual vacuum at zero sources including
the integration below $t$. Apply
$\|e^U-1\|\le\|U\|e^{\|U\|}$ on the residual
scalar. The absolute cost of the unperturbed
observation after that stop is at most the
same exponential as in (2), by retained (4)
and birth (2). Since $\alpha=2/5$, $t\le N/4$
and the combined exponentials and $V_t$ fit
[combined (2)](overlap_division_combined_dec25.md)
after increasing its constant, the resulting
error satisfies (1). To restore uncentered
sources use $|m_j|\le C_B$. Fixed larger
$R_g$ are also allowed after increasing the
onset: in gauge (2) the entire gauge envelope
has a factor $L^{-(4-\alpha)j-(29/10)(N-j)}$
at every step $j\ge t$. Thus its smallness
condition holds for every such $R_g$ once
$N$ is large enough. At the initial bare
step the test is just
$O(R_g L^{-(4-\alpha)N})$.

## 2. The fully mixed estimate

At every history,
$$
 \left\|\exp\left(\sum_{\substack{j\\\mathrm{gauge\ sources}}}
                                        \zeta_j Y_j\right)\right\|
                                         \le e^{C_B R_g}.
$$
Thus for the remainder in combined (5)
one can use this factor directly before
averaging. On the leading measure include
it in the coefficient observations of
[forest (3)–(4)](overlap_division_forest_dec25.md)
since they are still invariant. Hence
on the actual noisy paths the normalized
joint integral $F_t^{Y,\rm joint}$ satisfies
$$
 \left\|F_t^{Y,\rm joint}-H_J F_N^Y\right\|
       \le C_{B,R_g,R}
          \big\{a^\varepsilon+L^{-N/5}+L^{-(t-1)/40}\big\}.          \tag{3}
$$
Here $F_N^Y$ uses the **same** microscopic
gauge readings together with the original
renormalized current and pair insertions.
Use (1), matching (12) and gauge (6)
restored with the same means. The onset
for (3) includes the inequality following
matching (12) at this $t$. Take $t\to\infty$
on the chosen sequence. Forest (4) also
holds at each depth with the product
observation before applying (1), with
the constant $e^{C_B R_g}$ in that error.

The full norm in (3) uses the physical
radii for all lists, including arbitrary
fixed elementary and gauge radii and the
small current and pair radius of scalar §3.
At half radii the degree tail starting at
$l$ gains $2^{-l}$ by absolute summation.
For ordinary commuting variables one may
use distinct copies with weights divided by
the number of copies and then pass to their
power series. Indeed the coefficient on a
fixed collection of copies is its multilinear
derivative and the number of $k$-subsets
divided by the $k$th power of the copy
count tends to $1/k!$. The uniform tail
just given permits the limit.

Equation (3) has the same leading volume
question as matching (13). For arbitrary
bounded link tests one can multiply the
**error** in combined (5) directly. The
distinguished-entry estimate (2) requires
the indicated local gauge inputs and an
observation at the stop. It was not applied
to arbitrary nonsmooth probes at finer
resolutions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
