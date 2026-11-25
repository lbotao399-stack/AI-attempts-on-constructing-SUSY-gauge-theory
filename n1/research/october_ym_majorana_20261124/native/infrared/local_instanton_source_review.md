# Independent localized instanton review and vanishing source strengths

Reviewed and signed by OpenAI Codex for Li Botao, 2026-11-24. I accept [the localized fixed-charge lower estimate](local_instanton_source.md) against the genuine unconditioned massless vacuum. In the [original relative site resolvent identity](../../../../local_sector_comparison.md) the commutator of the two fine lifted operators across the exterior identification is bounded and supported at both ends in the fixed thickening. Testing its two gapped legs separately on the site supports at $x,y$ gives exponential decay in the **sum** of their distances from the changed links, including different bundles. If one endpoint is in the thickening, the individual off-diagonal site bounds suffice. For $w_x=e^{-\mu d(x,x_0)}$ the doubly divided difference $J=w^{-1}C(D_0-D_1)w^{-1}$ then has uniformly summable entries for fixed implantation box and small $\mu$. Its trace norm bounds the exterior norm of its skew Gaussian. Expansion in complementary principal Pfaffians gives exactly the source rows $w$ and introduces no inverse at a massless kernel. The site contact is the same constant skew Gaussian in these output rows under both configurations, up to the common source convention; its exterior multiplication is bounded uniformly because $\sum_xw_x^2$ is bounded. The gapped heat ratio from the same reference is bounded by $e^{C_D}$ for all pairs of admissible configurations differing only on the fixed links, with no path of admissible fields between the two sectors.

The collar-first tree fixes independent Haar variables. In its small-plaquette chart, multiplication on the affected coordinate group links by the fixed tree-gauged template is injective and preserves Haar; its inverse is the opposite group translation on these same coordinates. The native unshifted charge density is finite range. Its changed integral depends on finitely many links, agrees with the template difference at zero local field, and is an integer, so the index increment $k$ persists in the good box. The native gauge-action difference also has a uniform summable tail independently of the unmarked exterior, by exponential transport locality. Finite-range truncation and the subsequent small-box continuity at fixed radii give action excess at most $8\pi^2|k|+C_k\epsilon$. For full clarity, the convergence of the native action on the fixed smooth truncated BPST template follows from [its actual sampled action estimate](../../../../smooth_gauge_force.md); changing the plaquette corner only alters the positive filtered term which obeys the same vanishing bound. Each local input box has vacuum probability tending to one by the true fine plaquette moment. Taking the mesh limit before $\epsilon\downarrow0$ keeps the very same test $w$ and denominator.

**Two-sided comparison of the complete local source.** For any two fields in the local comparison, let $P_i$ denote the entire original physical polynomial on $wB_i$, including its heat factor. If $0<t\le1$ is its exterior radius, then
$$
 \big|\log \|P_0\|_t-\log \|P_1\|_t\big|
                  \le C_D(1+|\log t|)^5 .                             \tag{1}
$$
Both norms are positive at each finite cutoff: these rows are injective on every kernel since $w$ is invertible and the native lift $\not D+2B^\dagger B$ has a gap. For the site polynomial write $Q_i(\eta)$ for its Gaussian Berezin integral in the finite site variables $\chi$ with source coupling $\eta^T w\chi$ and no heat factor. The change of site skew matrix $C(D_0-D_1)=wJw$ therefore acts on all coefficients by the exterior differential operator $\exp[\pm\tfrac12\partial_\eta^T J\partial_\eta]$, with sign determined by the common ordered-source convention. This follows by expanding the skew quadratic exponential under the integral and replacing each $(w\chi)_i$ by its Grassmann derivative, in the same order. A unitary change of external coordinates reduces $J$ to skew two-coordinate blocks of amplitudes $s_j$. In that basis each factor is identity plus or minus $s_j$ times the contraction deleting one pair. Its operator norm at radius $t$ is at most $1+s_j/t$, since each deleted variable costs $t^{-1/2}$. The inverse operator has the same bound, so the two site norms compare in both directions by $\prod_j(1+s_j/t)$.

There is a volume-independent counting bound $\#\{j:s_j>u\}\le C_D[1+\log^+(C_D/u)]^4$. Indeed the entries of $J$ obey $C_D e^{-c'[d(x,x_0)+d(y,x_0)]}$. Truncating to endpoints at distance $R$ about $x_0$ gives rank at most $C(1+R)^4$ and operator-norm remainder at most $C_D e^{-c''R}$ by summing the entry tails. This proves the count and also $\|J\|\le C_D$. Therefore
$$
 \sum_j\log(1+s_j/t)
  \le C_D\int_0^{C_D}
       \frac{[1+\log^+(C_D/u)]^4}{t+u}\,du
  \le C'_D(1+|\log t|)^5 .
$$
The site-to-physical contact is exterior multiplication by a finite skew Gaussian of trace norm $C\sum_xw_x^2$, with the inverse obtained by reversing its sign. Its operator norms at radius $t$ are at most $e^{C t\sum_xw_x^2}$. Restoring this factor and the bounded relative gapped heat factors proves (1).

In particular the original lower bound remains true for the same predetermined $w$ at any vanishing strength $t_N$ satisfying $g^2(1+|\log t_N|)^5\to0$, namely
$$
 \liminf_{N\to\infty}g^2\log
 \frac{\displaystyle\int_{q=k}e^{-S_g/g^2}
           \mathcal W(\not D_f+t_N B^\dagger w^2 B)\,dH}{Z_0(g)}
                    \ge-8\pi^2|k| .
$$
Apply (1) on the same implant image and use $\|P_0\|_{t_N}\ge\mathcal W(\not D_f[U_0])$, its vacuum coefficient. The local comparison constant is fixed before the lattice limit, so its log cost disappears at the prescribed speed. The mesh can then be refined through any templates needed to send the fixed tolerance to zero.
