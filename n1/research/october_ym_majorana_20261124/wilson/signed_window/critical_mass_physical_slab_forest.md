# Full oriented gauge marginal on one physical time slab over a finite forest

In the [single-antiperiodic Wilson sea](critical_mass_physical_electric_local_variation.md) choose any fixed finite nonempty set $E$ of distinct spatial bonds that contains no cycle. Write $q=|E|$. Observe all fundamental links of $E$ at both endpoints of one temporal step and the temporal link at every vertex of $E$ during that step. Their full normalized signed marginal has

$$
  1\le \|\sigma\|_{\rm TV}\le \exp[C_{q,K}\beta^2\log(2+\beta)] .       \tag{1}
$$

Positions, orientations, and the number of connected components are unrestricted. Every bounded joint test of these original links is allowed. In particular the color angles among transported electric plaquettes of a finite spatial star are retained. The bound holds for arbitrary real $m_N\to0$ and yields $N^{-1}\log\|\sigma\|_{\rm TV}\to0$.

**Joint inverse electric weight.** Put $r_j=\lambda_1/\lambda_{2j+1}$ in the original positive kinetic state. For some $\epsilon_q>0$ one has

$$
 \mathbb E_{\rm el}\prod_{a\in E} r_{j_a}^{1+\epsilon_q}
       \le \exp[C_{q,K}\beta^2\log(2+\beta)].                          \tag{2}
$$

Write $h=\max_{a\in E}j_a$. For an integer threshold $J<h$ use the union $S_J$ of the connected components in the graph of all bonds of spin greater than $J$ that contain at least one bond of $E$. There are at most $q$ such components. Every high member of $E$ is in the union. The component clipping inequality (3) of [the one-bond calculation](critical_mass_physical_electric_local_variation.md) applies to this union: cut interactions incident to the union's vertices at cost $e^{C\beta |S_J|}$, hold all boundary representations fixed, and simultaneously cap every internal high spin. Distinct high components share no vertex. A low bond joining two such components keeps its own two endpoint factors and kinetic weight, so the same local singlet polygons and multiplicity bound apply without change. The number of possible unions of size $s$ is bounded by $C_q^s$, since each component has a prescribed root among at most $q$ marks, and its connected shapes have a geometric bound.

Start at one endpoint of a marked edge of maximal spin $h$ and traverse its tree of high **marked** edges away from that edge. The Gauss polygon at the starting endpoint bounds $h$ by two plus the sum of all its other incident spins. Substitute the same bound at the far endpoint of each outward high marked edge. A finite forest makes these substitutions terminate after visiting at most $q+1$ distinct vertices. Each unmarked edge appears at most twice in the final sum. Low stopped edges contribute at most $6(q+1)J$, and Gauss-site Fock spins at most $2(q+1)$. Every unmarked high edge that does appear belongs to $S_J$. Subtracting $J$ on the at most $6(q+1)$ contributing unmarked edges therefore gives

$$
 U=\sum_{a\in S_J\setminus E}(j_a-J)\ge h/2-C_q(J+1).                \tag{3}
$$

Choose $0<\theta\ll 1$ depending on $q$. At $h\ge C_{q,K}\beta^2$ the same levels $J$ of spacing $D=\lceil A_q(\beta+\log(2+h))\rceil$ between $\theta h$ and $2\theta h$ give $|S_{J+D}|\ge |S_J|/2$ for some $J$, since the union is nested, nonempty and of size at most $3N^3$. Thus $U\ge D(s/2-q)$. For $s\le4q$ use (3) instead; $D/h\to0$. It follows that $U\ge c_q Ds$. At a specified eligible level multiply the exact union clipping probability by $\prod_{a\in E}r_{j_a}^{1+\epsilon_q}$. Bound all factors of low marked bonds by the supremum over $j\le J$; these labels need not be specified for the event. For each high mark the single clipped kinetic ratio cancels one power of $r_{j_a}$. The logarithm of the remaining marked factors, including each original capped denominator, is at most

$$
        2h\log(h/\beta)[q\epsilon_q+2q(1+\epsilon_q)\theta+o(1)] .   \tag{4}
$$

This follows from $\log r_j\le\beta+(2j+1)\log_+(2(2j+1)/\beta)$ as before. Take $q\epsilon_q<1/16$, then take $\theta$ so small that the bracket is below $1/8$ and $h/2-C_q(J+1)>h/3$ eventually. The unmarked clipping factors contribute at most $-2\log(4J/\beta)(U-s/2)$. By (3) and $U\ge c_q Ds$ this pays (4), the component entropy $C\beta s+C\sum_{a\in S_J}\log(2+j_a)$, and leaves $-c_q h\log(h/\beta)-C_1s-U$ for any fixed $C_1$, on increasing $A_q$ and $N$. The summation over levels and at most $q$ specified high marked labels costs at most $(2+2h)^{q+1}$. The other half-integer excess labels cost at most $C^s$ using $e^{-U}$. Summing over anchored unions proves summability of the entire upper tail. The low region $h<C_{q,K}\beta^2$ satisfies (2) by the same Bessel series bound directly.

**Recovering arbitrary temporal and spatial links.** Haar-average a bounded real or complex test over the vertex gauge transformations at the two slices. Its support is preserved and its original signed expectation is unchanged. On this open one-step segment choose a temporal gauge, so that its temporal links become identity. The invariant test becomes a bounded function $f(x,y)$ of the two spatial $E$-link assignments in that common gauge frame. The original neutral Gauss projections at the outer cuts restore the full original integral, including the temporal seam if the cut was originally placed there. This is the original midpoint electric-kernel construction with a bounded gauge coefficient; it uses only the ordinary time trace. The other spatial bonds still carry their unmarked central convolution $K_{\rm out}$.

On $L^2(SU(2)^q)$ the kernel $k_E(x,y) f(x,y)$ is bounded in operator norm by $\|f\|_\infty\lambda_1^q$, by the Schur test on the positive product of the $q$ true Wilson kernels. Here $x,y$ may enter the test in any correlated manner. Its tensor product with $K_{\rm out}$ is consequently bounded as a bilinear form by Cauchy–Schwarz with $\|f\|_\infty\lambda_1^q(I_E\otimes K_{\rm out})$ on either side. The original positive slice factors are unchanged on the two ends; congruence by them and compression to physical states preserve this bilinear estimate. In the trace against the remaining positive time steps it follows that

$$
 |\langle f\rangle|\le \|f\|_\infty
             \mathbb E_{\rm el}\prod_{a\in E}r_{j_a}.                 \tag{5}
$$

Indeed in the electric representation the comparison replaces precisely $K_E$ by $\lambda_1^q I_E$ on this one step. Spectrally truncate the positive relative multiplier $\prod r_{j_a}$ and increase the cutoff. The resulting modified kernels converge strongly, remain uniformly bounded in unnormalized operator norm, and the remaining physical thermal steps are trace class. Their normalized traces therefore tend to the right side of (5). Equation (2) followed by Hölder gives (1) for the full link marginal. No positivity of a two-slice coordinate density is assumed.
