# Classical stationary recursion, gauge-completed covariance, and continuum symbol jets

Self-contained proofs of the all-depth degree-four classical stationary action matching, one-loop gauge kinetic increment, joint link-frame precision and weighted inverse regularity, conditional covariance endpoint factorization, and fine-annulus vector/ghost continuum comparison symbol jets for pure lattice gauge theory on arbitrary admitted four-tori.

We adopt the compact group $G \subset \operatorname{U}(d_{\mathrm{rep}})$, simple real Lie algebra $\mathfrak{g}$ with invariant metric $\langle X, Y \rangle = -\frac{1}{d_{\mathrm{rep}}} \operatorname{tr}(X Y)$ and adjoint Casimir $-\operatorname{tr}_{\mathfrak{g}}(\operatorname{ad} Y \, \operatorname{ad} Z) = C_A \langle Y, Z \rangle$ ($d_{\mathrm{rep}} = 2, \dim \mathfrak{g} = 3, C_A = 8$ for $\operatorname{SU}(2)$; $d_{\mathrm{rep}} = 3, \dim \mathfrak{g} = 8, C_A = 18$ for $\operatorname{SU}(3)$), and the multi-scale linear blocking operators $(H_g, \ell_U, K, Q_1, Q_r, A_0, A_{\mathrm{tr}}, T, \Psi)$ of `wilson_linear_flow.md` §§1–6, with one-step ratio $L = L_m$ (odd, $\ge 3$), $\mu := L^{-1}$, smoothing transition $J = J_m \to J' = J_{m-1} \in \{J, J - 1\}$ ($J \ge 4$), block-noise stiffness $\kappa > 0$, and admitted coarse torus period $R = n_s \ge 2 J + 10$.

**Cross-reference notation dictionary:**
- Classical cubic and quartic curvature arrays: written $r_3, r_4$ (or $T_{3,s}, T_{4,s}$) with gauge-invariant action functionals $\mathcal{C}_3 r_3, \mathcal{C}_4 r_4$; one-loop quadratic curvature remainder: $r_2$ (or $r_{2,s}$) with functional $\mathcal{C}_2 r_2$.
- Period-limit one-loop gauge kinetic increment: written $u_{g,s}$ (denoted $\alpha$ in the one-step loop decomposition $u_{g,s} A'_{\mathrm{base}} + \mathcal{C}_2 r'_2$, whereas some companion files denote the block-noise stiffness $\kappa$ by $\alpha$).
- Plaquette chord price $s(U) = \frac{1}{2} r(U)^2 = 1 - \frac{1}{d_{\mathrm{rep}}} \operatorname{Re} \operatorname{tr}(U)$ vs. scale resolution index $s$ (or $m$).

---

## 1. All-depth degree-four classical stationary recursion

### 1.1. Covariant curvature path arrays and statement of the recursion (9.1)–(9.4)

For $n \in \{2, 3, 4\}$, a relative placement label $\gamma$ on the lattice cover $\mathbb{Z}^4$ specifies $n$ positively oriented plaquettes $(p_1, \dots, p_n)$ up to common translation, transport paths $(\gamma_1, \dots, \gamma_n)$ from a common base vertex to the initial corners of $p_1, \dots, p_n$ (including any orientation-conversion edges), and an $\operatorname{Ad}(G)$-invariant multilinear color tensor $t_\gamma \in \big((\mathfrak{g}^*)^{\otimes n}\big)^G$ chosen from a fixed finite orthonormal basis (retaining **all** invariant tensors of $\mathfrak{g}$, including in particular the symmetric cubic tensor $d_{abc}$ alongside $f_{abc}$ when $G = \operatorname{SU}(3)$). Summing over common translations defines the gauge-invariant functional $\mathcal{C}_n r_n(U)$ with summands
$$
r_{n,\gamma} \, t_\gamma\!\left(\bigotimes_{i=1}^n \operatorname{Ad}(U(\gamma_i)) k(U_{p_i})\right). \tag{9.1}
$$
For decay rate $\sigma > 0$ and fixed prescribed moment integer $s_{\mathrm{path}} \ge 4$, define the anchored path norm
$$
\|r_n\|_{\sigma, s_{\mathrm{path}}} := \max_{1 \le i \le n} \sup_{p_i} \sum_{\gamma : p_i \text{ fixed}} |r_{n,\gamma}| \, \mathrm{e}^{\sigma l_\gamma} (1 + l_\gamma)^{s_{\mathrm{path}}}, \tag{9.2}
$$
where $l_\gamma$ counts every transport edge and plaquette perimeter edge (4 edges per plaquette) in native lattice units. On a periodic torus of side $R$ (or $R L$), torus evaluation identifies site coordinates modulo the period while retaining lifted paths, windings, and true cover lengths $l_\gamma$. When constructing $\mathcal{C}_n r_n$ from a translation-invariant Fourier tensor at relative initial vertices $(x_1, \dots, x_{n-1}, 0)$, shortest cover paths from $0$ to $x_i$ satisfy
$$
l_\gamma \le C_n \left(1 + \sum_{i=1}^{n-1} |x_i|_1\right), \tag{9.3}
$$
and averaging the complete path-labeled terms over $H$ enforces exact hypercubic symmetry.

**Theorem 1.1 (All-depth degree-four classical matching and one-loop propagation; Theorem 9.1).** *At each smoothing index $j$, there exist path decay widths $\sigma_j > 0$, classical norm caps $R_{3,*}(j), R_{4,*}(j) > 0$, stage constants $C_j > 0$, and an odd ratio threshold $L_*(j) \ge L_{\min}(j)$, all chosen **before** choosing $L$, such that for every step $J \to J' \in \{J, J - 1\}$ with odd $L \ge L_*(J)$:*
1. *Classical degree-four recursion:* At the bare Wilson cutoff $N$, there exist $H$-symmetric arrays $r_{3,N}, r_{4,N}$ with $\|r_{n,N}\|_{\sigma_{J_N}, s_{\mathrm{path}}} \le R_{n,*}(J_N)$ ($n = 3, 4$) such that $A_{\mathrm{base}}(U) + \mathcal{C}_3 r_{3,N}(U) + \mathcal{C}_4 r_{4,N}(U)$ agrees with the bare Wilson action $A_W(U) = \sum_p s(U_p)$ through Taylor degree four at $U = I$. Inductively, if $S_{\mathrm{loc}}(U) = A_{\mathrm{base}}(U) + \mathcal{C}_3 r_3(U) + \mathcal{C}_4 r_4(U)$ satisfies $\|r_n\|_{\sigma_J, s_{\mathrm{path}}} \le R_{n,*}(J)$, then on **every** admitted torus ($R \ge 2 J + 10$), the stationary value $A_{\mathrm{block}}(U(a(B)), B)$ of the unmasked block action $A_{\mathrm{block}}(U, B) = S_{\mathrm{loc}}(U) + \kappa \sum_b s(\mathrm{e}^{B_b} Q_b(U)^{-1})$ agrees in its translation-summed Taylor kernels in $B$ through degree four with $A'_{\mathrm{base}}(\mathrm{e}^B) + \mathcal{C}_3 r'_3(\mathrm{e}^B) + \mathcal{C}_4 r'_4(\mathrm{e}^B)$, for universal $H$-symmetric output arrays satisfying $\|r'_n\|_{\sigma_{J'}, s_{\mathrm{path}}} \le R_{n,*}(J')$ ($n = 3, 4$).
2. *One-loop kinetic increment and remainder contraction:* Let $r_2$ be an $H$-symmetric input loop array whose Fourier curvature symbol vanishes with its first momentum derivatives at zero momentum ($h_{\mathrm{loop}}(0) = 0$, $D_\xi h_{\mathrm{loop}}(0) = 0$) and satisfies $\|r_2\|_{\sigma_J, s_{\mathrm{path}}} \le \Upsilon$ ($\Upsilon \ge 1$; at the bare scale $r_{2,N} = 0$). Let $\mathcal{W}_{\mathrm{loop}}(B)$ be the quadratic Taylor functional in $B$ of
   $$
   (\mathcal{C}_2 r_2)\big(U(a(B))\big) + \frac{1}{2} \operatorname{Tr} \log \partial_a^2 A_{\mathrm{block}}\big(U(a(B)), B\big) - \log j_H\big(a(B)\big),
   $$
   *where $\partial_a^2 A_{\mathrm{block}}$ is the active tree-slice Hessian in $U_e = \mathrm{e}^{a_e} \bar{V}_e$ at fixed $B$, and $j_H(a)$ is the product of exponential-chart Haar densities on the non-tree slice. As $R = n_s \to \infty$ at fixed $L$, $\mathcal{W}_{\mathrm{loop}}(B)$ converges to the degree-two part of $u_{g,s} A'_{\mathrm{base}}(\mathrm{e}^B) + \mathcal{C}_2 r'_2(\mathrm{e}^B)$, where $|u_{g,s} + \frac{11 C_A}{24\pi^2} \log L| \le C_J$ (with $C_J$ independent of $L$ and $\Upsilon$), $r'_2$ has vanishing value and first momentum derivatives at zero momentum, and*
   $$
   \|r'_2\|_{\sigma_{J'}, s_{\mathrm{path}}} \le C_J L^4 + C_J L^{-2} \Upsilon. \tag{9.4}
   $$
   *In particular, on a fixed-index trajectory ($J' = J$) with $C_J L^{-2} \le 1/2$, the loop radius $\Upsilon := \max(1, 2 C_J L^4)$ is preserved across all depths ($\|r_{2,s}\|_{\sigma_J, s_{\mathrm{path}}} \le \Upsilon$ for all $s \le N$ starting from $r_{2,N} = 0$). On the real momentum mesh of every admitted torus of coarse side $n_s$, the per-site quadratic Hessian discrepancy on unit-amplitude plane waves is bounded by $\le C_L \Upsilon \mathrm{e}^{-c_L n_s}$.*

### 1.2. Joint stationary formulation and second-order stationary shift $v_2 = -Q_0^{-1} D_x P_3(v_B, B)$ (9.22)

To restore translation covariance before imposing a tree gauge, adjoin an auxiliary coarse frame $\Phi_y \in G$ at every coarse site $y$ and define on $(U, \Phi)$ at fixed $V = \mathrm{e}^B$:
$$
S_{\mathrm{joint}}(U, \Phi; V) := S_{\mathrm{loc}}(U) + \kappa \sum_{b=(y,z)} s(V_b Z_b^{-1}), \qquad Z_b := \Phi_y Q_b(U) \Phi_z^{-1}.
$$
Under a fine gauge transformation $t = (t_x)$, $h_{y,x} \mapsto t_{L y} h_{y,x} t_x^{-1}$, $Q_{(y,z)}(U) \mapsto t_{L y} Q_{(y,z)}(U) t_{L z}^{-1}$, and $\Phi_y \mapsto \Phi_y t_{L y}^{-1}$, leaving $Z_b$ and $S_{\mathrm{joint}}$ strictly fine-gauge invariant. Quotiening $(U, \Phi)$ by fine gauge transformations near the identity sets $\Phi_y = I$ via $t_{L y} := \Phi_y$, and then sets all internal tree links to $I$ via the remaining root-fixing fine gauge transformations, recovering the exact tree-slice variational problem $A_{\mathrm{block}}(U, B)$! Replacing $\Phi_y$ by the weighted-centered coarse frame $\widehat{\Phi}_y := \Phi_y c_y(U)^{-1}$ (where $\widehat{h}_{y,x} = c_y(U) h_{y,x}$ satisfies $\sum_x w(x - L y) \log \widehat{h}_{y,x} = 0$) leaves $h_x := \Phi_y h_{y,x} = \widehat{\Phi}_y \widehat{h}_{y,x}$ and $Z_b = \widehat{\Phi}_y \widehat{Q}_b(U) \widehat{\Phi}_z^{-1}$ unchanged.

Write centered logarithmic coordinates $x = (A, C)$ via $U_e = \mathrm{e}^{A_e}$, $\widehat{\Phi}_y = \mathrm{e}^{C_y}$, and $V_b = \mathrm{e}^{B_b}$. Expand $S_{\mathrm{joint}}(\mathrm{e}^A, \mathrm{e}^C; \mathrm{e}^B) = P_2(x, B) + P_3(x, B) + P_4(x, B) + O(|(x, B)|^5)$ into homogeneous Taylor polynomials of total degrees $2, 3, 4$:
$$
P_2(x, B) = \frac{1}{2} A^t K A + \frac{\kappa}{2} \|B - Q_1 A + d'_0 C\|^2, \qquad q := D_x^2 P_2 = \begin{pmatrix} K + \kappa Q_1^* Q_1 & -\kappa Q_1^* d'_0 \\ -\kappa d'_0{}^* Q_1 & \kappa d'_0{}^* d'_0 \end{pmatrix}.
$$
By `wilson_linear_flow.md` (8.16) and $d'_0{}^* K' = 0$, the vector $v_B := (A_0 B, 0)$ satisfies $D_x P_2(v_B, B) = 0$ and $P_2(v_B, B) = \frac{1}{2} B^t K' B = [A'_{\mathrm{base}}(\mathrm{e}^B)]_2$.

Let $x_*(B)$ be the stationary germ in $(A, C)$ obtained from the tree-slice stationary germ $(U(a(B)), \Phi = I)$ after a fine gauge transformation adjusting its linear term to $v_B$ (possible because both solve $D_x P_2(\cdot, B) = 0$, whose difference lies in $\ker q = \operatorname{ran} R_{\mathrm{tot}}$ by (9.19) in §3.1 below):
$$
x_*(B) = v_B + v_2(B) + v_3(B) + O(|B|^4).
$$
Define the quadratic cubic-force covector $f_B := D_x P_3(v_B, B)$. Differentiating the exact fine-gauge invariance identity $D_x S_{\mathrm{joint}}(x, B) R(x) u = 0$ (where $R(x) u$ is the fine-gauge tangent in centered log coordinates, with $R(0) = R_{\mathrm{tot}}$ from (9.5)) and extracting the degree-two term at $x = v_B$ yields
$$
f_B R_{\mathrm{tot}} u + D_x P_2(v_B, B) \big(D_x R(0)[v_B] u\big) = 0 \quad \Longrightarrow \quad f_B R_{\mathrm{tot}} = 0,
$$
since $D_x P_2(v_B, B) = 0$. Expanding the stationarity equation $D_x S_{\mathrm{joint}}(x_*(B), B) = 0$ at degree two in $B$ gives $q v_2 + f_B = 0$. Now let $Q_0 = q + \mathcal{L}_0^* \mathcal{L}_0 > 0$ be the invertible flat gauge-completed joint Hessian of (9.20) in §3.1 below, where $\mathcal{L}_0 R_{\mathrm{tot}} = G_0 = \Delta + \mu^2 I > 0$ ((9.9)) and $q R_{\mathrm{tot}} = 0$. Testing $Q_0 (Q_0^{-1} f_B) = f_B$ against $R_{\mathrm{tot}} u$ gives
$$
0 = f_B R_{\mathrm{tot}} u = \langle R_{\mathrm{tot}} u, (q + \mathcal{L}_0^* \mathcal{L}_0) Q_0^{-1} f_B \rangle = \langle \mathcal{L}_0 R_{\mathrm{tot}} u, \mathcal{L}_0 Q_0^{-1} f_B \rangle = \langle G_0 u, \mathcal{L}_0 Q_0^{-1} f_B \rangle \quad \forall u.
$$
Since $G_0$ is surjective (invertible), $\mathcal{L}_0 Q_0^{-1} f_B = 0$! Hence $\mathcal{L}_0^* \mathcal{L}_0 (Q_0^{-1} f_B) = 0$, proving that
$$
v_2 = -Q_0^{-1} f_B = -Q_0^{-1} D_x P_3(v_B, B)
$$
solves $q v_2 = -f_B$ exactly (modulo $\operatorname{ran} R_{\mathrm{tot}}$, which $q$ and $f_B$ annihilate)! Substituting $x_*(B) = v_B + v_2 + v_3 + O(B^4)$ into $S_{\mathrm{joint}}(x_*(B), B)$ — noting that every term pairing $v_2$ or $v_3$ with $D_x P_2(v_B, B) = 0$ vanishes — yields the exact degree-three and degree-four stationary output Taylor coefficients
$$
A'_3(B) = P_3(v_B, B), \qquad A'_4(B) = P_4(v_B, B) + f_B^t v_2 + \frac{1}{2} v_2^t q v_2 = P_4(v_B, B) - \frac{1}{2} f_B^t Q_0^{-1} f_B. \tag{9.22}
$$

### 1.3. External plane-wave strip bounds, exchange estimate, and width closure (9.23)–(9.25)

Let $B_p(y) = \mathrm{e}^{\mathrm{i} p \cdot y} b$ be a unit-amplitude coarse plane wave with $|\operatorname{Im} p|_\infty < \eta_J$, where $\eta_J > 0$ is chosen before $L$ small enough that all partial sums of up to four momenta lie inside the analyticity strips of $A_0$ (`wilson_linear_flow.md` §2.1), $Q_0^{-1}$ ((9.21) in §3.1), and $A'_{\mathrm{base}}$, and impose $C \eta_J / L \le \sigma_J / 2$ so fine-path phase growth $\mathrm{e}^{C \eta_J l / L}$ is absorbed by half the input path decay $\mathrm{e}^{-\sigma_J l}$. After factoring out the coarse-cell phase $\mathrm{e}^{\mathrm{i} p \cdot y}$, Theorem 2.1 of `wilson_linear_flow.md` gives on every $C_J$-neighborhood of cell $y$:
- $|(A_0 B_p)_e| \le C_J \mu$ on fine links, and $|(\nabla_f A_0 B_p)| \le C_J \mu^2$ on fine differences (hence linearized plaquette curvature $(d_1 A_0 B_p)_p$ has size $C_J \mu^2$, quadratic plaquette curvature has size $C_J \mu^2$, and degree-$m$ plaquette curvature ($m = 3, 4$) has size $C_J \mu^m$);
- $m$-th transport derivative along a fine path of length $l$ ($1 \le m \le 4$) has size $C_J \mu^m (1 + l)^m \mathrm{e}^{C \eta_J l / L}$.

**Direct terms $P_3(v_B, B)$ and $P_4(v_B, B)$.** Summing relative placements anchored at a single fine plaquette $p$:
- In $A_{\mathrm{base}}(U) = c_d \sum_p s(U_p) + \frac{1}{2} \sum_p |(\ell_U k)_p|^2$: since $D s(I) = 0$ and $k(I) = 0$, every cubic term either contains at least one linearized curvature ($O(\mu^2)$) times a quadratic curvature ($O(\mu^2)$) or two linearized curvatures ($O(\mu^4)$) times one transport derivative ($O(\mu)$), costing $\le C_J \mu^4$ per fine anchor; every quartic term has at least four link factors, costing $\le C_J \mu^4$ per fine anchor.
- In $\mathcal{C}_3 r_3$ ($\|r_3\|_{\sigma_J, s_{\mathrm{path}}} = R_3$): at degree $3$, three linearized curvatures cost $(C_J \mu^2)^3 = C'_J \mu^6$, giving $C_J R_3 \mu^6$ per fine anchor; at degree $4$, either one curvature is quadratic ($O(\mu^2)$) or one transport is differentiated ($O(\mu(1+l))$), costing $\le C_J R_3 \mu^6$ per fine anchor.
- In $\mathcal{C}_4 r_4$ ($\|r_4\|_{\sigma_J, s_{\mathrm{path}}} = R_4$): four linearized curvatures at degree $4$ cost $C_J R_4 \mu^8$ per fine anchor.
Multiplying by the $6 L^4$ fine plaquette anchors per coarse cell ($L^4 \mu^4 = 1$) and adding the $4$ coarse bond penalties per cell — where $\|(A_0 B_p)|_{E(D_b)}\|_\infty \le C_J \mu \implies \|A_0 B_p\|_{2, E(D_b)} \le C_J L^2 \mu = C_J L$, so Lemma 2.1 ((9.11)) and Cauchy estimates on $\|A\|_\infty \le c_J \mu$ bound all cubic and quartic bond derivatives by $C_J$ per bond — gives the per-cell direct bounds
$$
|P_3(v_B, B)|_{\mathrm{cell}} \le C_J (1 + \mu^2 R_3), \qquad |P_4(v_B, B)|_{\mathrm{cell}} \le C_J (1 + \mu^2 R_3 + \mu^4 R_4). \tag{9.23}
$$

**Exchange term $-\frac{1}{2} f_B^t Q_0^{-1} f_B$.** Polarize $f_B$ on two unit coarse waves of momenta $p_1, p_2$ ($q := p_1 + p_2$), obtaining a covector $f(p_1, p_2)$ acting on any joint tangent $v = (a, \chi)$ at momentum $-q$ normalized by $\|v\|_{\mathcal{M}(-\operatorname{Re} q)} = 1$ (see (9.17) in §3.1). Writing $a_r^{\mathrm{full}} = \mathrm{e}^{-\mathrm{i} q \cdot r / L} v_a(r)$ ($r \in \mathcal{R}_L$), $\|v\|_{\mathcal{M}(-\operatorname{Re} q)} \le 1$ gives $\sum_{r \in \mathcal{R}_L} \mu^2 |a_r^{\mathrm{full}}|^2 \le C$ and $\sum_{r \in \mathcal{R}_L} |(d_1 a)_r^{\mathrm{full}}|^2 \le C$, so Cauchy–Schwarz over the $L^4$ residues yields
$$
\sum_{r \in \mathcal{R}_L} |a_r^{\mathrm{full}}| \le C_J L^2 \mu^{-1}, \qquad \sum_{r \in \mathcal{R}_L} |(d_1 a)_r^{\mathrm{full}}| \le C_J L^2.
$$
Pairing $v$ with two smooth waves $A_0 B_{p_1}, A_0 B_{p_2}$ across one coarse cell:
- In $A_{\mathrm{base}}$: (i) $d_1 a$ against a quadratic smooth plaquette gives $(C_J L^2)(\mu^2) = C_J$; (ii) $a$ in a quadratic plaquette against a linear smooth plaquette gives $(C_J L^2 \mu^{-1})(\mu \cdot \mu^2) = C_J$; (iii) $d_1 a$ in a cubic plaquette derivative gives $(C_J L^2)(\mu^4) = C_J \mu^2$; (iv) $a$ on an $\ell_U$ transporter against two linear smooth curvatures gives $(C_J L^2 \mu^{-1})(\mu^4) = C_J \mu$.
- In $\mathcal{C}_3 r_3$: $d_1 a$ against two linear smooth curvatures gives $(C_J L^2)(\mu^4) R_3 = C_J \mu^2 R_3$.
- In the bond penalty on $D_b$: $\|a\|_{2, E(D_b)} \le C_J \mu^{-1}$ and $|\chi_y| \le 1 \implies \|v\|_b \le C_J$ ((9.15)), so cubic bond derivatives with two smooth waves cost $\le C_J$ per bond.
Hence the $\mathcal{M}$-dual norm satisfies
$$
\|f(p_1, p_2)\|_{\mathcal{M}_{\mathrm{dual}}(-q)} := \sup_{\|v\|_{\mathcal{M}(-\operatorname{Re} q)} = 1} \big|f(p_1, p_2)[v]\big| \le C_J (1 + \mu^2 R_3). \tag{9.24}
$$
Applying the uniform complex-strip inverse bound $\|\mathcal{M}(\operatorname{Re} q)^{1/2} Q_0(q)^{-1} \mathcal{M}(\operatorname{Re} q)^{1/2}\| \le C_J$ ((9.21) in §3.1) across the three polarization channels bounds $|f_B^t Q_0^{-1} f_B|_{\mathrm{cell}} \le C_J (1 + \mu^2 R_3)^2$.

**Ward closure, exterior curvature lift, and simultaneous width choice.** On every admitted finite torus mesh, both $S_{\mathrm{stat}}(B) = A_{\mathrm{block}}(U(a(B)), B)$ and $A'_{\mathrm{base}}(\mathrm{e}^B)$ are coarse-gauge invariant and $H$-invariant, and they agree through degree two ($P_2(v_B, B) = [A'_{\mathrm{base}}]_2$). Under coarse gauge variation $\delta_u B = -d'_0 u + O(B u)$, the nonlinear $O(B u)$ variation multiplies lower-order differences (which vanish!), so the cubic residual $A'_3(B) - [A'_{\mathrm{base}}(\mathrm{e}^B)]_3$ vanishes whenever any argument is $d'_0 u$. By density of finite meshes as $R \to \infty$, its universal analytic $3$-argument Fourier symbol is closed in every slot ($i_j T_3 = 0$, $j = 1, 2, 3$). Theorem 6.3(1) of `wilson_linear_flow.md` ($n = 3$) lifts $T_3$ linearly to a $3$-curvature Laurent tensor on a fixed smaller coarse strip; attaching shortest paths (9.3), expanding in the orthonormal $\operatorname{Ad}(G)$-invariant color basis, and averaging over $H$ constructs $r'_3$ matching degree three on every admitted torus, with $\|r'_3\|_{\sigma_{J'}, s_{\mathrm{path}}} \le C_{\mathrm{step}}(J, J')(1 + \mu^2 R_3)$. Next, $A'_4(B) - [A'_{\mathrm{base}}(\mathrm{e}^B)]_4 - [\mathcal{C}_3 r'_3(\mathrm{e}^B)]_4$ has vanishing differences through degree three, hence is Ward-closed in all four slots; lifting by Theorem 6.3(1) ($n = 4$) constructs $r'_4$ matching degree four on every admitted torus and obeying
$$
R'_3 \le C_{\mathrm{step}}(J, J')(1 + \mu^2 R_3), \qquad R'_4 \le C_{\mathrm{step}}(J, J')(1 + \mu^2 R_3 + \mu^4 R_3^2 + \mu^4 R_4). \tag{9.25}
$$
At the bare scale $N$, applying the same $n = 3$ and $n = 4$ lifts to $A_W(\mathrm{e}^A) - A_{\mathrm{base}}(\mathrm{e}^A)$ (which starts at degree $3$ since $K_N = d_1^* d_1$) initializes $r_{3,N}, r_{4,N}$. Finally, choose the working widths and caps in order:
1. For each $(J, J')$, fix external strip width $\eta(J, J') > 0$ from the linear, flat-inverse, frame, base, and loop strip widths (independent of $R_{3,*}, R_{4,*}$ and $\sigma_j$).
2. For each $j$, fix $\sigma_j > 0$ below the output decay rates produced by all fixed width reductions of transitions $j \to j$ and $j+1 \to j$ (and bare startup). Let $C_{\mathrm{rec}}(j) \ge 1$ be a nondecreasing majorant of $C_{\mathrm{step}}(j, j)$, $C_{\mathrm{step}}(j+1, j)$, and the bare norms at $j$, and set
   $$
   R_{3,*}(j) := 2 C_{\mathrm{rec}}(j), \qquad R_{4,*}(j) := 5 C_{\mathrm{rec}}(j).
   $$
3. Choose odd $L_*(J) \ge L_{\min}(J)$ large enough that $C_J \eta(J, J') / L_*(J) \le \sigma_J / 2$ and $\max\big(\mu^2 R_{3,*}(J), \mu^4 R_{3,*}(J)^2, \mu^4 R_{4,*}(J)\big) \le \frac{1}{8}$ for $\mu \le L_*(J)^{-1}$. Then (9.25) gives $R'_3 \le (1 + \frac{1}{8}) C_{\mathrm{rec}}(J') < R_{3,*}(J')$ and $R'_4 \le (1 + \frac{3}{8}) C_{\mathrm{rec}}(J') < R_{4,*}(J')$ at **all** depths!

---

## 2. Gauge-completed precision $\mathcal{L}$ and period-limit kinetic increment $u_{g,s}$

### 2.1. Infinitesimal gauge tangent, regulator $T_U$, and gauge completion $\mathcal{L}$ (9.5)–(9.9)

At the trivial field $(U, \widehat{\Phi}) = (I, I)$, a fine gauge parameter $u = (u_x)$ ($t_x = \mathrm{e}^{u_x}$) varies fine links by $u_x - u_{x'} = -(d_0 u)_{xx'}$, varies rooted frames $h_{y,x}$ by $u_{L y} - u_x$, varies weighted-centered frames $\widehat{h}_{y,x}$ by $(Q_{\mathrm{box}} u)_y - u_x$ where $(Q_{\mathrm{box}} u)_y := \sum_x w(x - L y) u_x$ (alias action $\sum_l b_l u_l$), and thus varies $\widehat{\Phi}_y$ by $-(Q_{\mathrm{box}} u)_y$. Consequently, the flat joint fine-gauge tangent $R_{\mathrm{tot}}$ and first relative-log differential $Z_1$ of $Z_b = \widehat{\Phi}_y \widehat{Q}_b(U) \widehat{\Phi}_z^{-1}$ are
$$
R_{\mathrm{tot}} u := (-d_0 u, -Q_{\mathrm{box}} u), \tag{9.5}
$$
$$
Z_1(v) := Q_1 a - d'_0 \chi, \qquad v = (a, \chi) \quad \big(Z_1 R_{\mathrm{tot}} u = -Q_1 d_0 u + d'_0 Q_{\mathrm{box}} u = 0\big). \tag{9.6}
$$
At any nearby background $(U, \widehat{\Phi})$, let $R_{\mathrm{tot}}$ denote the left-tangent fine-gauge generator. Because $h_x := \Phi_y h_{y,x} = \widehat{\Phi}_y \widehat{h}_{y,x}$ transforms on the right by $h_x \mapsto h_x t_x^{-1}$, defining
$$
(X v)_x := -h_x^{-1} \partial_v h_x \quad \Longrightarrow \quad X R_{\mathrm{tot}} = I \tag{9.7}
$$
yields an exact left inverse of $R_{\mathrm{tot}}$! On fine positive links $e = (x, x')$, define the covariant fine-gauge link operator $R_U$, positive massive site operator $G_U$, and dimensionless mass resolvent $T_U$:
$$
(R_U u)_{xx'} := u_x - \operatorname{Ad}(U_{xx'}) u_{x'}, \qquad G_U := R_U^* R_U + \mu^2 I, \qquad T_U := \mu^2 G_U^{-1} \quad (\mu = L^{-1}), \tag{9.8}
$$
whose flat values at $U = I$ are $R_0 = -d_0$, $G_0 = \Delta + \mu^2 I$, and $T_0 = \mu^2 (\Delta + \mu^2 I)^{-1}$. Fix an integer $j_{\mathrm{tail}} \ge 3$ (e.g. $j_{\mathrm{tail}} = 3$ for the trace-class determinant bound below, or $j_{\mathrm{tail}} = 8$ when the symmetric four-power covariance factorization of §3.3 is also used), let $P_{\mathrm{fine}}(a, \chi) = a$, and define the **gauge-completion map**
$$
\mathcal{L} := \left(\sum_{i=0}^{j_{\mathrm{tail}}} T_U^i R_U^*\right) P_{\mathrm{fine}} + \mu^2 T_U^{j_{\mathrm{tail}}} X, \qquad \mathcal{L} R_{\mathrm{tot}} = G_U. \tag{9.9}
$$
*Verification of $\mathcal{L} R_{\mathrm{tot}} = G_U$:* Since $P_{\mathrm{fine}} R_{\mathrm{tot}} = R_U$, $R_U^* R_U = G_U - \mu^2 I$, $T_U G_U = \mu^2 I$, and $X R_{\mathrm{tot}} = I$, telescoping gives
$$
\mathcal{L} R_{\mathrm{tot}} = \sum_{i=0}^{j_{\mathrm{tail}}} T_U^i (G_U - \mu^2 I) + \mu^2 T_U^{j_{\mathrm{tail}}} = \sum_{i=0}^{j_{\mathrm{tail}}} \big(\mu^2 T_U^{i-1} - \mu^2 T_U^i\big) + \mu^2 T_U^{j_{\mathrm{tail}}} = \mu^2 T_U^{-1} = G_U.
$$

### 2.2. Counting-norm derivatives of the centered frame and bond predictor (Lemma 9.2)

**Lemma 2.1 (Frame and bond derivative bounds; Lemma 9.2).** *There exists $c_J > 0$ chosen before $L$ such that on the complex fine-logarithm ball $\{U_e = \mathrm{e}^{A_e} : \|A\|_\infty \le c_J \mu\}$, $\widehat{h}_y$ and $\widehat{Q}_b$ extend holomorphically from the real minimizing branch into a fixed small identity chart and satisfy, for left fine-link tangents $a, a'$:*
$$
\|D \widehat{h}_y[a]\|_{2, D_y} \le C_J L \|a\|_{2, E(D_y)}, \qquad \|D^2 \widehat{h}_y[a, a']\|_{1, D_y} \le C_J L^2 \|a\|_{2, E(D_y)} \|a'\|_{2, E(D_y)}, \tag{9.10}
$$
$$
|D \widehat{Q}_b[a]| \le C_J L^{-1} \|a\|_{2, E(D_b)}, \qquad |D^2 \widehat{Q}_b[a, a']| \le C_J L^{-2} \|a\|_{2, E(D_b)} \|a'\|_{2, E(D_b)}, \tag{9.11}
$$
*with $D \widehat{h}_y$ also having absolute row and column sums $\le C_J L$. Fixed higher derivatives in background directions of supremum norm $\le \mu$ preserve these powers of $L$ on a reduced ball.*

*Proof.* Set $p_0 = |D_y| = n^4 \asymp_J L^4$. Every path in $D_y$ or $D_b$ has length $\le C_J L$, so for $\|A\|_\infty \le c_J \mu$, path holonomies lie within $C'_J L \|A\|_\infty \le C'_J c_J$ of $I$. Let $F(\alpha, A)$ be $\frac{p_0}{2}$ times the $\mathcal{V}_0$-projected gradient of $F_y(\mathrm{e}^\alpha; \mathrm{e}^A)$ on $\{\alpha \in \mathcal{V}_0 : \|\alpha\|_\infty \le r\}$. As in (4.2), $F(0, 0) = 0$, $F_\alpha(0, 0) = I_{\mathcal{V}_0}$, $\|F(0, A)\|_\infty \le C_J L \|A\|_\infty$, and
$$
\|F_\alpha(\alpha, A) - I_{\mathcal{V}_0}\|_{p \to p} \le C_J (r + L \|A\|_\infty) \qquad (p \in \{1, 2, \infty\}) \tag{9.12}
$$
by Schur's test ($p_0$ partners per row/column, each contributing $\le C p_0^{-1}(r + L \|A\|_\infty)$). Taking $r$ and $c_J$ small makes $\alpha \mapsto \alpha - F(\alpha, A)$ a uniform contraction in complex $A$, giving holomorphic $\alpha(A)$ agreeing with $\log h^{\mathrm{unif}}_y$ on real $A$.
- *First derivative:* Implicit differentiation $F_\alpha D \alpha[a] = -F_A[a]$ has row sum $\le C_J p_0^{-1} \cdot p_0 \cdot L = C_J L$ (since paths have length $\le C_J L$). For a fixed edge $e$ along axis $\nu$ and fixed order $\pi$, any path $\gamma_{xz}^\pi$ traversing $e$ must have its transverse coordinates fixed at $e$ on the $\nu$-leg (leaving $\le n^3$ choices for the transverse coordinates of the other endpoint) and $e_\nu$ lying between $x_\nu$ and $z_\nu$ ($\le n^2$ choices), so $e$ belongs to at most $C_J n^5 = C_J L p_0$ pair paths! Dividing by $p_0$ bounds the column sum of $F_A$ by $C_J L$. Neumann inversion of $F_\alpha$ in $\ell^1$ and $\ell^\infty$ and Schur's test yield $\|D \alpha[a]\|_2 \le C_J L \|a\|_{2, E(D_y)}$ and row/column sums $\le C_J L$.
- *Second derivative:* Set $\mathcal{E}_{xz\pi}(a) := |D \alpha_x[a]| + |D \alpha_z[a]| + \sum_{e \in \gamma_{xz}^\pi} |a_e|$. Using $\|D \alpha[a]\|_2^2 \le C_J L^2 \|a\|_2^2$, Cauchy–Schwarz on the path length $\le C_J L$, and the incidence count $\le C_J L p_0$ per edge gives
  $$
  p_0^{-2} \sum_{x,z,\pi} \mathcal{E}_{xz\pi}(a)^2 \le C_J L^2 p_0^{-1} \|a\|_{2, E(D_y)}^2. \tag{9.13}
  $$
  Testing $F_\alpha D^2 \alpha[a, a'] = -F_{AA}[a, a'] - F_{\alpha A}[D\alpha[a], a'] - F_{A \alpha}[a, D\alpha[a']] - F_{\alpha\alpha}[D\alpha[a], D\alpha[a']]$ against any covector of $\ell^\infty$ norm $1$ is bounded by $C_J p_0^{-1} \sum_{x,z,\pi} \mathcal{E}_{xz\pi}(a) \mathcal{E}_{xz\pi}(a') \le C_J L^2 \|a\|_2 \|a'\|_2$ by Cauchy–Schwarz and (9.13); duality and $\|F_\alpha^{-1}\|_{1 \to 1} \le 2$ give $\|D^2 \alpha[a, a']\|_1 \le C_J L^2 \|a\|_2 \|a'\|_2$.
- *Weighted recentering:* Differentiating $\sum_x w_x \log(\mathrm{e}^\zeta \mathrm{e}^{\alpha_x}) = 0$ ($\max_x w_x \le L^{-4} \asymp_J p_0^{-1}$) gives $|D \zeta[a]| \le C_J p_0^{-1/2} \|D \alpha[a]\|_2$ and $|D^2 \zeta[a, a']| \le C_J p_0^{-1} (\|D^2 \alpha[a, a']\|_1 + \|D \alpha[a]\|_2 \|D \alpha[a']\|_2)$. Replicating $\zeta$ across $p_0$ sites multiplies by $p_0^{1/2}$ in $\ell^2$ and $p_0$ in $\ell^1$, cancelling $p_0^{-1/2}$ and $p_0^{-1}$ and proving (9.10).
- *Bond mean:* On $b = (y, y + e_i)$, each edge $e$ belongs to at most $L$ straight connectors $\gamma_x : x \to x + L e_i$, and $w_x \le L^{-4}$, so
  $$
  \sum_x w_x \left(\sum_{e \in \gamma_x} |a_e|\right)^2 \le L \sum_e |a_e|^2 \sum_{x : e \in \gamma_x} w_x \le L \cdot (L \cdot L^{-4}) \|a\|_{2, E(D_b)}^2 = L^{-2} \|a\|_{2, E(D_b)}^2, \tag{9.14}
  $$
  while $\sum_x w_x |D \widehat{h}_{y,x}[a]|^2 \le L^{-4} \|D \widehat{h}_y[a]\|_2^2 \le C_J L^{-2} \|a\|_{2, E(D_b)}^2$ and $\sum_x w_x |D^2 \widehat{h}_{y,x}[a, a']| \le L^{-4} \|D^2 \widehat{h}_y[a, a']\|_1 \le C_J L^{-2} \|a\|_2 \|a'\|_2$. Implicit differentiation of $\sum_x w_x g(q, X_x) = 0$ (whose Jacobian $G_q$ at $0$ is $I_{\mathfrak{g}}$) combines these weighted $\ell^1$ and $\ell^2$ estimates to yield (9.11); Cauchy's integral formula on complex subballs supplies higher background derivatives. $\square$

For $v = (a, \chi)$, put $\|v\|_b := \mu \|a\|_{2, E(D_b)} + |\chi_y| + |\chi_z|$ and let $Z_{b,1}, Z_{b,2}$ be the first and second derivatives at $0$ of $(a, \chi) \mapsto \log\big(Z_b(\mathrm{e}^a U, \mathrm{e}^\chi \widehat{\Phi}) Z_b(U, \widehat{\Phi})^{-1}\big)$. Lemma 2.1 immediately gives
$$
|Z_{b,1} v| \le C_J \|v\|_b, \qquad |Z_{b,2}[v, v']| \le C_J \|v\|_b \|v'\|_b, \tag{9.15}
$$
and on physical counting space with weight $M_{\mathrm{ph}} := ((\Delta + \mu^2 I) \otimes I_4) \oplus I_c$ ($\|v\|_{M_{\mathrm{ph}}}^2 = \langle v, M_{\mathrm{ph}} v \rangle \ge \mu^2 \|a\|_2^2 + \|\chi\|_2^2$), bounded patch overlap and $\|X(a, \chi)\|_2 \le C_J(L \|a\|_2 + L^2 \|\chi\|_2)$ yield
$$
\|\mu^2 X M_{\mathrm{ph}}^{-1/2}\|_{2 \to 2} + \|Z_1 M_{\mathrm{ph}}^{-1/2}\|_{2 \to 2} \le C_J, \qquad \sum_b |Z_{b,2}[v, v']| \le C_J \|v\|_{M_{\mathrm{ph}}} \|v'\|_{M_{\mathrm{ph}}}. \tag{9.16}
$$

### 2.3. Slice Haar cancellation, auxiliary fine determinant, and period limit (9.26)–(9.36)

At any nearby background, write $j_b(\xi) := \kappa s(V_b Z_b^{-1} \mathrm{e}^{-\xi})$, $\pi_b := D_\xi^2 j_b(0)$, $\pi := \operatorname{diag}_b \pi_b$, $J_{Z,b} := D_\xi j_b(0)$, and define the full gauge-completed joint Hessian $Q$ and bond-gradient-omitted Hessian $\overline{Q}$ by
$$
Q := H_{\mathrm{loc}} + Z_1^* \pi Z_1 + \sum_b J_{Z,b} Z_{b,2} + \mathcal{L}^* \mathcal{L}, \qquad \overline{Q} := Q - \sum_b J_{Z,b} Z_{b,2} = H_{\mathrm{loc}} + Z_1^* \pi Z_1 + \mathcal{L}^* \mathcal{L}, \tag{9.26}
$$
where $H_{\mathrm{loc}}$ is the left-tangent fine Hessian $\partial_a^2|_{a=0} S_{\mathrm{loc}}(\mathrm{e}^a U)$ extended by $0$ on coarse frames.

**Proposition 2.2 (Exact slice-Haar-plus-Hessian determinant identity (9.27)).** *Along the stationary germ $U(a(B))$ on any admitted finite torus, omitting field-independent constants,*
$$
\Gamma_{\mathrm{loop}}(B) := \frac{1}{2} \operatorname{Tr} \log \partial_a^2 A_{\mathrm{block}}\big(U(a(B)), B\big) - \log j_H\big(a(B)\big) = \frac{1}{2} \operatorname{Tr} \log Q - \operatorname{Tr} \log G_U + \mathrm{const}, \tag{9.27}
$$
*where $Q$ and $G_U$ are evaluated in centered coordinates along the linear stationary representative $x = (A_0 B, 0)$ (for the quadratic Taylor coefficient in $B$).*

*Proof.*
1. *Exponential chart vs. left Haar tangents on the slice:* Let $H_{\mathrm{slice}}$ be the Hessian of $A_{\mathrm{block}}(\cdot, B)$ on the non-tree slice in left Haar tangents $U_e \mapsto \mathrm{e}^{\delta_e} U_e$, and let $J_{\mathrm{exp}}(a)$ be the differential of $a \mapsto U(a) = \mathrm{e}^a \bar{V}$ in left tangents. At the stationary point $\partial_a A_{\mathrm{block}}(U(a(B)), B) = 0$, the chain rule has no first-derivative term, so $\partial_a^2 A_{\mathrm{block}} = J_{\mathrm{exp}}(a)^t H_{\mathrm{slice}} J_{\mathrm{exp}}(a)$. By left-invariance of Haar measure, the slice Haar density in $a$-coordinates is $j_H(a) = c_0 \det J_{\mathrm{exp}}(a)$ ($c_0 > 0$ field-independent). Hence
   $$
   \frac{1}{2} \log \det \partial_a^2 A_{\mathrm{block}} - \log j_H(a) = \frac{1}{2} \log \det H_{\mathrm{slice}} + \log \det J_{\mathrm{exp}}(a) - \log \det J_{\mathrm{exp}}(a) - \log c_0 = \frac{1}{2} \log \det H_{\mathrm{slice}} - \log c_0.
   $$
2. *Triangular elimination from rooted joint tangents to slice tangents:* Work at the rooted slice representative $(U(a(B)), \Phi = I)$. Order joint left tangents by coarse roots ($\Phi_y$ tangents), outward tree edges, and non-tree slice edges. Decomposing an arbitrary joint tangent into $R_{\mathrm{tot}} u + w_{\mathrm{slice}}$ ($w_{\mathrm{slice}}$ supported on non-tree links with $\delta\Phi = 0$) is block-triangular with orthogonal $\operatorname{Ad}$-blocks on the diagonal: $\delta\Phi_y = -u_{L y}$ fixes root parameters with $|\det| = 1$, tree-link equations $u_x - \operatorname{Ad}(I) u_{x'} = \delta U_{xx'}$ fix remaining site parameters outward with $|\det| = 1$, and non-tree links have identity diagonal block $I$. Thus the coordinate change $(u, w_{\mathrm{slice}}) \mapsto v_{\mathrm{joint}}$ has Jacobian $|\det| = 1$. Since $S_{\mathrm{joint}}$ is fine-gauge invariant and stationary on the slice, it is stationary on the entire joint space and its uncompleted Hessian $Q - \mathcal{L}^* \mathcal{L}$ annihilates $R_{\mathrm{tot}} u$! In $(u, w_{\mathrm{slice}})$ coordinates, $v^t Q v = w_{\mathrm{slice}}^t H_{\mathrm{slice}} w_{\mathrm{slice}} + \|\mathcal{L} R_{\mathrm{tot}} u + \mathcal{L} w_{\mathrm{slice}}\|_2^2 = w_{\mathrm{slice}}^t H_{\mathrm{slice}} w_{\mathrm{slice}} + \|G_U u + \mathcal{L} w_{\mathrm{slice}}\|_2^2$ by (9.9). Triangular shear elimination $(u, w_{\mathrm{slice}}) \mapsto (u + G_U^{-1} \mathcal{L} w_{\mathrm{slice}}, w_{\mathrm{slice}})$ (unit determinant) gives $\det Q_{\mathrm{root}} = (\det H_{\mathrm{slice}})(\det(G_U^* G_U)) = (\det H_{\mathrm{slice}})(\det G_U)^2$.
3. *Centered vs. rooted coordinates and linear representative:* The map $J_{\mathrm{cr}}$ from centered left tangents $(\delta U, \delta \widehat{\Phi})$ to rooted left tangents $(\delta U, \delta \Phi)$ via $\Phi_y = \widehat{\Phi}_y c_y(U)$ fixes $\delta U$ and shifts $\delta \Phi_y = \delta \widehat{\Phi}_y + (\text{linear in } \delta U)$, a unit-determinant shear! Thus $\overline{Q}_{\mathrm{cen}} = J_{\mathrm{cr}}^* \overline{Q}_{\mathrm{root}} J_{\mathrm{cr}}$ everywhere, and at stationarity (where $\nabla S_{\mathrm{joint}} = 0$ kills second-derivative coordinate-change terms) $Q_{\mathrm{cen}} = J_{\mathrm{cr}}^* Q_{\mathrm{root}} J_{\mathrm{cr}}$, so $\det Q_{\mathrm{cen}} = \det Q_{\mathrm{root}}$. Finally, since $\operatorname{Tr} \log Q$ and $\operatorname{Tr} \log G_U$ are invariant under global constant $\operatorname{Ad}(G)$ rotations and $\mathfrak{g}$ has no nonzero invariant linear form (Lemma 0.1(2)), their first field derivatives at $(x, B) = (0, 0)$ vanish identically! Hence the quadratic $B$-variation of $\Gamma_{\mathrm{loop}}(B)$ depends **only** on the linear stationary representative $x = v_B = (A_0 B, 0)$ (which differs from the gauge-transformed tree representative by $R_{\mathrm{tot}} u$, leaving the fine-gauge-invariant determinant unchanged). $\square$

To isolate the $\log L$ divergence from the $O_J(L^4)$ cell dimension, define on fine positive links the **auxiliary fine precision**
$$
Q_{\mathrm{aux}} := H_{\mathrm{loc}} + R_U \left(\sum_{i=0}^{j_{\mathrm{tail}}} T_U^i\right)^2 R_U^* + \mu^2 (T_U \otimes I_4)^{j_{\mathrm{tail}}}, \qquad \Gamma_{\mathrm{cmp}} := \frac{1}{2} \operatorname{Tr} \log \overline{Q} - \frac{1}{2} \operatorname{Tr} \log (Q_{\mathrm{aux}} \oplus I_c). \tag{9.28, 9.30}
$$

**Lemma 2.3 (Determinant kernels on the cover and finite periods; Lemma 9.3).** *Along $(x, V) = ((A_0 B, 0), \mathrm{e}^B)$, let $K_X(p)$ be the mixed second derivative per coarse cell on unit waves at $(-p, p)$ of $\operatorname{Tr} \log X$ for $X \in \{Q, \overline{Q}, Q_{\mathrm{aux}}, G_U\}$ and of $\Gamma_{\mathrm{cmp}}$. As $R = n_s \to \infty$ at fixed $(J, L)$, each $K_X(p)$ converges to a $2\pi\mathbb{Z}^4$-periodic analytic symbol on $U_{c_J}^4$ ($c_J > 0$ chosen before $L$) bounded by $C_J L^4$ for individual determinants and by **$\|K_{\Gamma_{\mathrm{cmp}}}(p)\| \le C_J$** (independent of $L$!) for $\Gamma_{\mathrm{cmp}}$, with finite-mesh error $\le C_L \mathrm{e}^{-c_L n_s}$ at all real mesh points.*

*Proof.*
1. *Weighted matrix derivatives (9.31)–(9.33):* For $I \subset \{1, 2\}$ ($|I| \le 2$ external coarse waves $B_i$ at momenta $p_i$ with $|\operatorname{Im} q|_1 + \sum_i |\operatorname{Im} p_i|_1 \le \epsilon_J$), translation covariance routes incoming cell momentum $q$ to $q_{\mathrm{out}} = q + \sum_{i \in I} p_i$. Equip $Q, \overline{Q}, Q_{\mathrm{aux}} \oplus I_c$ with $\mathcal{M}(\operatorname{Re} q)$, $Q_{\mathrm{aux}}$ with $\mathcal{M}_v(\operatorname{Re} q)$, and $G_U$ with $\mathcal{G}_{\mathrm{site}}(\operatorname{Re} q)$ (defined in (9.17) below). Testing $X_I(q; p)$ against two normalized internal tangents ($\ell^2_{\mathrm{cell}}$ fine-field norm $\le C_J \mu^{-1}$, fine-difference norm $\le C_J$):
   - In $F_{\mathrm{loc}}(A) = S_{\mathrm{loc}}(\mathrm{e}^A)$, replacing two smooth curvature legs (each $O(\mu^2)$) by arbitrary tangents costs at most $\mu^{-2}$ per leg by cell Cauchy–Schwarz, so $2$-, $3$-, and $4$-curvature terms cost $\le C_J \mu^{2n - 4} \le C_J$. Converting to the left-exponential Hessian via $\lambda_A(a) = \log(\mathrm{e}^a \mathrm{e}^A)$, $L_A = D_a \lambda_A(0) = I + O(A)$, $E_A = D_a^2 \lambda_A(0) = O(A)$ ($E_0 = 0$) gives
     $$
     H_{\mathrm{loc}}(A)[a, b] = D^2 F_{\mathrm{loc}}(A)[L_A a, L_A b] + D F_{\mathrm{loc}}(A)[E_A(a, b)], \tag{9.32}
     $$
     where differentiating $L_A$ supplies an extra smooth $O(\mu)$ factor (compensating an undifferentiated $O(\mu^{-1})$ tangent), and in $D F_{\mathrm{loc}}(A)[E_A(a, b)]$ both factors vanish at $A = 0$ so only one derivative on each survives, giving $C_J \mu^2 \cdot \mu^{-2} = C_J$.
   - Frame, bond, and $X$ terms are bounded by $C_J$ via Lemma 2.1 and (9.16).
   - Since $\|(R_U)_I\| \le C_J \mu^{|I|}$ ($|I| \in \{1, 2\}$) and $\|R_0 \mathcal{G}_{\mathrm{site}}^{-1/2}\|, \|\mathcal{M}_v^{-1/2} R_0\| \le 1$, we get $\|\mathcal{G}_{\mathrm{site}}(q_{\mathrm{out}})^{-1/2} (G_U)_I \mathcal{G}_{\mathrm{site}}(q)^{-1/2}\| \le C_J$. Differentiating $T_U = \mu^2 G_U^{-1}$ and pairing adjacent $G_0^{-1}$ and $(G_U)_{I'}$ factors with $\mathcal{G}_{\mathrm{site}}^{\pm 1/2}$ leaves one factor of $T_R(\cdot)^{1/2}$ ($T_R(q) := \mu^2 \mathcal{G}_{\mathrm{site}}(\operatorname{Re} q)^{-1}$) at each end:
     $$
     (T_U)_I(q; p) = T_R(q_{\mathrm{out}})^{1/2} B_I(q; p) T_R(q)^{1/2}, \qquad \|B_I\| \le C_J \quad (|I| \le 2). \tag{9.33}
     $$
   Combining these proves $\|\widehat{X}_I(q; p)\| := \|\mathcal{M}_X(q_{\mathrm{out}})^{-1/2} X_I(q; p) \mathcal{M}_X(q)^{-1/2}\| \le C_J$ ((9.31)).

2. *Trace-class singular-value bound for $D := \overline{Q} - (Q_{\mathrm{aux}} \oplus I_c)$ (9.34)–(9.35):* In $D$, $H_{\mathrm{loc}}$ and $R_U (\sum_{i=0}^{j_{\mathrm{tail}}} T_U^i)^2 R_U^*$ **cancel identically**! The coarse terms $Z_1^* \pi Z_1 - I_c$ have rank $\le 5 \dim \mathfrak{g}$ per cell (4 coarse bonds + 1 coarse frame), so their $\mathcal{M}^{-1/2}$-weighted derivatives have trace norm $\le C_J$. The remaining fine-to-joint difference is
   $$
   F_{\mathrm{gauge}}^* T_U^{j_{\mathrm{tail}}} F_{\mathrm{frame}} + F_{\mathrm{frame}}^* T_U^{j_{\mathrm{tail}}} F_{\mathrm{gauge}} + F_{\mathrm{frame}}^* T_U^{2 j_{\mathrm{tail}}} F_{\mathrm{frame}} - F_{\mathrm{mass}}^* (T_U \otimes I_4)^{j_{\mathrm{tail}}} F_{\mathrm{mass}},
   $$
   where $F_{\mathrm{gauge}} = (\sum_{i=0}^{j_{\mathrm{tail}}} T_U^i R_U^*) P_{\mathrm{fine}} \mathcal{M}^{-1/2}$, $F_{\mathrm{frame}} = \mu^2 X \mathcal{M}^{-1/2}$, and $F_{\mathrm{mass}} = \mu P_{\mathrm{fine}} \mathcal{M}^{-1/2}$ all have operator norms (and $|I| \le 2$ derivatives) bounded by $C_J$. By (9.33), every term (after $\le 2$ external derivatives) is a product containing $m = 2 j_{\mathrm{tail}}$ half-regulator factors $T_R(q_s)^{1/2}$ separated by bounded operators! On alias $l$, $T_R(q)^{1/2}$ has eigenvalue $\mu (\Delta(k_l) + \mu^2)^{-1/2} \le C (1 + |l|)^{-1}$; since at most $C(1 + \rho)^4$ aliases have $|l| \le \rho$, ordering singular values in 4D gives
   $$
   s_n\!\big(T_R(q)^{1/2}\big) \le C_J n^{-1/4} \qquad (n \ge 1). \tag{9.35}
   $$
   Truncating each of the $m = 2 j_{\mathrm{tail}}$ factors of $T_R^{1/2}$ after its top $r - 1$ singular vectors alters the product by an operator of rank $\le m(r - 1)$ and leaves norm $\le C'_J r^{-m/4}$, so Weyl's min-max principle gives $s_{m(r-1)+1}(\text{product}) \le C'_J r^{-j_{\mathrm{tail}}/2}$. Because $j_{\mathrm{tail}} \ge 3 \implies j_{\mathrm{tail}}/2 \ge 3/2 > 1$, $\sum_{n \ge 1} s_n$ converges to $\le C_J$ **uniformly in $L$**, proving $\|\widehat{D}_I(q; p)\|_{\mathrm{Tr}} \le C_J$ ((9.34))!

3. *Mixed log-trace variation and mesh limit (9.36):* On a torus of coarse side $R = n_s$,
   $$
   \frac{1}{R^4} \partial_{12} \operatorname{Tr} \log X = \frac{1}{R^4} \sum_{q \in (\frac{2\pi}{R}\mathbb{Z} / 2\pi\mathbb{Z})^4} \operatorname{Tr}_q\!\Big(X_\emptyset(q)^{-1} X_{12}(q; p, -p) - X_\emptyset(q)^{-1} X_2(q+p; -p) X_\emptyset(q+p)^{-1} X_1(q; p)\Big). \tag{9.36}
   $$
   Inserting $\mathcal{M}_X^{\pm 1/2}$ at each vertex gives per-cell trace $\le C_J L^4$ for individual determinants, while telescoping $\overline{Q}$ against $Q_{\mathrm{aux}} \oplus I_c$ via $A^{-1} - B^{-1} = -A^{-1}(A - B) B^{-1}$ places at least one trace-class factor $\widehat{D}_I$ ($\|\widehat{D}_I\|_{\mathrm{Tr}} \le C_J$) in every difference term, bounding $|\operatorname{Tr}(\dots)| \le \|\widehat{D}_I\|_{\mathrm{Tr}} \cdot C_J \le C'_J$! Because the cell integrand is $2\pi\mathbb{Z}^4$-periodic and analytic in $q$ on a fixed-$L$ strip, its $q$-Fourier modes $n \in R \mathbb{Z}^4 \setminus \{0\}$ sum to $\le C_L \mathrm{e}^{-c_L R}$ by Poisson summation, proving convergence to $\int_{[-\pi,\pi]^4} (\dots) \frac{\mathrm{d}^4 q}{(2\pi)^4}$ with the stated uniform strip and mesh bounds. $\square$

---

## 3. Joint link-frame variables, weighted counting norms, and inverse regularity

### 3.1. Fiber weights, quotient gap, and complex Bloch inverse bound (9.17)–(9.21)

On one-step Bloch fibers $v = ((a_l)_{l \in \mathcal{R}_L}, \chi)$ at real coarse momentum $p$ ($\Delta_l := \Delta(k_l)$, $\mu = L^{-1}$), define the physical per-cell counting weights
$$
\|v\|_{\mathcal{M}(p)}^2 := L^4 \sum_{l \in \mathcal{R}_L} (\Delta_l + \mu^2) \|a_l\|^2 + \|\chi\|^2, \qquad \|a\|_{\mathcal{M}_v(p)}^2 := L^4 \sum_{l \in \mathcal{R}_L} (\Delta_l + \mu^2) \|a_l\|^2, \qquad \|u\|_{\mathcal{G}_{\mathrm{site}}(p)}^2 := L^4 \sum_{l \in \mathcal{R}_L} (\Delta_l + \mu^2) \|u_l\|^2. \tag{9.17}
$$
At fixed coarse field $B = 0$, the flat uncompleted joint Hessian form is
$$
q[v] = L^4 \sum_{l \in \mathcal{R}_L} a_l^\dagger K_l a_l + \kappa \left\|\sum_{l \in \mathcal{R}_L} f_{1,l} a_l - q' \chi\right\|^2. \tag{9.18}
$$

**Proposition 3.1 (Flat quotient coercivity and uniform complex-strip inverse bounds).** *For every real coarse momentum $p \in (\mathbb{R}/2\pi\mathbb{Z})^4$ (including $p = 0$), $Q_0 := q + \mathcal{L}_0^* \mathcal{L}_0$ satisfies*
$$
c_J \inf_u \|v - R_{\mathrm{tot}} u\|_{\mathcal{M}(p)}^2 \le q[v] \le C_J \|v\|_{\mathcal{M}(p)}^2, \qquad c_J \mathcal{M}(p) \le Q_0(p) \le C_J \mathcal{M}(p), \tag{9.19, 9.20}
$$
*and on a uniform complex cube $U_{c_J}^4$ ($c_J > 0$ chosen before $L$, $p_R := \operatorname{Re} p$), both $Q_0(p)$ and $Q_{\mathrm{aux}}(0, p)$ are invertible and analytic with*
$$
\sup_{p \in U_{c_J}^4} \left\|\mathcal{M}(p_R)^{1/2} Q_0(p)^{-1} \mathcal{M}(p_R)^{1/2}\right\| \le C_J, \qquad \sup_{p \in U_{c_J}^4} \left\|\mathcal{M}_v(p_R)^{1/2} Q_{\mathrm{aux}}(0, p)^{-1} \mathcal{M}_v(p_R)^{1/2}\right\| \le C_J. \tag{9.21, 9.29}
$$

*Proof.* Since $K_l q_l = 0$ and $f_{1,l} q_l = q' b_l$, $q R_{\mathrm{tot}} = 0$. Given $v = (a, \chi)$, fix a representative $\tilde{v} = v - R_{\mathrm{tot}} u = (\tilde{a}, \tilde{\chi})$ in two steps without ever dividing by $\Delta_0$:
1. For every $l \neq 0$ ($\Delta_l \ge c \mu^2 > 0$), set $u_l := -\Delta_l^{-1} q_l^\dagger a_l$, so $q_l^\dagger \tilde{a}_l = 0$.
2. Since $|b_0(p)| \ge c_J > 0$ on $[-\pi, \pi]^4$ (`wilson_linear_flow.md` (8.4)), set $u_0 := -b_0(p)^{-1} \big(\chi + \sum_{l \neq 0} b_l u_l\big)$, so $\tilde{\chi} = \chi + \sum_l b_l u_l = 0$!
Now $q[v] = q[\tilde{v}]$. On $l \neq 0$, $q_l^\dagger \tilde{a}_l = 0$ and $H_l \ge c_J I_6$ give $\tilde{a}_l^\dagger K_l \tilde{a}_l = (d_{1,l} \tilde{a}_l)^\dagger H_l (d_{1,l} \tilde{a}_l) \ge c_J \Delta_l \|\tilde{a}_l\|^2 \ge \frac{1}{2} c_J (\Delta_l + \mu^2) \|\tilde{a}_l\|^2$, so $L^4 \sum_{l \neq 0} (\Delta_l + \mu^2) \|\tilde{a}_l\|^2 \le C_J q[v]$. Furthermore, by Cauchy–Schwarz and (8.5)–(8.6), $\|\sum_{l \neq 0} f_{1,l} \tilde{a}_l\|^2 \le \big(L^{-4} \sum_{l \neq 0} \|f_{1,l}\|^2 / \Delta_l\big) \big(L^4 \sum_{l \neq 0} \Delta_l \|\tilde{a}_l\|^2\big) \le C_J q[v]$. Since $\tilde{\chi} = 0$, the penalty term $\kappa \|f_{1,0} \tilde{a}_0 + \sum_{l \neq 0} f_{1,l} \tilde{a}_l\|^2 \le q[v]$ forces $\|f_{1,0} \tilde{a}_0\|^2 \le C'_J q[v]$. Because $\|f_{1,0}^{-1}\| \le C_J L^{-1}$ ((8.4)) and $L^4(\Delta_0 + \mu^2) \le C L^4 (\mu^2 + \mu^2) = 2 C L^2$, we obtain $L^4(\Delta_0 + \mu^2)\|\tilde{a}_0\|^2 \le 2 C L^2 \|f_{1,0}^{-1}\|^2 \|f_{1,0} \tilde{a}_0\|^2 \le C''_J q[v]$, proving the lower bound of (9.19); the upper bound follows from $K_l \le C_J \Delta_l I_4$ and $L^{-4} \sum_l \|f_{1,l}\|^2 / (\Delta_l + \mu^2) \le C_J$.

Next, $\|\mathcal{L}_0 \mathcal{M}^{-1/2}\| \le C_J$ by (9.16), giving $Q_0 \le C_J \mathcal{M}$. For the lower bound of (9.20), note $\|R_{\mathrm{tot}} \mathcal{G}_{\mathrm{site}}^{-1}\|_{2 \to \mathcal{M}} \le C_J$ because $|q_l|(\Delta_l + \mu^2)^{-1/2} \le 1$ on fine links and $\|Q_{\mathrm{box}}\|_{2 \to 2} = \big(L^{-4} \sum_l |b_l|^2\big)^{1/2} \le C_J L^{-2} = C_J \mu^2$ cancels $\|\mathcal{G}_{\mathrm{site}}^{-1}\|_{2 \to 2} \le \mu^{-2}$ on the coarse frame! Using $\mathcal{L}_0 R_{\mathrm{tot}} = \mathcal{G}_{\mathrm{site}}$ on $\tilde{v} = v - R_{\mathrm{tot}} u$ gives $\mathcal{G}_{\mathrm{site}} u = \mathcal{L}_0 v - \mathcal{L}_0 \tilde{v}$, so $\|R_{\mathrm{tot}} u\|_{\mathcal{M}}^2 \le C_J (\|\mathcal{L}_0 v\|_2^2 + \|\tilde{v}\|_{\mathcal{M}}^2) \le C'_J (q[v] + \|\mathcal{L}_0 v\|_2^2) = C'_J \langle v, Q_0 v \rangle$, proving $\|v\|_{\mathcal{M}}^2 \le 2(\|\tilde{v}\|_{\mathcal{M}}^2 + \|R_{\mathrm{tot}} u\|_{\mathcal{M}}^2) \le C''_J \langle v, Q_0 v \rangle$. Similarly, on fine links at $U = I$, $K_l \ge c_J \Delta_l$ on transverse modes, $R_0 (\sum_{i=0}^{j_{\mathrm{tail}}} T_0^i)^2 R_0^* \ge R_0 R_0^*$ controls $\Delta_l$ on longitudinal modes, and $\mu^2 (T_0 \otimes I_4)^{j_{\mathrm{tail}}} \ge 2^{-j_{\mathrm{tail}}} \mu^2$ whenever $\Delta_l \le \mu^2$, giving $c_J \mathcal{M}_v \le Q_{\mathrm{aux}}(0) \le C_J \mathcal{M}_v$.

In Bloch coordinates $a(L y + r) = \mathrm{e}^{\mathrm{i} p \cdot (y + r/L)} v_a(r)$, shifting $p = p_R + \mathrm{i} p_I$ changes each fine difference $q_i(k_l)$ by $O(|p_I| / L)$, which after weighting by $(\Delta(k_l(p_R)) + \mu^2)^{-1/2} \le \mu^{-1}$ is $O(|p_I|)$, while finite-patch kernels $Q_1$ and $\mu^2 X(0)$ pick up phases $\mathrm{e}^{O(|p_I|)} - 1 = O(|p_I|)$ preserving their $\mathcal{M}(p_R)^{-1/2}$-weighted bounds. Thus $\|\mathcal{M}(p_R)^{-1/2}(Q_0(p) - Q_0(p_R))\mathcal{M}(p_R)^{-1/2}\| \le C_J |p_I|$ (and analogously for $Q_{\mathrm{aux}}(0, p)$); choosing $|p_I| < c_J$ small enough and summing the Neumann series yields (9.21) and (9.29). $\square$

### 3.2. Vanishing momentum jet of the bond-gradient penalty $D_Z$ (Lemma 9.4 and (9.37))

Write $D_Z := \sum_b J_{Z,b} Z_{b,2} = Q - \overline{Q}$ and $y_b := \operatorname{Tr}(\overline{Q}^{-1} Z_{b,2}) \in \mathfrak{g}$ (tracing over joint spatial/type slots while leaving the $\mathfrak{g}$-output of $Z_{b,2}$ open at the initial vertex of $b$).

**Lemma 3.2 (Vanishing momentum jets of $D_Z$; Lemma 9.4 & §9.6.5).**
1. *First field variation:* The linear stationary response $J_{Z,1}(p)$ of the bond gradient $J_Z$ satisfies $J_{Z,1}(p) B = -K'(p) B = O_L(|p|^2) B$. Hence the first external field variation $D_{Z,1}(p) = \sum_b (J_{Z,b,1}(p)) Z_{b,2}(0)$ vanishes through **first** order in coarse momentum $p$ ($D_{Z,1}(0) = 0$, $D_p D_{Z,1}(0) = 0$).
2. *Second field variation in the determinant:* In the period limit, $y_b(0) = 0$ and the linear stationary response $y_{b,1}(p)$ satisfies $y_{b,1}(p) q'(p) = 0$, $y_{b,1}(0) = 0$, and $y_{b,1}(p) = O_L(|p|)$ (with finite-mesh error $\le C_L \mathrm{e}^{-c_L n_s}$). Consequently, in
   $$
   \frac{1}{2} \operatorname{Tr} \log Q - \frac{1}{2} \operatorname{Tr} \log \overline{Q} = \frac{1}{2} \operatorname{Tr}(\overline{Q}^{-1} D_Z) - \frac{1}{4} \operatorname{Tr}\big[(\overline{Q}^{-1} D_Z)^2\big] + O(D_Z^3), \tag{9.37}
   $$
   *the quadratic field kernel in $B$ has **identically zero degree-two momentum jet** at $p = 0$ (vanishing through $O(|p|^2)$, starting at $O_L(|p|^3)$).*

*Proof.*
(1) At $(v_B, B) = ((A_0 B, 0), B)$, (9.6) and `wilson_linear_flow.md` (8.16) give $Z_1(v_B) = Q_1 A_0 B = (I - \kappa^{-1} K') B$. Since $j_b(\xi) = \kappa s(\mathrm{e}^{B_b} Z_b^{-1} \mathrm{e}^{-\xi}) = \frac{\kappa}{2} |B_b - Z_{1,b} - \xi|^2 + \dots$, we have $J_{Z,1} B = D_\xi j(0)|_{\mathrm{lin}} = -\kappa(B - Z_1(v_B)) = -K' B = -(d'_1{}^* H'_g d'_1) B = O_L(|p|^2) B$.

(2) In rooted coordinates, $\overline{Q}$ and $Z_{b,2}$ are fine-gauge invariant and transform by $\operatorname{Ad}(t'_y)$ at the initial coarse vertex $y$ of $b = (y, z)$ under coarse gauge transformations $t'$. At zero background, global $\operatorname{Ad}(G)$-invariance forces $y_b(0) = 0$ (Lemma 0.1(2)), and differentiating coarse gauge covariance along the stationary branch gives $y_{b,1}(d'_0 u) = [u_y, y_b(0)] = 0$ on every finite mesh! Passing to the period limit (with $O(C_L \mathrm{e}^{-c_L n_s})$ mesh error by the analyticity argument of Lemma 2.3) gives $y_{b,1}(p) q'(p) = 0$. Sending $p \to 0$ along each coordinate axis ($q'(t e_\nu) = \mathrm{i} t e_\nu + O(t^2)$) forces $y_{b,1}(0) = 0$, so analyticity gives $y_{b,1}(p) = O_L(|p|)$. Now extract the quadratic $B$-kernel of (9.37): $O(D_Z^3)$ is $O(B^3)$; in $\frac{1}{2} \operatorname{Tr}(\overline{Q}^{-1} D_Z) = \frac{1}{2} \sum_b J_{Z,b} \cdot y_b$, since $J_Z(0) = 0$ and $y_b(0) = 0$, only the product $J_{Z,1}(p) \cdot y_{b,1}(-p) = O_L(|p|^2) \cdot O_L(|p|) = O_L(|p|^3)$ survives at $O(B^2)$! In $-\frac{1}{4} \operatorname{Tr}[(\overline{Q}^{-1} D_Z)^2]$, both $D_Z$ factors must be linearized to $J_{Z,1}(\pm p) Z_{b,2}(0)$, giving $O_L(|p|^2) \cdot O_L(|p|^2) = O_L(|p|^4)$. Thus the entire $O(B^2)$ kernel of (9.37) vanishes to order $\ge 3$ in $p$! $\square$

### 3.3. Regular vs. dual bounds, four-power mass-resolvent gain, and covariance endpoint factorization

On a Bloch cell fiber at coarse momentum $p$ (in centered joint variables $v = (a, \chi)$ with physical cell counting measure $L^4 \sum_l \|a_l\|^2 + \|\chi\|^2 = \sum_{r \in \mathcal{R}_L} \|a_r\|^2 + \|\chi\|^2$), call a joint vector **regular** (with multiplier $C$) if
$$
\|a\|_\infty \le C \mu, \qquad \|\nabla_f a\|_\infty \le C \mu^2, \qquad |\chi| \le C,
$$
and **dual** (with multiplier $C$) if
$$
\|a\|_\infty \le C \mu^3, \qquad |\chi| \le C
$$
(where $\nabla_f$ includes the full Bloch cell-boundary phase). Summing over the $L^4 = \mu^{-4}$ fine residues immediately shows that a regular vector has $\|v\|_{\mathcal{M}(p_R)}^2 \le C' (\mu^{-4}(\mu^4 + \mu^4) + 1) C^2 \le C'' C^2$, while a dual vector has $\|v\|_{\mathcal{M}(p_R)^{-1}}^2 \le \mu^{-4} \mu^{-2} (C \mu^3)^2 + C^2 = 2 C^2$!

**Theorem 3.3 (Four-power mass-resolvent smoothing, inverse regularity, and covariance endpoint factorization).** *Choose $j_{\mathrm{tail}} = 8$ in (9.9) and (9.28), and let a dot denote differentiation along a unit smooth stationary background $(v_B, B) = ((A_0 B, 0), B)$.*
1. *Four-power mass-resolvent smoothing gain:* For any $b \ge 2$, $T_0^b = \mu^{2b} (\Delta + \mu^2)^{-b}$ maps fine cell counting norm $1$ ($\sum_{r \in \mathcal{R}_L} |u_r|^2 = 1$) to supremum $\|T_0^b u\|_\infty \le C_b \mu^2$ and first fine difference $\|\nabla_f T_0^b u\|_\infty \le C_b \mu^3$ (so a final gradient $R_0 T_0^b u$ has supremum $\le C_b \mu^3$). For $b = 4$ (and any $b \ge 4$), the differentiated operator $\partial(T_U^4)|_0$ **retains** this exact mapping bound from cell counting norm $1$ to supremum $C_J \mu^2$ and first difference $C_J \mu^3$.
2. *Dual-to-regular inverse regularity:* Both $(Q_{\mathrm{aux}}(0)^{-1} \oplus I_c)$ and $\overline{Q}_0^{-1}$ (as well as their background derivatives) map dual vectors to regular vectors with multiplier $C_J$.
3. *Endpoint factorization of the covariance difference:* Both $\overline{Q}_0^{-1} - (Q_{\mathrm{aux}}(0)^{-1} \oplus I_c)$ and its first background variation $\partial\big[\overline{Q}^{-1} - (Q_{\mathrm{aux}}^{-1} \oplus I_c)\big]\big|_0$ decompose into a $L$-independent finite sum of products $E_{\mathrm{left}} E_{\mathrm{right}}^*$ through cell counting spaces, where each endpoint map $E_{\mathrm{left}}, E_{\mathrm{right}}$ maps counting norm $1$ to regular bounds with multiplier $C_J$. In particular, on fine link positions $x, z$ (and after one cell-momentum derivative):
   $$
   \left|\nabla_x^k \nabla_z^l \Big[\overline{Q}^{-1} - (Q_{\mathrm{aux}}^{-1} \oplus I_c)\Big](x, z)\right| \le C_J \mu^{2 + k + l} \qquad (k, l \in \{0, 1\})
   $$
   *(and by Lemma 3.2(1), the same holds for the full physical inverse $Q^{-1}$ through first external momentum order), yielding regular bounds on nonlinear stationary Taylor jets through degree three.*

*Proof.*
(1) Let $u$ have cell counting norm $L^4 \sum_{l \in \mathcal{R}_L} |u_l|^2 = 1$. For $k \in \{0, 1\}$ fine differences, $|q(k_l)^k T_0(k_l)^b| \le C_b (\mu(1 + |l|))^k (1 + |l|^2)^{-b} = C_b \mu^k (1 + |l|)^{k - 2b}$. By Cauchy–Schwarz at residue $r \in \mathcal{R}_L$:
$$
\big|(\nabla_f^k T_0^b u)_r\big|^2 \le \left(\sum_{l \in \mathcal{R}_L} |q(k_l)^k T_0(k_l)^b|^2\right) \left(\sum_{l \in \mathcal{R}_L} |u_l|^2\right) \le C_b^2 L^{-4} \mu^{2k} \sum_{l \in \mathbb{Z}^4} (1 + |l|)^{2k - 4b}.
$$
Whenever $b \ge 2$ and $k \in \{0, 1\}$, $2 k - 4 b \le 2 - 8 = -6 < -4$, so the 4D sum converges to a constant, giving $|\nabla_f^k T_0^b u|_r \le C'_b \mu^{2 + k}$! Also, decomposing the centered fine Brillouin zone into $|k| \le 2\mu$ and dyadic annuli $r \sim 2^m \mu$ where $\|\partial_k^s T_0(k)\| \le C_s (\mu/r)^2 r^{-s}$ (and $\|\partial_k^s Q_{\mathrm{aux}}(0, k)^{-1}\| \le C_{J,s} r^{-2-s}$) and integrating by parts $6$ times gives $|(\nabla^k Q_{\mathrm{aux}}(0)^{-1})(x)| \le C_J \sum_{r \ge \mu} r^{2+k}(1 + r|x|)^{-6}$ (folded cell row sum $\sum_x \le C_J \sum_{r \ge \mu} r^{-2+k} \le C'_J \mu^{-2+k}$) and folded cell row sum $\le C_J \mu^k$ for $\nabla_f^k T_0$. Next, expand $\dot{G} w = (\dot{R}_0^* R_0 + R_0^* \dot{R}_0) w$ at site $x$: the constant parts of $\operatorname{ad}(A_0 B)$ on the two incident links $(x, x+e_i)$ and $(x-e_i, x)$ cancel against $w_x$, leaving either $\operatorname{ad}(A_0 B) (\nabla_f w)$ ($O(\mu \|\nabla_f w\|_\infty)$) or $\operatorname{ad}(\nabla_f A_0 B) w$ ($O(\mu^2 \|w\|_\infty)$), so
$$
\|\dot{G} w\|_\infty \le C_J \big(\mu \|\nabla_f w\|_\infty + \mu^2 \|w\|_\infty\big), \qquad \|\dot{T}\|_{2 \to 2} = \|\mu^{-2} T_0 \dot{G} T_0\|_{2 \to 2} \le C_J.
$$
Now differentiate $T_U^4$: $\partial(T_U^4)|_0 = \sum_{a=0}^3 T_0^a \dot{T} T_0^{3-a}$. By the pigeonhole principle on $a + (3 - a) = 3$, **either** $a \ge 2$ (then $\|\dot{T} T_0^{3-a} u\|_2 \le C_J \|u\|_2$, and $T_0^a$ maps counting norm to supremum $O(\mu^2)$ and difference $O(\mu^3)$) **or** $3 - a \ge 2$ (then $w := T_0^{3-a + 1} u$ has $\|w\|_\infty \le C \mu^2, \|\nabla_f w\|_\infty \le C \mu^3$, so $\mu^{-2} \|\dot{G} w\|_\infty \le C_J \mu^{-2}(\mu \cdot \mu^3 + \mu^2 \cdot \mu^2) = C_J \mu^2$, and the left factor $T_0^{a+1}$ has row sum $O(1)$ and difference row sum $O(\mu)$, outputting supremum $O(\mu^2)$ and difference $O(\mu^3)$)!

(2) & (3) Put $L_f := (\sum_{i=0}^8 T_U^i R_U^*) P_{\mathrm{fine}}$, so $\mathcal{L} = L_f + \mu^2 T_U^8 X$. Splitting $8 = 4 + 4$ in the cross terms of $\mathcal{L}^* \mathcal{L}$ and $16 = 4 + 12$ in the frame square writes $\overline{Q} - (Q_{\mathrm{aux}} \oplus I_c) = \sum_\alpha \pm B_\alpha^* C_\alpha$, where every $B_\alpha, C_\alpha$ (and its background derivative) belongs to the finite list
$$
\Big\{ \pi Z_1, \ Z_1, \ P_{\mathrm{frame}}, \ T_U^4 L_f, \ T_U^4 \mu^2 X, \ T_U^{12} \mu^2 X, \ \mu (T_U \otimes I_4)^4 P_{\mathrm{fine}} \Big\}.
$$
Every operator in this list maps $\mathcal{M} \to \ell^2_{\mathrm{cell}}$ with norm $\le C_J$ (§2.3). Moreover, every adjoint maps $\ell^2_{\mathrm{cell}}$ (norm $1$, so $|\xi_{\mathrm{coarse}}| \le 1$ and $\|u_{\mathrm{fine}}\|_2 \le 1$) to **dual** bounds! Indeed:
- For $Z_1^*$ (and $\dot{Z}_1^*$): a fixed fine edge lies on $\le C_J L$ connectors of weight $\le L^{-4}$ and $D \widehat{h}_y$ has column sum $\le C_J L$ (Lemma 2.1), so $|(Z_1^* \xi)_e| \le C_J (L \cdot L^{-4}) |\xi| = C_J L^{-3} = C_J \mu^3$, while coarse frame slots have $|(d'_0{}^* \xi)_y| \le 8 |\xi|$.
- For $(\mu^2 X)^* T_U^4$: $(T_U^4 u)$ has supremum $\le C_J \mu^2$ by part (1); $X^*$ has fine column sum $\le C_J L$ and coarse frame column sum $\le C_J L^4$, so $\mu^2 X^* (T_U^4 u)$ has fine supremum $\le \mu^2 (C_J L)(C_J \mu^2) = C'_J \mu^3$ and frame supremum $\le \mu^2 (C_J L^4)(C_J \mu^2) = C'_J$!
- For $L_f^* T_U^4$: $R_U \big(\sum_{i=0}^8 T_U^{i+4} u\big)$ applies $R_0$ (a fine difference, gaining $\mu$ from $\|\nabla_f T_0^{\ge 4} u\|_\infty \le C_J \mu^3$) or $\dot{R}$ ($O(\mu)$ times $\|T_0^{\ge 4} u\|_\infty \le C_J \mu^2$), giving fine supremum $\le C_J \mu^3$!
- For $\mu P_{\mathrm{fine}}^* (T_U \otimes I_4)^4$: $\mu$ times supremum $O(\mu^2)$ gives $O(\mu^3)$.

Now let $w = (w_a, w_\chi)$ obey dual bounds. By Part (1)'s folded row-sum bounds $\mu^{-2+k}$ ($k \in \{0, 1\}$) for $\nabla_f^k Q_{\mathrm{aux}}(0)^{-1}$, $(Q_{\mathrm{aux}}(0)^{-1} \oplus I_c) w$ has fine supremum $\le C_J \mu^{-2} \cdot \mu^3 = C_J \mu$, fine difference $\le C_J \mu^{-1} \cdot \mu^3 = C_J \mu^2$, and frame supremum $\le C_J$, i.e., **regular** bounds! Next, for $v = \overline{Q}_0^{-1} w$, Proposition 3.1 gives $\|v\|_{\mathcal{M}} \le C_J \|w\|_{\mathcal{M}^{-1}} \le C'_J$. Moving $\overline{Q}_0 - (Q_{\mathrm{aux}}(0) \oplus I_c) = \sum_\alpha \pm B_\alpha^* C_\alpha$ to the right-hand side writes
$$
(Q_{\mathrm{aux}}(0) \oplus I_c) v = w - \sum_\alpha \pm B_\alpha^* (C_\alpha v);
$$
since $\|C_\alpha v\|_2 \le C_J \|v\|_{\mathcal{M}} \le C''_J$ and $B_\alpha^*$ maps $\ell^2_{\mathrm{cell}}$ to dual bounds, the right-hand side obeys dual bounds, so applying $(Q_{\mathrm{aux}}(0)^{-1} \oplus I_c)$ proves that $v = \overline{Q}_0^{-1} w$ obeys **regular** bounds! For the background derivative $\partial(\overline{Q}^{-1})|_0 w = -\overline{Q}_0^{-1} \dot{\overline{Q}}_0 (\overline{Q}_0^{-1} w)$, we need $\dot{Q}_{\mathrm{aux}}(0)$ to map a regular vector $v_{\mathrm{reg}}$ (paired with the smooth background $A_0 B$, which is also regular!) to dual bounds ($O_J(\mu^3)$): for a constant fine link potential $A_i(x) \equiv A_i$, $d_1 A = 0$ so every plaquette curvature $k(\mathrm{e}^{A_i}\mathrm{e}^{A_l}\mathrm{e}^{-A_i}\mathrm{e}^{-A_l}) = [A_i, A_l] + O(A^3)$ starts at **quadratic** order $O(A^2)$, meaning $A_{\mathrm{base}}(\mathrm{e}^A) = O(A^4)$ and $\mathcal{C}_3 r_3(\mathrm{e}^A) = O(A^6)$ (**even when $\mathfrak{g} = \mathfrak{su}(3)$ has a nonzero symmetric cubic tensor $d_{abc}$!**). Thus $D^3 F_{\mathrm{loc}}(0)$ (and the quadratic correction in (9.32)) vanishes identically when all three link slots are constants, forcing at least one of the two regular slots $(A_0 B, v_{\mathrm{reg}})$ to carry a fine difference $O(\mu^2)$ times the other slot's $O(\mu)$, giving $O_J(\mu^3)$! The gauge and mass derivatives in $\dot{Q}_{\mathrm{aux}}(0) v_{\mathrm{reg}}$ likewise give $O_J(\mu^3)$, proving dual bounds and hence regularity of $\partial(\overline{Q}^{-1})|_0 w$. Finally, the resolvent identity
$$
\overline{Q}^{-1} - (Q_{\mathrm{aux}}^{-1} \oplus I_c) = -\sum_\alpha \pm \big(\overline{Q}^{-1} B_\alpha^*\big) \Big(C_\alpha (Q_{\mathrm{aux}}^{-1} \oplus I_c)\Big)
$$
(and its Leibniz background derivative) expresses the difference as a bounded sum of products $E_{\mathrm{left}} E_{\mathrm{right}}^*$ where both $\overline{Q}^{-1} B_\alpha^*$ and $(Q_{\mathrm{aux}}^{-1} \oplus I_c) C_\alpha^*$ map $\ell^2_{\mathrm{cell}}$ to regular vectors, yielding $|\nabla_x^k \nabla_z^l [\overline{Q}^{-1} - (Q_{\mathrm{aux}}^{-1} \oplus I_c)](x, z)| \le C_J \mu^{2+k+l}$ by cell-zone integration and Cauchy–Schwarz. $\square$

---

## 4. Vector and ghost continuum-comparison symbol jets

On the fine lattice, the period-limit mixed second field variation per fine site of $\operatorname{Tr} \log X$ ($X \in \{Q_{\mathrm{aux}}, G_U\}$) on unscaled unit-amplitude fine plane waves at external fine momenta $(\xi, -\xi)$ has integrand ($k \in [-\pi, \pi]^4$):
$$
I_X(k; \xi) := \operatorname{tr}\!\Big(X(0, k)^{-1} X_{12}(k; \xi, -\xi) - X(0, k)^{-1} X_2(k + \xi; -\xi) X(0, k + \xi)^{-1} X_1(k; \xi)\Big). \tag{9.42}
$$
Compare $Q_{\mathrm{aux}}$ and $G_U$ against the continuum background-field Feynman-gauge Yang–Mills vector and ghost operators
$$
\big(X_{\mathrm{YM}}^{\mathrm{vec}}\big)_{il} := -D^2 \delta_{il} + 2 \operatorname{ad} F_{li}, \qquad X_{\mathrm{YM}}^{\mathrm{sc}} := -D^2, \qquad D_i := \partial_i + \operatorname{ad} A_i, \qquad F_{li} := \partial_l A_i - \partial_i A_l + [A_l, A_i], \tag{9.43}
$$
where $\partial_i$ has symbol $\mathrm{i} k_i$ on $\mathrm{e}^{\mathrm{i} k \cdot x}$, so both flat symbols at $A = 0$ are $(\sum_{i=1}^4 k_i^2) I$.

**Lemma 4.1 (Fine-annulus continuum symbol jet comparison; Lemma 9.5).** *Pair $Q_{\mathrm{aux}}$ with $X_{\mathrm{YM}}^{\mathrm{vec}}$ and $G_U$ with $X_{\mathrm{YM}}^{\mathrm{sc}}$. There exist stage constants $r_*, c_* > 0$ (small) and $C_* > 0$ (large), chosen **before** $L$, such that whenever $k \in \mathbb{R}^4$ and complex external fine momenta $\xi_i \in \mathbb{C}^4$ satisfy*
$$
C_* \mu \le r := |k| \le r_*, \qquad \sum_i |\xi_i| \le c_* r,
$$
*then for every subset $I$ of $j = |I| \in \{0, 1, 2\}$ external unit-amplitude fine field variations and every partial sum $q$ of $\{\xi_i\}_{i \in I}$:*
$$
\left\|X_I(k + q; \xi_i, i \in I) - X_{\mathrm{YM}, I}(k + q; \xi_i, i \in I)\right\| \le C_J \, r^{2 - j} \left(r + \frac{\mu^2}{r^2}\right) \qquad (j \in \{0, 1, 2\}). \tag{9.44}
$$
*Consequently, shrinking $r_*, c_*$ and enlarging $C_*$ if needed, on the annulus $C_* \mu \le r \le r_*$ the flat resolvents and full integrands (9.42) satisfy*
$$
\left\|X(0, k + q)^{-1} - X_{\mathrm{YM}}(0, k + q)^{-1}\right\| \le C_J \, r^{-2} \left(r + \frac{\mu^2}{r^2}\right), \qquad \big|I_X(k; \xi) - I_{X_{\mathrm{YM}}}(k; \xi)\big| \le C_J \, r^{-2} \left(r + \frac{\mu^2}{r^2}\right),
$$
*and by Cauchy's integral formula on disks of radius $c'_J r$ in external $\xi$ (or internal $k$), $m$ momentum derivatives multiply these error bounds by $C_{J,m} r^{-m}$; in particular, the quadratic $\xi$-jet error of $I_X(k; \xi)$ is bounded by $C_J r^{-4}(r + \mu^2 / r^2) = C_J(r^{-3} + \mu^2 r^{-6})$.*

*Proof.*
1. *Classical action jets of $S_{\mathrm{loc}}(\mathrm{e}^A)$ (9.45):* Because $\|r_3\|_{\sigma_J, s_{\mathrm{path}}} \le R_{3,*}(J)$, $\|r_4\|_{\sigma_J, s_{\mathrm{path}}} \le R_{4,*}(J)$, and $\|\ell\|_{\ell_{c_J}^1} \le C_J$ are unscaled fine-lattice bounds fixed before $L$, the degree-$2, 3, 4$ fine-translation Taylor symbols of $F_{\mathrm{loc}}(A) = S_{\mathrm{loc}}(\mathrm{e}^A)$ are holomorphic on a uniform fine momentum strip $|\operatorname{Im}(\cdot)| < c'_J$ with bounds $C_J$ independent of $L$. Thus when all independent momenta have modulus $\le C r$, any Taylor remainder of total momentum degree $\ge m$ is bounded by $C_J r^m$.
   - *Degree 2 ($j = 0$):* $D^2 F_{\mathrm{loc}}(0) = K = d_1^* H_g d_1$. Since $d_1(k + q) = \mathrm{i}(k + q) \wedge + O(r^2)$ and $H_g(0) = I_6$ (`wilson_linear_flow.md` Theorem 2.2), $K(k + q) = \big(\sum_i (k_i + q_i)^2\big) I_4 - (k + q)(k + q)^t + O(r^3)$.
   - *Degrees 3 and 4 ($j = 1, 2$):* On a plaquette $p = (x; i < l)$, Baker–Campbell–Hausdorff expansion of $U_p = \mathrm{e}^{A_i(x)} \mathrm{e}^{A_l(x+e_i)} \mathrm{e}^{-A_i(x+e_l)} \mathrm{e}^{-A_l(x)}$ gives $\log U_p = (d_1 A)_{il} + [A_i, A_l] + (\text{higher field or difference order})$, and $k(\mathrm{e}^X) = X + O(X^3)$, $s(\mathrm{e}^X) = \frac{1}{2}|X|^2 + O(X^4)$. In $A_{\mathrm{base}}(\mathrm{e}^A) = c_d \sum_p s(U_p) + \frac{1}{2} \sum_p |(\ell_U k)_p|^2$, differentiating an $\ell_U$ transporter at cubic degree leaves two linearized curvatures ($O(r^2)$, whereas the leading cubic term is $O(r^1)$), and at quartic degree leaves at least one linearized curvature ($O(r^1)$, whereas the leading quartic term is $O(r^0)$). Using $c_d I_6 + \ell(0)^* \ell(0) = H_g(0) = I_6$, the lowest-momentum cubic and quartic polynomials of $A_{\mathrm{base}}(\mathrm{e}^A)$ are therefore identical to those of $\frac{1}{2} \int \sum_{i<l} |\partial_i A_l - \partial_l A_i + [A_i, A_l]|^2$:
     $$
     \sum_{1 \le i < l \le 4} \big\langle \partial_i A_l - \partial_l A_i, \, [A_i, A_l] \big\rangle \quad (\text{degree } 3, \ O(r)), \qquad \frac{1}{2} \sum_{1 \le i < l \le 4} \big|[A_i, A_l]\big|^2 \quad (\text{degree } 4, \ O(1)).
     $$
     Meanwhile, in $\mathcal{C}_3 r_3$, every curvature slot must be varied: at field degree $3$ all three are linearized ($O(r^3)$), and at field degree $4$ at least two are linearized ($O(r^2)$); in $\mathcal{C}_4 r_4$ at field degree $4$, all four are linearized ($O(r^4)$). Subtracting the continuum Yang–Mills action polynomials from $D^2 F_{\mathrm{loc}}(A)$ therefore leaves error
     $$
     \left\|(D^2 F_{\mathrm{loc}})_I - (\operatorname{Hess} S_{\mathrm{YM}})_I\right\| \le C_J \, r^{3 - j} \qquad (j = |I| \in \{0, 1, 2\}). \tag{9.45}
     $$
   - *Left-exponential coordinate change (9.32):* In $H_{\mathrm{loc}}(A)[a, b] = D^2 F_{\mathrm{loc}}(A)[L_A a, L_A b] + D F_{\mathrm{loc}}(A)[E_A(a, b)]$, $L_A - I = -\frac{1}{2} \operatorname{ad} A + O(A^2)$ and $E_A = O(A)$. At $j = 1$, differentiating $L_A - I$ multiplies the quadratic kernel $K = O(r^2)$, giving $O(r^2) = O(r^{3-1})$, while $D F_{\mathrm{loc}}(0) = 0$ and $E_0 = 0$ kill the second term. At $j = 2$, differentiating $L_A - I$ once or twice multiplies a cubic ($O(r)$) or quadratic ($O(r^2)$) kernel, and in $D F_{\mathrm{loc}} \cdot E_A$ one derivative hits each factor so $D^2 F_{\mathrm{loc}}(0) = O(r^2)$ multiplies $D E_0 = O(1)$, all of size $\le C_J r \le C_J r^{3-2}$ (for $r \le r_* \le 1$).
   - *Continuum Hessian identity:* Varying $S_{\mathrm{YM}}(A) = \frac{1}{4} \int \sum_{i,l} \langle F_{il}, F_{il} \rangle$ in $(a, b)$ gives $\frac{1}{2} \int \sum_{i,l} \big(\langle D_i b_l - D_l b_i, D_i a_l - D_l a_i \rangle + \langle F_{il}, [a_i, b_l] + [b_i, a_l] \rangle\big)$. Using $i \leftrightarrow l$ antisymmetry and $D_i^* = -D_i$, the first term is $\int \sum_{i,l} \langle b_i, (-D^2 \delta_{il} + D_l D_i) a_l \rangle = \int \sum_{i,l} \langle b_i, (-D^2 \delta_{il} + D_i D_l + \operatorname{ad} F_{li}) a_l \rangle$ (since $[D_l, D_i] = \operatorname{ad} F_{li}$), and the second term is $\int \sum_{i,l} \langle F_{il}, [b_i, a_l] \rangle = \int \sum_{i,l} \langle b_i, \operatorname{ad} F_{li} \, a_l \rangle$, totaling $-D^2 \delta_{il} + D_i D_l + 2 \operatorname{ad} F_{li}$.

2. *Gauge-fixing symbols:* Expanding $(R_U u)_{x, x+e_i} = u_x - \operatorname{Ad}(\mathrm{e}^{A_i(x)}) u_{x+e_i}$ on shifted momenta of size $O(r)$ gives $R_0 = -\partial_i + O(r^2)$, $R_{g,1}(A_i) = -\operatorname{ad}(A_i) + O(r)$, and $R_{g,2} = O(1)$ (which at $j = 2$ pairs against $R_0^* = O(r)$, producing error $O(r) = O(r^{3-2})$). Thus $(R_U R_U^*)_I - (-D_i D_l)_I = O(r^{3-j})$ (cancelling $+D_i D_l$ in $\operatorname{Hess} S_{\mathrm{YM}}$!) and $(R_U^* R_U)_I - (-D^2)_I = O(r^{3-j})$.

3. *Mass-regulator terms:* For $C_* \mu \le r \le r_*$ with $r_*$ and $c_*$ small, $|\Delta(k + q) + \mu^2| \ge c r^2$, while $\|(G_U)_1\| \le C_J r$ and $\|(G_U)_2\| \le C_J$. Differentiating $T_U = \mu^2 G_U^{-1}$ gives $\|(T_U)_I\| \le C_J (\mu^2 / r^2) r^{-j}$ ($j = |I| \le 2$). Since $\mu^2 / r^2 \le C_*^{-2} \le 1$, every term in $(\sum_{i=0}^{j_{\mathrm{tail}}} T_U^i)^2 - I$ contains at least one $T_U$ factor, so combining with $\|(R_U)_{I'}\| \le C_J r^{1 - |I'|}$ yields
   $$
   \left\|\left(R_U \left[\left(\sum_{i=0}^{j_{\mathrm{tail}}} T_U^i\right)^2 - I\right] R_U^*\right)_I\right\| \le C_J \frac{\mu^2}{r^2} r^{2 - j}, \qquad \left\|\Big(\mu^2 (T_U \otimes I_4)^{j_{\mathrm{tail}}}\Big)_I\right\| \le C_J \mu^2 \left(\frac{\mu^2}{r^2}\right)^{j_{\mathrm{tail}}} r^{-j} \le C_J \frac{\mu^2}{r^2} r^{2 - j},
   $$
   and in $G_U = R_U^* R_U + \mu^2 I$ the mass $\mu^2 I$ ($j = 0$) satisfies $\mu^2 = (\mu^2 / r^2) r^2$. Summing (1)–(3) proves (9.44).

4. *Resolvent and Cauchy derivative bounds:* Since $\|X_{\mathrm{YM}}(0, k + q)^{-1}\| = |k + q|^{-2} \le C r^{-2}$ for $c_* \le \frac{1}{4}$, choosing $r_*$ small and $C_*$ large makes $\|X(0, k+q) - X_{\mathrm{YM}}(0, k+q)\| \le C_J r^2(r_* + C_*^{-2}) \le \frac{1}{2} \|X_{\mathrm{YM}}(0, k+q)^{-1}\|^{-1}$, so $\|X(0, k+q)^{-1}\| \le 2 C r^{-2}$ and $X_0^{-1} - X_{\mathrm{YM},0}^{-1} = -X_0^{-1}(X_0 - X_{\mathrm{YM},0}) X_{\mathrm{YM},0}^{-1}$ has norm $\le C'_J r^{-2}(r + \mu^2 / r^2)$. Telescoping (9.42) using $\|X_1\| \le C_J r$, $\|X_{12}\| \le C_J$ gives $|I_X(k; \xi) - I_{X_{\mathrm{YM}}}(k; \xi)| \le C_J r^{-2}(r + \mu^2 / r^2)$ for $|\xi| \le c_* r$, and Cauchy's integral formula on $|\xi| = \frac{1}{2} c_* r$ (or internal disks $|\delta k| = c'_J r$) gives a factor $O(r^{-1})$ per momentum derivative. $\square$

---

## 5. One-loop kinetic coefficient, loop curvature remainder, and telescoping endpoint sum

### 5.1. Fine Ward identity, coarse pullback scaling, and continuum integral $-\frac{11 C_A}{24\pi^2} \log L$ (9.38)–(9.41)

Let $\Gamma_{\mathrm{ref}}(A) := \frac{1}{2} \operatorname{Tr} \log Q_{\mathrm{aux}} - \operatorname{Tr} \log G_U$ ((9.38)), and let $K_{\mathrm{ref}}(\xi)$ be its period-limit quadratic precision per fine site at fine external momentum $\xi$. Fine gauge invariance and $D \Gamma_{\mathrm{ref}}(0) = 0$ imply the two-sided Ward identities $K_{\mathrm{ref}}(\xi) q(\xi) = 0$ and $q(-\xi)^t K_{\mathrm{ref}}(\xi) = 0$. Sending $\xi \to 0$ along each axis ($q(\xi) = \mathrm{i} \xi + O(|\xi|^2)$) forces $K_{\mathrm{ref}}(0) = 0$. Expanding $(K_{\mathrm{ref}}(\xi))_{ij} = \sum_{a=1}^4 c_{ij,a} \xi_a + O(|\xi|^2)$ (tensored with $\langle \cdot, \cdot \rangle$ by Lemma 0.1(2)), the $O(\xi^2)$ terms of $K_{\mathrm{ref}}(\xi) q(\xi) = 0$ and $q(-\xi)^t K_{\mathrm{ref}}(\xi) = 0$ give $c_{ij,a} + c_{ia,j} = 0$ and $c_{ij,a} + c_{aj,i} = 0$, so $c_{ij,a}$ is totally alternating in $(i, j, a) \in \{1, 2, 3, 4\}^3$! Because $Q_{\mathrm{aux}}$ and $G_U$ are invariant under **unsigned** axis permutations $S_4$, if $(i, j, a)$ are three distinct indices, the transposition $\tau = (i \ j) \in S_4$ gives $c_{ji,a} = c_{ij,a} = -c_{ji,a} \implies c_{ij,a} = 0$, proving
$$
K_{\mathrm{ref}}(0) = 0, \qquad D_\xi K_{\mathrm{ref}}(0) = 0. \tag{9.39}
$$
Pulling $\Gamma_{\mathrm{ref}}$ back along $A = A_0 B$ yields per coarse cell (since fine translation invariance pairs each alias $k_l = (p + 2\pi l)/L$ only with $-k_l$, and there are $L^4$ fine sites per coarse cell):
$$
K_{\mathrm{ref}}^{\mathrm{pull}}(p) = L^4 \sum_{l \in \mathcal{R}_L} A_{0,l}(p)^* K_{\mathrm{ref}}\!\left(\frac{p + 2\pi l}{L}\right) A_{0,l}(p). \tag{9.40}
$$
For $l \neq 0$, $A_{0,l}(p) = O(|p|^J)$ ($J \ge 4$), so the $l \neq 0$ terms vanish to order $\ge 2 J \ge 8$ at $p = 0$! At $l = 0$, (9.39) kills any derivative hitting $A_{0,0}(p)$ at quadratic order, while $A_{0,0}(0) = L^{-1} I_4$ and the chain rule on $K_{\mathrm{ref}}(p / L)$ give $L^4 \cdot L^{-2} \cdot L^{-2} [K_{\mathrm{ref}}]^{(2)}(p) = [K_{\mathrm{ref}}]^{(2)}(p)$ — exact scale-factor cancellation $L^4 L^{-2} L^{-2} = 1$! Meanwhile, by Proposition 2.2 ((9.27)), the full physical determinant precision $K_{\mathrm{loop}}(p)$ is coarse-gauge invariant and full-$H$-invariant, so $K_{\mathrm{loop}}(0) = 0$, $D_p K_{\mathrm{loop}}(0) = 0$, and $H$-symmetry restricts its quadratic jet to $K_{\mathrm{loop}, ii}^{(2)}(p) = a p_i^2 + b \sum_{j \neq i} p_j^2$, $K_{\mathrm{loop}, ij}^{(2)}(p) = c p_i p_j$ ($i \neq j$); coarse Ward closure $\sum_j K_{\mathrm{loop}, ij}^{(2)}(p) p_j = 0$ forces $a = 0$ and $c = -b$, hence
$$
K_{\mathrm{loop}}^{(2)}(p) = u_{g,\mathrm{det}} [K']^{(2)}(p) \tag{9.41}
$$
since $H'_g(0) = I_6$ gives $[K']^{(2)}(p) = (\sum_j p_j^2) I_4 - p p^t$. By Lemma 3.2(2) ((9.37), zero quadratic jet for $Q - \overline{Q}$) and Lemma 2.3 ($\|K_{\Gamma_{\mathrm{cmp}}}\|_{L^\infty(U_{c_J}^4)} \le C_J \implies \|[K_{\Gamma_{\mathrm{cmp}}}]^{(2)}\| \le C'_J$ by Cauchy), $u_{g,\mathrm{det}}$ differs by at most $C_J$ from the transverse $\tau^2$-coefficient of $\int_{[-\pi,\pi]^4} \big(\frac{1}{2} I_{Q_{\mathrm{aux}}}(k; \tau e_m) - I_{G_U}(k; \tau e_m)\big) \frac{\mathrm{d}^4 k}{(2\pi)^4}$ evaluated on unit polarization $T e_n$ ($n \neq m$, $\langle T, T \rangle = 1$, $\operatorname{tr}_{\mathfrak{g}}((\operatorname{ad} T)^2) = -C_A$).

Split $[-\pi, \pi]^4$ into three regions:
1. *Inner ball $|k| \le C_* \mu$:* Using (9.29) on coarse fiber $q = L k$ gives $\|Q_{\mathrm{aux}}(0, k + q')^{-1}\| \le C_J \mu^{-2}$ and $\|G_0(k + q')^{-1}\| \le \mu^{-2}$ on $|\xi| \le c'_J \mu$, while vertices scale as $O_J(\mu^{2-j})$, so $|I_X(k; \xi)| \le C_J \mu^{-2}$, Cauchy gives $\tau^2$-coefficient $\le C_J \mu^{-4}$, and multiplying by $\operatorname{Vol}(|k| \le C_* \mu) = O(\mu^4)$ contributes $\le C_J$!
2. *Outer region $|k| \ge r_*$:* Here $\Delta(k) \ge c(r_*) > 0$, so flat inverses and vertices are $O_J(1)$ on $|\xi| \le c''_J$, contributing $\le C_J$.
3. *Fine annulus $C_* \mu \le r = |k| \le r_*$:* By Lemma 4.1, the lattice-minus-continuum $\tau^2$-error integrates to $\le C_J \int_{C_* \mu}^{r_*} r^{-4}(r + \mu^2 / r^2) \, r^3 \mathrm{d}r = C_J \int_{C_* \mu}^{r_*} (1 + \mu^2 / r^3) \, \mathrm{d}r \le C'_J$! It remains only to integrate the continuum integrand $\frac{1}{2} I_{X_{\mathrm{YM}}^{\mathrm{vec}}}(k; \tau e_m) - I_{X_{\mathrm{YM}}^{\mathrm{sc}}}(k; \tau e_m)$:
   - *Orbital part ($-D^2$):* On $A^{(1)} = T e_n \mathrm{e}^{\mathrm{i} \tau x_m}$ ($n \neq m$), $\partial_n(\mathrm{e}^{\pm \mathrm{i} \tau x_m}) = 0$, so $X_1^{\mathrm{orb}} = X_2^{\mathrm{orb}} = -2 \mathrm{i} k_n \operatorname{ad} T$, while $X_{12}^{\mathrm{orb}} = -2 (\operatorname{ad} T)^2$ is independent of $\tau$. Since $\operatorname{tr}_{\mathfrak{g}}((-2 \mathrm{i} k_n \operatorname{ad} T)^2) = (-4 k_n^2)(-C_A) = +4 C_A k_n^2$, the $4$ vector components (weight $+\frac{1}{2}$) minus $1$ ghost scalar (weight $-1$) have net weight $\frac{4}{2} - 1 = +1$ and bubble integrand $-\frac{4 C_A k_n^2}{r^2 |k + \tau e_m|^2}$, whose $\tau^2$-coefficient ($\hat{k} := k/r$) is $4 C_A r^{-4}(\hat{k}_n^2 - 4 \hat{k}_n^2 \hat{k}_m^2)$. Using the 4D spherical averages $\langle \hat{k}_n^2 \rangle_{S^3} = \frac{1}{4}$ and $\langle \hat{k}_n^2 \hat{k}_m^2 \rangle_{S^3} = \frac{1}{24}$ ($n \neq m$) gives $+\frac{C_A}{3 r^4}$.
   - *Vector curvature spin part ($+2 \operatorname{ad} F_{li}$):* Let $E_{nm} = +1, E_{mn} = -1$ ($\operatorname{tr} E = 0$, $\operatorname{tr}(E^2) = -2$). Then $X_1^{\mathrm{curv}} = +2 \mathrm{i} \tau \operatorname{ad} T \otimes E$, $X_2^{\mathrm{curv}} = -2 \mathrm{i} \tau \operatorname{ad} T \otimes E$, and $X_{12}^{\mathrm{curv}} = 0$ (equal polarizations commute). Their trace is $(4 \tau^2)(-C_A)(-2) = +8 C_A \tau^2$; multiplying by $r^{-4}$ and $-\frac{1}{2}$ (bubble minus sign times $\frac{1}{2} \operatorname{Tr} \log Q_{\mathrm{aux}}$) gives $-\frac{4 C_A}{r^4}$ (cross orbital-spin trace vanishes since $\operatorname{tr} E = 0$).
   Adding $+\frac{C_A}{3 r^4} - \frac{4 C_A}{r^4} = -\frac{11 C_A}{3 r^4}$ and integrating with $\frac{\mathrm{d}^4 k}{(2\pi)^4} = \frac{\operatorname{Area}(S^3)}{(2\pi)^4} r^3 \mathrm{d}r = \frac{r^3 \mathrm{d}r}{8 \pi^2}$ yields
   $$
   \int_{C_* \mu < |k| < r_*} \left(-\frac{11 C_A}{3 |k|^4}\right) \frac{\mathrm{d}^4 k}{(2\pi)^4} = -\frac{11 C_A}{24 \pi^2} \int_{C_* L^{-1}}^{r_*} \frac{\mathrm{d}r}{r} = -\frac{11 C_A}{24 \pi^2} \log L + O_J(1),
   $$
   proving $|u_{g,s} + \frac{11 C_A}{24\pi^2} \log L| \le C_J$ (since the inherited loop term below has zero quadratic jet, $u_{g,s} = u_{g,\mathrm{det}}$). Explicitly:
   - For $G = \operatorname{SU}(2)$ ($C_A = 8$): $u_{g,s} = -\frac{11}{3\pi^2} \log L + O_J(1)$.
   - For $G = \operatorname{SU}(3)$ ($C_A = 18$): $u_{g,s} = -\frac{33}{4\pi^2} \log L + O_J(1)$.

### 5.2. Fourth-order zero of $K_{\mathrm{res}}$, double-difference contraction of $r_2$, and $\kappa$-derivative (9.46)–(9.47)

Set $K_{\mathrm{res}}(p) := K_{\mathrm{loop}}(p) - u_{g,s} K'(p)$. Both terms are periodic, analytic on $U_{c_J}^4$ with $\|K_{\mathrm{res}}\| \le C_J L^4$, Ward-closed, and $H$-invariant, and $K_{\mathrm{res}}(p)$ vanishes through **second** order at $p = 0$ by (9.41). Conjugating $K_{\mathrm{res}}(p)$ to link-midpoint waves $u_i \mathrm{e}^{\mathrm{i} p \cdot (x + e_i/2)}$ multiplies row $i$ by $\mathrm{e}^{-\mathrm{i} p_i / 2}$ and column $j$ by $\mathrm{e}^{\mathrm{i} p_j / 2}$; under total coordinate inversion $\sigma = -I_4 \in H$, midpoint links carry **no** basepoint shift phase ($\sigma(x + e_i/2) = -x - e_i/2$, simply negating vector components $(-1)^2 = +1$), so the midpoint symbol $\widetilde{K}_{\mathrm{res}}(p) = \widetilde{K}_{\mathrm{res}}(-p)$ is strictly **even** in $p$! Hence its cubic jet at $p = 0$ vanishes identically, and since all jets of order $\le 2$ already vanish, returning to initial-vertex waves preserves $D_p^\beta K_{\mathrm{res}}(0) = 0$ for $|\beta| \le 3$ (a **fourth-order zero** $s = 4$!). Applying Theorem 6.3(1) of `wilson_linear_flow.md` ($n = 2$, $s = 4 \mapsto s - 2 = 2$) to $\frac{1}{2} K_{\mathrm{res}}(p)$ produces an $H$-symmetric curvature array $r'_{2,\mathrm{det}}$ with $\|r'_{2,\mathrm{det}}\|_{\sigma_{J'}, s_{\mathrm{path}}} \le C_J L^4$ and vanishing value and first momentum derivatives at $p = 0$.

Now add the pullback of the incoming loop term $(\mathcal{C}_2 r_2)(U(a(B)))$ ($\|r_2\|_{\sigma_J, s_{\mathrm{path}}} \le \Upsilon$). Because $r_2$ starts at quadratic field order, its degree-two $B$-coefficient evaluates $r_2$ solely on the linear curvature $d_1 A_{\mathrm{tr}} B = d_1 A_0 B = \Psi d'_1 B$. Let $h_{\mathrm{loop}}(\xi)$ be the two-curvature Fourier symbol of $\mathcal{C}_2 r_2$, which satisfies $\|h_{\mathrm{loop}}\|_{\ell_{\sigma_J/2}^1} \le C_J \Upsilon$, $h_{\mathrm{loop}}(0) = 0$, and $D_\xi h_{\mathrm{loop}}(0) = 0$. Applying the Hadamard preimage of `wilson_linear_flow.md` Lemma 6.1(2) **twice** (using $q_i(\xi) = -\mathrm{e}^{\mathrm{i} \xi_i} q_i^*(\xi)$ on the first factor) factors one fine difference onto each side:
$$
h_{\mathrm{loop}}(\xi) = \sum_{i,j=1}^4 q_i(\xi)^* h_{ij}(\xi) q_j(\xi), \qquad \|h_{ij}\|_{\ell_\omega^1(\mathbb{Z}^4)} \le C_J \Upsilon, \tag{9.46}
$$
and its coarse action pullback per coarse cell is
$$
L^4 \sum_{l \in \mathcal{R}_L} (d_{1,l} A_{0,l}(p))^* h_{\mathrm{loop}}(k_l) (d_{1,l} A_{0,l}(p)) = L^4 \sum_{i,j=1}^4 \sum_{l \in \mathcal{R}_L} \big(q_i(k_l) d_{1,l} A_{0,l}(p)\big)^* h_{ij}(k_l) \big(q_j(k_l) d_{1,l} A_{0,l}(p)\big). \tag{9.47}
$$
Each factor $q_j(k_l) d_{1,l} A_{0,l}(p)$ applies **two** fine differences to $A_{0,l}(p)$ ($2 \le J - 2$ since $J \ge 4$!): at $l = 0$ it is bounded by $C_J L^{-1} \cdot L^{-2} = C_J L^{-3}$, and at $l \neq 0$ by $C_J L^{-1}(1+|l|)^{-1}\omega_J(l) \cdot (1+|l|)^2 L^{-2} = C_J L^{-3}(1+|l|)\omega_J(l)$ (`wilson_linear_flow.md` (8.19)). Summing over $l \in \mathcal{R}_L$ and multiplying by $L^4$ bounds (9.47) on the coarse strip by $C_J L^4 (L^{-3})^2 \Upsilon = C_J L^{-2} \Upsilon$! Moreover, (9.47) vanishes to **fourth** order at $p = 0$ (at $l = 0$, $d_{1,0}$ vanishes to order $1$ on each side and $h_{\mathrm{loop}}(p/L)$ to order $2$, giving $1 + 2 + 1 = 4$; at $l \neq 0$, each $A_{0,l}(p)$ vanishes to order $J \ge 4$, giving $2 J \ge 8$) and is Ward-closed by $d_1 A_0 = \Psi d'_1$! Thus the inherited loop term makes **zero** contribution to $u_{g,s}$, lifts by Theorem 6.3(1) ($n = 2, s = 4$) to $r'_{2,\mathrm{inh}}$ of norm $\le C_J L^{-2} \Upsilon$ with $r'_{2,\mathrm{inh}}(0) = 0$ and $D_p r'_{2,\mathrm{inh}}(0) = 0$, and agrees **identically** with its finite-mesh symbol at all real mesh points (so the finite-mesh error remains $\le C_L \mathrm{e}^{-c_L n_s} \le C_L \Upsilon \mathrm{e}^{-c_L n_s}$ since $\Upsilon \ge 1$). Adding $r'_2 := r'_{2,\mathrm{det}} + r'_{2,\mathrm{inh}}$ proves (9.4) and completes Theorem 1.1.

*(Uniform $\kappa$-derivative, Theorem 9.6):* Since $a_i(p)$ in (8.10) is independent of $\kappa$ while each noise summand carries $\kappa^{-1}$, $\partial_\kappa \widehat{\mathcal{G}}_i = s_m \partial_\kappa R_i$ preserves all pole cancellations (8.13), (8.18), (8.22) and zero-momentum values ($\partial_\kappa H_g(0) = 0$, $\partial_\kappa A_{0,0}(0) = 0$), yielding uniform pre-ratio bounds on $\partial_\kappa r_3, \partial_\kappa r_4$ and $\partial_\kappa u_{g,s} = O_J(1)$ across any compact interval $I_\kappa \Subset (0, \infty)$.

### 5.3. Multi-step telescoping endpoint sum for $\sum_{j=s}^{s+m-1} u_{g,j}$

While Theorem 1.1 bounds $|u_{g,j} + \frac{11 C_A}{24\pi^2} \log L| \le C_J$ at a single step, summing $m$ steps naively would yield error $m C_J$. Following the infrared-slab endpoint comparison invoked in `screening.md` §2, we prove that the accumulated error over $m$ consecutive steps telescopes to $O(1)$ independently of $m$:

**Theorem 5.1 (Telescoping multi-step pure-gauge kinetic sum).** *Along a constant-index Wilson stationary history ($J_s = J \ge 6$, fixed ratio $L$), for every $0 < d \le 1$ define the slab-cut endpoint functional $P_s(d)$ as the infinite-period transverse $t^2$-coefficient per site on opposite waves $X e_1 \mathrm{e}^{\pm \mathrm{i} t x_0}$ ($|X| = 1$) of*
$$
E_{s,d}(U) := \frac{1}{2} \log \det_d\!\big(H_{\mathrm{cl},s}(U) + R_U R_U^*\big) - \log \det_d(R_U^* R_U),
$$
*where $H_{\mathrm{cl},s}(U)$ is the left-link Hessian of $S_{\mathrm{loc},s}(U)$ and $\det_d M := \det(\Pi_d M \Pi_d + I - \Pi_d)$ projects onto modes with $|p_3| > d$. Then there exists a constant $C_g > 0$ independent of $d, s, m, N$ such that*
$$
\left|P_s(d) + \frac{11 C_A}{24 \pi^2} \log(1/d)\right| \le C_g \quad (0 < d \le 1), \qquad u_{g,s} = \lim_{d \downarrow 0} \big[P_{s+1}(d) - P_s(L d)\big],
$$
*and consequently, uniformly in start $s$, interval length $m \ge 1$, period, and depth $N \ge s + m$:*
$$
\left|\sum_{j=s}^{s+m-1} u_{g,j} + m \, \frac{11 C_A}{24 \pi^2} \log L\right| \le 2 C_g.
$$

*Proof.*
1. *Uniform slab asymptotics of $P_s(d)$:* At fixed $r = |p| \in (0, r_*]$ with $|p_3| > d > 0$, send the auxiliary mass $\mu \downarrow 0$ in $\Gamma_{\mathrm{ref}}$ ((9.38)). By Lemma 4.1, for $\mu \le r / C_*$, the quadratic $t^2$-integrand differs from its continuum value $\frac{4 C_A}{r^4}(\omega_1^2 - 4 \omega_1^2 \omega_0^2 - 1)$ ($\omega = p/r$) by at most $C_J(r^{-3} + \mu^2 r^{-6})$, so letting $\mu \downarrow 0$ leaves an integrable error $\le C_J r^{-3}$ ($\int_{|p| \le r_*} r^{-3} \mathrm{d}^4 p < \infty$), while $|p| \ge r_*$ is $O_J(1)$. On the spherical shell $d < |p| < 1$, the continuum integral equals $-\frac{11 C_A}{24\pi^2} \log(1/d)$; in each dyadic shell $2^k d < |p| \le 2^{k+1} d$ ($k \ge 0$), the excised slab $\{|p_3| \le d\}$ has 4D measure $\le C d (2^k d)^3$, contributing $\le C d (2^k d)^3 / (2^k d)^4 = C 2^{-k}$, whose sum over $k \ge 0$ is bounded by $2 C$. Hence $|P_s(d) + \frac{11 C_A}{24\pi^2} \log(1/d)| \le C_g$.

2. *Two-way block elimination of the joint slab determinant:* At step $s + 1 \to s$ with coarse cut $\operatorname{dist}(p_3, 2\pi\mathbb{Z}) > \rho$ and fine pulled-back cut $\operatorname{dist}(L p_3, 2\pi\mathbb{Z}) > \rho$ (which select the exact same characters of coarse translation by $e_3$), consider the joint fluctuation determinant of $S_{\mathrm{joint}}(U, \Phi; V)$ including coarse link fluctuations $w$ as well as fine-link and frame fluctuations $(u, f)$:
   - *First elimination (at stationarity $(B, B)$):* Since the external waves $X e_1 \mathrm{e}^{\pm \mathrm{i} t x_0}$ and their centered stationary lifts $A_0 B$ are invariant under coarse $e_3$-translations, off-diagonal blocks between retained and discarded $p_3$-modes vanish at $t = 0$ and to $O(t^1)$, so products leaving and returning to retained modes are $O(t^2)$ (and $o(t^2)$ when polarized on independent modes, leaving compressed inverses and determinants accurate through $O(t^2)$). On the high $(u, f)$ block, stationarity annihilates $R_{\mathrm{tot}}$, so the shear $I + R_{\mathrm{tot}}(\mathcal{L} R_{\mathrm{tot}})^{-1}(D_f - \mathcal{L})$ (with $D_f := R_U^* P_{\mathrm{fine}}$) carries the $\mathcal{L}^* \mathcal{L}$ gauge square to $D_f^* D_f$, with Jacobian ratio $(\det D_f R_{\mathrm{tot}})(\det \mathcal{L} R_{\mathrm{tot}})^{-1} = (\det R_U^* R_U)(\det G_U)^{-1}$ cancelling the fine ghost ratio in $\frac{1}{2} \log \det$! Eliminating $(u, f)$ leaves the Schur complement $\operatorname{Hess}_B S_{\mathrm{stat}}(B) + M_V M_V^*$ ($M_V$ the coarse gauge tangent); by Theorem 1.1's degree-four classical matching, $\operatorname{Hess}_B S_{\mathrm{stat}}(B) = H_{\mathrm{cl},s}(\mathrm{e}^B)$ through $O(B^2)$! Subtracting the coarse ghost $\log \det_\rho(M_V^* M_V)$ gives transverse $t^2$-coefficient $h_s(\rho) + P_s(\rho)$, where $h_s(\rho)$ is the cut version of $u_{g,\mathrm{det}}$.
   - *Second elimination (at predicted coarse background $(Q_r A_{\mathrm{tr}} B, B)$, where bond penalty is at its minimum):* Writing $D u + M_V f$ for the linearized bond prediction, change joint fluctuation variables $(u, f, w) \mapsto (u, M_V^* w, w - D u - M_V f)$, whose Jacobian $\det(M_V^* M_V)$ cancels the coarse ghost in $\frac{1}{2}\log\det$ and diagonalizes the quadratic form into $(H_{\mathrm{cl}, s+1} + R_U R_U^*, \, I, \, \kappa I)$! Because $\kappa I$ is field-independent, subtracting the fine ghost leaves precisely the pulled-back fine endpoint $P_{s+1}^{\mathrm{pull}}(\rho)$!
   - *Comparison of backgrounds and $\rho = L d \downarrow 0$ limit:* The two coarse backgrounds differ by $Q_r A_{\mathrm{tr}} B - B = -\kappa^{-1} K'(t e_0) B = O_L(t^2) B$ (`wilson_linear_flow.md` (8.36)). Keeping the coarse and high background slots $(B_1, B_2)$ independent, any simultaneous coarse gradient $(d'_0 \xi, d'_0 \xi)$ independent of $x_3$ is a joint gauge orbit variation preserving the $p_3$-cut, so gauge covariance and vanishing first derivative force the mixed joint Hessian to annihilate $(d'_0 \xi, d'_0 \xi)$ against either slot. Dividing by $\mathrm{e}^{\mathrm{i} u} - 1$ on $\xi = \mathrm{e}^{\mathrm{i} u x_1}$ and letting $u \to 0$ by continuity of the gapped $\rho$-cut integral shows that the joint mixed Hessian annihilates constant $(X e_1, X e_1)$, making the $O(t^2)$ cross term $o(t^2)$! Pulling back to fine units (where $l \neq 0$ aliases cost $O_L(t^4)$ and $l = 0$ scales by $L^4 L^{-2} L^{-2} = 1$) gives $h_s(\rho) + P_s(\rho) = P_{s+1}^{\mathrm{pull}}(\rho)$. Setting $\rho = L d$ and sending $d \downarrow 0$: the extra nonprincipal fine slabs $\{|p_3 - 2\pi l_3/L| \le d,\ l_3 \not\equiv 0\}$ have measure $O(d)$ away from $p = 0$ where the integrand is bounded, so $P_{s+1}^{\mathrm{pull}}(L d) - P_{s+1}(d) \to 0$, while dominated convergence on the gapped fixed-coarse determinant sends $h_s(L d) \to u_{g,\mathrm{det}} = u_{g,s}$ (as both incoming and outgoing loop remainders $r_2, r'_2$ have zero quadratic $p$-jet!).

3. *Telescoping sum:* Writing $H_v(d) := P_v(d) + \frac{11 C_A}{24\pi^2} \log(1/d)$ ($|H_v(d)| \le C_g$), we have $u_{g,j} + \frac{11 C_A}{24\pi^2} \log L = \lim_{d \downarrow 0} [H_{j+1}(d) - H_j(L d)]$. Evaluating at cutoffs $L^{s+m-1-j} d$ for $j = s, \dots, s+m-1$ and summing before taking $d \downarrow 0$ cancels all $m - 1$ interior levels identically:
   $$
   \sum_{j=s}^{s+m-1} \left(u_{g,j} + \frac{11 C_A}{24\pi^2} \log L\right) = \lim_{d \downarrow 0} \Big[H_{s+m}(d) - H_s(L^m d)\Big],
   $$
   whose modulus for all $0 < d \le L^{-m}$ is at most $|H_{s+m}(d)| + |H_s(L^m d)| \le 2 C_g$. $\square$
