# Local energy localization and midpoint-windowed Gram integration

Self-contained proofs for one renormalization-group blocking step on a general compact Lie group $G$ with simple Lie algebra $\mathfrak{g}$ of real dimension $d_{\mathfrak{g}} := \dim_{\mathbb{R}} \mathfrak{g}$ and faithful unitary representation $G \subset \operatorname{U}(d_{\mathrm{rep}})$ ($d_{\mathfrak{g}} = 3, d_{\mathrm{rep}} = 2$ for $\operatorname{SU}(2)$; $d_{\mathfrak{g}} = 8, d_{\mathrm{rep}} = 3$ for $\operatorname{SU}(3)$).

### Notation, group metric, and scale schedule

Equip $\mathfrak{g} \subset \mathfrak{u}(d_{\mathrm{rep}})$ with the $\operatorname{Ad}(G)$-invariant real inner product and induced norm
$$
\langle X, Y \rangle := d_{\mathrm{rep}}^{-1} \operatorname{Tr}(X^\dagger Y) = -d_{\mathrm{rep}}^{-1} \operatorname{Tr}(X Y), \qquad |X| := \langle X, X \rangle^{1/2}.
$$
For $U \in G$, define the normalized Hilbert-Schmidt chord $r(U)$, direct price $s(U)$, and Lie-algebra curvature projection $k(U)$ by
$$
r(U) := d_{\mathrm{rep}}^{-1/2} \|U - I\|_{\mathrm{HS}}, \qquad s(U) := \frac{1}{2} r(U)^2 = 1 - d_{\mathrm{rep}}^{-1} \operatorname{Re}\operatorname{Tr}(U), \qquad k(U) := \operatorname{proj}_{\mathfrak{g}}\!\left(\frac{U - U^\dagger}{2}\right),
$$
where $\operatorname{proj}_{\mathfrak{g}}$ is the orthogonal projection in $(\mathfrak{u}(d_{\mathrm{rep}}), \langle \cdot, \cdot \rangle)$. Unitarity gives $r(U) \le 2$, $r(U^{-1}) = r(U)$, $r(W_1 U W_2) = r(U V^{-1})$ for $V = W_1^{-1} W_2^{-1}$, and $r(U_1 U_2) \le r(U_1) + r(U_2)$. Diagonalizing $U \in \operatorname{U}(d_{\mathrm{rep}})$ with eigenvalues $\mathrm{e}^{\mathrm{i}\theta_1}, \dots, \mathrm{e}^{\mathrm{i}\theta_{d_{\mathrm{rep}}}}$ gives
$$
|k(U)|^2 \le \left\|\frac{U - U^\dagger}{2}\right\|_{d_{\mathrm{rep}}}^2 = \frac{1}{d_{\mathrm{rep}}} \sum_{m=1}^{d_{\mathrm{rep}}} \sin^2 \theta_m \le \frac{1}{d_{\mathrm{rep}}} \sum_{m=1}^{d_{\mathrm{rep}}} 4 \sin^2\frac{\theta_m}{2} = r(U)^2.
$$
Because $G \subset \operatorname{U}(d_{\mathrm{rep}})$ is compact, there exists $\delta_0(G) > 0$ such that every $U \in G$ with $r(U) \le \delta_0(G)$ has a unique $X \in \mathfrak{g}$ in the injective exponential ball with $U = \mathrm{e}^X$ and $|X| \le 2 r(U)$. Since $\frac{1}{2}(\mathrm{e}^X - \mathrm{e}^{-X}) = X + \frac{1}{6} X^3 + O(|X|^5)$ has $\mathfrak{g}^\perp$-component $O(|X|^3)$, we have $k(\mathrm{e}^X) = X + O(|X|^3)$, $|k(\mathrm{e}^X)|^2 = |X|^2 + O(|X|^4)$, and $r(\mathrm{e}^X)^2 = |X|^2 + O(|X|^4)$, while for $r(U) > \delta_0(G)$ trivially $r(U)^2 - \delta_0(G)^{-2} r(U)^4 \le 0 \le |k(U)|^2$. Thus there is a constant $C_G > 0$ such that
$$
r(U)^2 - C_G r(U)^4 \le |k(U)|^2 \le r(U)^2 \qquad \forall U \in G.
$$

Let $L \ge 3$ be odd. The fine torus $\Lambda_f = (\mathbb{Z} / L n_s \mathbb{Z})^4$ and coarse torus $\Lambda_c = (\mathbb{Z} / n_s \mathbb{Z})^4$ have $L n_s$ and $n_s$ sites per side. Each fine site $x \in \Lambda_f$ projects uniquely to its nearest coarse cell center $\operatorname{cell}(x) = y \in \Lambda_c$ (fine root $L y$, $|x - L y|_\infty \le (L - 1)/2$). Write $U = (U_e)_{e \in E_f^+}$ for the fine link field and $V = (V_{b_{\mathrm{bond}}})_{b_{\mathrm{bond}} \in E_c^+}$ for the coarse link field (note that in coupled adjoint/octet files where fine and coarse letters are denoted $(V, U)$, one interchanges $U \leftrightarrow V$). In each cell $y$, fix a rooted internal spanning tree $T_y$ of depth at most $4L$ along a coordinate axis order. Gauge-fixing $U_e = I$ on $\bigsqcup_{y \in \Lambda_c} T_y$ by vertex transformations rooted at $g_{L y} = I$ preserves product probability Haar measure $\mathrm{d}\mu_G$ on the remaining
$$
N_{\mathrm{nt}} = (4 L^4 - (L^4 - 1)) n_s^4 = (3 L^4 + 1) n_s^4
$$
non-tree positive fine links. On this tree slice, define the copied coarse field $\overline{V}_e := I$ on internal fine links ($\operatorname{cell}(e_-) = \operatorname{cell}(e_+)$) and $\overline{V}_e := V_{(y, y + e_\mu)}$ on positive fine links crossing from cell $y$ to $y + e_\mu$, with $\overline{V}_{e^{-1}} := \overline{V}_e^{-1}$.

At comparison scale $y = x + \ell > 0$, put
$$
g := y^{-1/2}, \qquad S_v := \exp\bigl((\log \log v)^2\bigr), \qquad b_v := \bigl\lceil (\log v)^2 \bigr\rceil, \qquad \tau(v) := v^{-1/2} S_v,
$$
and write $b := b_x$ for the coarse localization radius (denoted $r = M_c$ in Part I of the November 2026 manuscript), $M_f := b_y$ for the fine cover radius, $t := \tau(y) = g S_y$ for the fine plaquette threshold, and $t' := \tau(x)$ for the coarse plaquette threshold, so $t' / t \to 1$ and $b_y / b \to 1$ as $y \to \infty$, with $n_s \ge N_0 b$. Let $\kappa > 0$ denote the fixed block-noise stiffness (written $\alpha$ in $Z_{\alpha\beta}$ of `components.md`) and let the incoming complex gauge coupling $\beta \in \mathbb{C}$ lie in the strip
$$
\frac{y}{2} \le \operatorname{Re}\beta \le 2 y, \qquad |\operatorname{Im}\beta| \le \frac{3 y}{(1 + \log y)^{30}} \qquad (\text{so } |\beta| \le 3 y \text{ for } y \text{ large}).
$$
Constants $C_J, c_J > 0$ depend on the fixed smoothing index $J \ge 4$, group $G$, derivative order $k = R + 2 \ge 6$, direction power $P \ge 2$, and cover exponents, independently of $L, y, n_s$; constants $C_L, c_L > 0$ may also depend on $L$.

---

## 1. Coercive rough-field energy lower bound with linear bad-plaquette price

### Proposition 1.1 (Axial gauge comparison, minimizing frames, and coarse curvature bounds)

1. **Axial patch bound (10.1)**: Let $B_{\mathrm{rect}}$ be a rectangular cover box of side $n$ ($n \asymp_J L$) and fix an axis order $\pi = (\mu_1, \mu_2, \mu_3, \mu_4)$. For each root $x_0 \in B_{\mathrm{rect}}$ and site $x \in B_{\mathrm{rect}}$, let $g_x^{(x_0)} := U(\gamma^{\pi}_{x_0, x})$ be parallel transport along the $\pi$-ordered coordinate path from $x_0$ to $x$. Then there exists $x_0 \in B_{\mathrm{rect}}$ such that $g_x = g_x^{(x_0)}$ satisfies
   $$
   \sum_{e \subset B_{\mathrm{rect}}} r\bigl(g_{e_-} U_e g_{e_+}^{-1}\bigr) \le C n \sum_{p \subset B_{\mathrm{rect}}} r(U_p). \tag{10.1}
   $$
2. **Coarse curvature and relative non-tree link bounds (Lemma 10.1, (10.5)–(10.6))**: Let $Q_{b_{\mathrm{bond}}}(U)$ be the covariant block predictor (using the same physical outcome inverted on reversed bonds) and put $n_{b_{\mathrm{bond}}} := r\bigl(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}(U)^{-1}\bigr)$. Around every coarse plaquette $q$ and non-tree fine link $e$, there exist fixed rectangular boxes $\operatorname{Box}(q)$ and $\operatorname{Box}(e)$ of fine side $C_J L$ such that
   $$
   r\bigl(Q_q(U)\bigr) \le C_J L^{-2} \sum_{p \subset \operatorname{Box}(q)} r(U_p), \qquad r(V_q) \le \sum_{b_{\mathrm{bond}} \subset \partial q} n_{b_{\mathrm{bond}}} + C_J L^{-2} \sum_{p \subset \operatorname{Box}(q)} r(U_p), \tag{10.5}
   $$
   and, on the tree slice $U|_{\mathrm{tree}} = I$,
   $$
   r\bigl(U_e \overline{V}_e^{-1}\bigr) \le C_L \sum_{p \subset \operatorname{Box}(e)} r(U_p) + \mathbf{1}_{\mathrm{cross}}(e)\, n_{b(e)}. \tag{10.6}
   $$
3. **Local chart criterion (Lemma 10.2)**: There exists $\delta_{\mathrm{chart}}(L, J) > 0$ such that on any rectangular box of native radius $s$, if $C_J s \max_{p \subset \mathrm{box}} r(U_p) < \delta_{\mathrm{chart}}(L, J)$, an axial gauge places every interior link inside the injective exponential chart and every interior predictor patch strictly on its smooth minimizing branch with analytic derivatives bounded by $C_L$.

#### Proof

For (10.1), fix an edge $e = (x, x + e_{\mu_u}) \subset B_{\mathrm{rect}}$. The path $\gamma^{\pi}_{x_0, x}$ followed by $e$ differs from $\gamma^{\pi}_{x_0, x + e_{\mu_u}}$ solely by commuting the step $e_{\mu_u}$ across the coordinate segments of $\gamma^{\pi}_{x_0, x}$ in axes $\mu_v$ with $v > u$. Sliding one $\mu_u$-step across one $\mu_v$-step inserts a conjugate of an elementary $(\mu_u, \mu_v)$-plaquette $U_p^{\pm 1}$ inside $B_{\mathrm{rect}}$, so by bi-unitary invariance and the triangle inequality,
$$
r\bigl(g_x^{(x_0)} U_e (g_{x + e_{\mu_u}}^{(x_0)})^{-1}\bigr) \le \sum_{p \in \mathcal{S}(x_0, e)} r(U_p).
$$
For a fixed $(\mu_u, \mu_v)$-plaquette $p \subset B_{\mathrm{rect}}$ ($u < v$), count the pairs $(x_0, e)$ with $p \in \mathcal{S}(x_0, e)$:
$$
\begin{aligned}
\#\{\text{transverse coordinates } \mu_w \notin \{\mu_u, \mu_v\}\} &: \quad \le n^2 \quad (\text{one of } x_{\mu_w}, (x_0)_{\mu_w} \text{ is fixed by } p), \\
\#\{\text{axis-}\mu_u \text{ coordinates } ((x_0)_{\mu_u}, x_{\mu_u})\} &: \quad \le 2 n \quad (x_{\mu_u} \text{ fixed up to } 1 \text{ unit by } p), \\
\#\{\text{axis-}\mu_v \text{ coordinates } ((x_0)_{\mu_v}, x_{\mu_v})\} &: \quad \le n^2.
\end{aligned}
$$
Summing over all $n^4$ roots $x_0 \in B_{\mathrm{rect}}$ counts each $p$ at most $C n^5$ times; dividing by $n^4$ yields an origin $x_0$ satisfying (10.1). Applying the same slide to a single edge on a box of radius $s$ bounds each transformed link chord by $C_J s \max_{p \subset \mathrm{box}} r(U_p)$, proving Lemma 10.2.

Next, on a frame patch $D_y$ ($p_0 = |D_y| \asymp_J L^4$) with pair transports $W_{x x', \rho} = U(\gamma^{\rho}_{x x'})$ ($W_{x x, \rho} = I$, $W_{x' x, \rho^{\mathrm{rev}}} = W_{x x', \rho}^{-1}$) and $D_{\mathrm{av}} := p_0^{-2} \sum_{x, x' \in D_y} \operatorname{av}_\rho r(W_{x x', \rho})$, any minimizer $h = (h_x)_{x \in D_y}$ of $\mathcal{F}(h) = p_0^{-2} \sum_{x, x'} \operatorname{av}_\rho s(h_x W_{x x', \rho} h_{x'}^{-1})$ (rooted at $h_{L y} = I$, which remains an unconstrained minimizer by left $G$-invariance $\mathcal{F}(c h) = \mathcal{F}(h)$) obeys $\mathcal{F}(h) \le \mathcal{F}(I) \le D_{\mathrm{av}}$ (since $s = r^2 / 2 \le r$). By $r(h_x h_{x'}^{-1}) \le r(h_x W_{x x', \rho} h_{x'}^{-1}) + r(W_{x x', \rho})$,
$$
p_0^{-2} \sum_{x, x' \in D_y} r(h_x h_{x'}^{-1})^2 \le 2 p_0^{-2} \sum_{x, x'} \operatorname{av}_\rho \Bigl(r(h_x W_{x x', \rho} h_{x'}^{-1})^2 + r(W_{x x', \rho})^2\Bigr) \le 8 D_{\mathrm{av}}.
$$
Choosing $x_* \in D_y$ with $p_0^{-1} \sum_{x'} r(h_{x_*} h_{x'}^{-1})^2 \le 8 D_{\mathrm{av}}$, the ambient matrix mean $\bar{h} := p_0^{-1} \sum_{x'} h_{x'}$ satisfies $d_{\mathrm{rep}}^{-1/2} \|\bar{h} - h_{x_*}\|_{\mathrm{HS}} \le \sqrt{8 D_{\mathrm{av}}}$. Single-site minimization of $\mathcal{F}$ in $h_x$ maximizes $\operatorname{Re}\operatorname{Tr}(h_x \bar{h}_x^\dagger)$, equivalently minimizes $\|h_x - \bar{h}_x\|_{\mathrm{HS}}^2$ over $h_x \in G$, where
$$
\bar{h}_x := p_0^{-1} \sum_{z \in D_y} h_z \operatorname{av}_\rho W_{x z, \rho}^{-1}, \qquad d_{\mathrm{rep}}^{-1/2} \|\bar{h}_x - \bar{h}\|_{\mathrm{HS}} \le p_0^{-1} \sum_{z \in D_y} \operatorname{av}_\rho r(W_{x z, \rho}) =: \delta_x(W).
$$
For $D_{\mathrm{av}} < d_0$ small enough that $\sqrt{8 D_{\mathrm{av}}}$ lies inside half the tubular neighborhood radius $r_{\mathrm{tub}}(G)$ of $G \subset M_{d_{\mathrm{rep}}}(\mathbb{C})$, let $c = \Pi_G(\bar{h}) \in G$ be the smooth nearest-point projection; Lipschitz continuity of $\Pi_G$ gives $r(c^{-1} h_x) \le C_G \delta_x(W)$ when $\delta_x(W) < r_{\mathrm{tub}}(G)/2$, and $r(c^{-1} h_x) \le 2 \le (4/r_{\mathrm{tub}}(G)) \delta_x(W)$ otherwise. For $D_{\mathrm{av}} \ge d_0$, $r(c^{-1} h_x) \le 2$ gives $\sum_x r(c^{-1} h_x) \le (2/d_0) p_0 D_{\mathrm{av}}$. Hence in all cases
$$
\inf_{c \in G} \sum_{x \in D_y} r(c^{-1} h_x) \le C'_G p_0 D_{\mathrm{av}}. \tag{10.2}
$$

Fix an axial gauge $g$ satisfying (10.1) on $\operatorname{Box}(q)$ (side $C_J L$). On the minimizing frame branch, $h_{y, x} g_x^{-1}$ minimizes the $g$-transformed pair data, where each fine edge appears in at most $C (C_J L)^5$ pair paths, so $p_0 D_{\mathrm{av}} \le C_J L \sum_{e \subset \operatorname{Box}(q)} r(g_{e_-} U_e g_{e_+}^{-1}) \le C'_J L^2 \sum_{p \subset \operatorname{Box}(q)} r(U_p)$; on the eligible axial fallback branch, telescoping $h_{y, x} g_x^{-1}$ along pair paths from a best comparison site gives the same bound. Thus for each coarse vertex $y$ of $q$ there exists $c_y \in G$ with
$$
\sum_{x \in D_y} r\bigl(c_y^{-1} h_{y, x} g_x^{-1}\bigr) \le C_J L^2 \sum_{p \subset \operatorname{Box}(q)} r(U_p). \tag{10.3}
$$
For $b_{\mathrm{bond}} = (y, y + e_\mu) \subset \partial q$ and connectors $X_x = h_{y, x} U(x \to x + L e_\mu) h_{y + e_\mu, x + L e_\mu}^{-1}$ weighted by $w(x - L y) \le L^{-4}$ (each edge appearing in at most $L$ straight connectors), (10.1) and (10.3) yield
$$
\sum_x w(x - L y)\, r\bigl(c_y^{-1} X_x c_{y + e_\mu}\bigr) \le C_J L^{-2} \sum_{p \subset \operatorname{Box}(q)} r(U_p). \tag{10.4}
$$
On the minimizing bond branch, $\widehat{Q} := c_y^{-1} Q_{b_{\mathrm{bond}}}(U) c_{y + e_\mu} \in G$ minimizes $\|Q - \widetilde{X}\|_{\mathrm{HS}}$ for $\widetilde{X} := \sum_x w(x - L y) c_y^{-1} X_x c_{y + e_\mu}$; comparing with $I \in G$ gives
$$
r(\widehat{Q}) \le d_{\mathrm{rep}}^{-1/2}\bigl(\|\widehat{Q} - \widetilde{X}\|_{\mathrm{HS}} + \|\widetilde{X} - I\|_{\mathrm{HS}}\bigr) \le 2 d_{\mathrm{rep}}^{-1/2} \|\widetilde{X} - I\|_{\mathrm{HS}} \le 2 \sum_x w(x - L y)\, r\bigl(c_y^{-1} X_x c_{y + e_\mu}\bigr).
$$
On the sampled bond branch, failure of the $\delta_Q$ threshold at $Q = c_y c_{y + e_\mu}^{-1}$ gives $\sum_x w(x - L y) r(c_y^{-1} X_x c_{y + e_\mu}) \ge \sum_x w(x - L y) s(c_y^{-1} X_x c_{y + e_\mu}) \ge \delta_Q$, so $r(\widehat{Q}) \le 2 \le 2 \delta_Q^{-1} \sum_x w(x - L y) r(c_y^{-1} X_x c_{y + e_\mu})$. Multiplying the four oriented factors around $\partial q$ cancels $c_y$ at all four corners and proves (10.5). Setting $x = L y$ in (10.3) (where $h_{y, L y} = I$) gives $r(c_y^{-1} g_{L y}^{-1}) \le C_J L^2 \sum_{p \subset \operatorname{Box}(q)} r(U_p)$; telescoping the tree-completed path of any non-tree link $e$ on $\operatorname{Box}(e)$ then yields (10.6). $\square$

---

### Exact truncated energy identity (10.9) and typed seed decomposition

Truncate every kernel factor $\ell, \ell', M = (M_f, M_n)^t, N$ at lifted path length
$$
R_d := \bigl\lfloor b / 10^5 \bigr\rfloor
$$
in fine lattice units (so coarse paths are truncated at coarse length $R_d / L$), denoting the truncated transported operators by subscript $R$. After the post-$L$ delay ($b \gg 10^5 L$), omitted tails at any fixed smaller decay rate cost at most $C_L \mathrm{e}^{-c_L b}$. Write $r_p := r(U_p)$ and $r'_q := r(V_q)$. In each signed-coordinate orientation channel, define
$$
\begin{aligned}
e_p &:= \Bigl(\sqrt{c_d}\, k(U_p),\, (\ell_R^U k)_p\Bigr), \qquad & e'_q &:= \Bigl(\sqrt{c'_d}\, k(V_q),\, (\ell'_R{}^V k')_q\Bigr), \qquad Y_{b_{\mathrm{bond}}} := \sqrt{\kappa}\, k\bigl(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}(U)^{-1}\bigr), \\
v'_q &:= \Bigl(\operatorname{clamp}(r'_q)\, e'_{0, q},\, m'_q\, e'_{1, q}\Bigr), \qquad & (v, z) &:= M_R^{\overline{V}} v', \qquad \operatorname{clamp}(u) := \min(1, t' / u),
\end{aligned} \tag{10.7}
$$
where $m_p(U) := \mathbf{1}\{r(U_{p'}) \le t \mathrm{e}^{d(p, p')/r_{\mathrm{sel}}}\ \forall p'\}$ and $m'_q(V) := \mathbf{1}\{r(V_{q'}) \le t' \mathrm{e}^{d(q, q')/r_{\mathrm{sel}}}\ \forall q'\}$, with $r_{\mathrm{sel}}^{-1}$ strictly below the native decay rates of $\ell, \ell'$. Since $|k(V_q)| \le r'_q$, $t' / t \le 2$, and the row bounds of $\ell'_R, M_f, M_n$ are $C_J, C_J L^{-2}, C_J$, every real configuration $(U, V)$ satisfies
$$
\|v'\|_\infty + \|z\|_\infty \le C_J t, \qquad \|v\|_\infty \le C_J L^{-2} t. \tag{10.8}
$$

With the linear bad-plaquette prices ($0 < b_f < c_d / 16$ and $0 < b_c < c'_d / 16$ fixed before $L$)
$$
s_d(u) := \begin{cases} \frac{1}{2} c_d u^2, & u \le t, \\ b_f t u, & u > t, \end{cases} \qquad s'_d(u) := \begin{cases} \frac{1}{2} c'_d u^2, & u \le t', \\ b_c t' u, & u > t', \end{cases}
$$
define the six real-valued row families
$$
\begin{aligned}
E_{\mathrm{fine}}(p) &:= s_d(r_p) + \frac{1}{2} m_p |e_{1, p}|^2 - v_p \cdot e_p + \frac{1}{2} |v_p|^2, \\
E_{\mathrm{noise}}(b_{\mathrm{bond}}) &:= \frac{\kappa}{2} n_{b_{\mathrm{bond}}}^2 - z_{b_{\mathrm{bond}}} \cdot Y_{b_{\mathrm{bond}}} + \frac{1}{2} |z_{b_{\mathrm{bond}}}|^2, \\
E_{\mathrm{coarse}}(q) &:= v'_q \cdot e'_q - \frac{1}{2} |v'_q|^2 - s'_d(r'_q) - \frac{1}{2} m'_q |e'_{1, q}|^2, \\
E_{\mathrm{mismatch}}(q) &:= v'_q \cdot \Bigl(M_R^{\overline{V} *}(e, Y) - e'\Bigr)_q, \\
E_{\mathrm{complement}}(i) &:= \frac{1}{2} \bigl|(N_R^{\overline{V}} v')_i\bigr|^2, \\
E_{\mathrm{defect}}(q) &:= \frac{1}{2} v'_q \cdot \Bigl[\bigl(I - M_R^{\overline{V} *} M_R^{\overline{V}} - N_R^{\overline{V} *} N_R^{\overline{V}}\bigr) v'\Bigr]_q.
\end{aligned} \tag{10.9}
$$
Summing (10.9) over all $p, b_{\mathrm{bond}}, q, i$ on the torus cancels the linear terms via $\langle (v, z), (e, Y) \rangle = \langle v', M_R^{\overline{V} *}(e, Y) \rangle$ and cancels the auxiliary quadratic terms via
$$
\frac{1}{2} \|M_R^{\overline{V}} v'\|^2 - \frac{1}{2} \|v'\|^2 + \frac{1}{2} \|N_R^{\overline{V}} v'\|^2 + \frac{1}{2} \Bigl\langle v',\, \bigl(I - M_R^{\overline{V} *} M_R^{\overline{V}} - N_R^{\overline{V} *} N_R^{\overline{V}}\bigr) v' \Bigr\rangle = 0,
$$
reproducing the exact truncated fine base plus block-noise penalty minus truncated coarse base (with full-minus-truncated $\ell, \ell'$ row-square tails retained separately).

Fix smooth nonincreasing $\chi : [0, \infty) \to [0, 1]$ with $\chi \equiv 1$ on $[0, 1]$ and $\chi \equiv 0$ on $[4, \infty)$. Partition unity at each physical fine plaquette $p$ and physical coarse bond $b_{\mathrm{bond}}$ into $\chi$ and its large complement
$$
1 - \chi\!\left(\frac{r_p^2}{(\delta_{\mathrm{fine}} t)^2}\right), \qquad 1 - \chi\!\left(\frac{n_{b_{\mathrm{bond}}}^2}{(W_0 t)^2}\right), \qquad 0 < \delta_{\mathrm{fine}} < \frac{1}{2}, \tag{10.10}
$$
where $\delta_{\mathrm{fine}}$ is fixed before $L$ and $W_0$ is chosen after $L$. Let $S_f$ and $S_n$ be the locations assigned the large factor, and define the typed seed list $\Sigma := S_f \sqcup S_n \sqcup \operatorname{Bad}(V)$, where $\operatorname{Bad}(V) = \{y \in \Lambda_c : \exists q \ni y \text{ with } r(V_q) > t'\}$. For any seed set $A$, let $H_c(A)$ denote its $c b$-neighborhood in coarse maximum-norm incident-site distance. Join seeds in $\Sigma$ within coarse distance $20 b$ into connected energy components $A$, set $\Omega_A := H_2(A)$ (pairwise disjoint across distinct $A$), and let $E_A$ be the sum of all six row families in (10.9) anchored in $\Omega_A$. After delay, every numerical row in (10.9) reads data within coarse distance $b / 50$ of its anchor.

---

### Lemma 10.3 (Energy localization on a seed component)

Choose $L$ sufficiently large for the pre-$L$ constants, then $W_0$ sufficiently large at fixed $L$, and finally $y$ sufficiently large (coupling $g = y^{-1/2}$ sufficiently small). For each $20 b$-connected energy seed component $A$ in one orientation channel,
$$
E_A \ge c_L t^2 |A| \tag{10.11}
$$
whenever through $H_5(A)$: (1) every predictor and selector is evaluated from the same $(U, V)$ and shared tags; (2) every inspected output flag agrees with $\operatorname{Bad}(V)$ and is recorded in $\Sigma$; and (3) listed seeds obey $r_p \ge \delta_{\mathrm{fine}} t$ or $n_{b_{\mathrm{bond}}} \ge W_0 t$, while unlisted required locations obey $r_p \le 2 \delta_{\mathrm{fine}} t$ or $n_{b_{\mathrm{bond}}} \le 2 W_0 t$ (including on the support of a differentiated partition profile at fixed $U$ and good $V$).

#### Proof

**Step 1 (Fine curvature and block-noise rows).** Write $k_p = k(U_p)$ with $|k_p| \le r_p$. For $r_p \le t$, the direct part of $E_{\mathrm{fine}}(p)$ obeys
$$
\frac{1}{2} c_d r_p^2 - \sqrt{c_d}\, v_{0, p} \cdot k_p + \frac{1}{2} |v_{0, p}|^2 \ge \frac{1}{2}\bigl(\sqrt{c_d}\, r_p - |v_{0, p}|\bigr)^2 \ge 0.
$$
If $p \in S_f \cap A$ with $r_p \le t$, then $r_p \ge \delta_{\mathrm{fine}} t$ while $|v_{0, p}| \le C_J L^{-2} t$ by (10.8); taking $L$ large so $C_J L^{-2} \le \frac{1}{2} \sqrt{c_d} \delta_{\mathrm{fine}}$ yields at least $\frac{1}{8} c_d \delta_{\mathrm{fine}}^2 t^2 = c_J t^2$. If $r_p > t$ (which forces $p \in S_f \cap A$ and assigns row $p$ to $\Omega_A$ since $2 \delta_{\mathrm{fine}} t < t$), then $s_d(r_p) = b_f t r_p$ and $-\sqrt{c_d}\, v_{0, p} \cdot k_p \ge -\sqrt{c_d} C_J L^{-2} t r_p$, leaving at least $\frac{3}{4} b_f t r_p$ once $\sqrt{c_d} C_J L^{-2} \le \frac{1}{4} b_f$.

For the second fine component, when $m_p = 1$ we have $\frac{1}{2} |e_{1, p} - v_{1, p}|^2 \ge 0$. When $m_p = 0$, its negative part is at most $|v_{1, p}| |e_{1, p}| \le C_J L^{-2} t |e_{1, p}|$, and there exists a witnessing plaquette $z$ with $r_z > t \mathrm{e}^{d(p, z)/r_{\mathrm{sel}}} \ge t$ (so $z \in S_f \cap A$ and $d(p, z) < r_{\mathrm{sel}} \log(r_z / t)$). Decompose $e_{1, p} = e_{1, p}^{\le t} + e_{1, p}^{> t}$ by input plaquette chord:
$$
\begin{aligned}
\sum_{p \in \Omega_A : m_p = 0} C_J L^{-2} t |e_{1, p}^{\le t}| &\le \sum_{z \in A : r_z > t} C_J L^{-2} t (C_J t) \cdot C_J \bigl(1 + \log(r_z / t)\bigr)^4 \le C'_J L^{-2} t \sum_{z \in A : r_z > t} r_z, \\
\sum_{p \in \Omega_A : m_p = 0} C_J L^{-2} t |e_{1, p}^{> t}| &\le C_J L^{-2} t \sum_{z \in A : r_z > t} r_z \sum_p \|\ell_R(p, z)\| \le C''_J L^{-2} t \sum_{z \in A : r_z > t} r_z,
\end{aligned}
$$
using $(1 + \log u)^4 \le C u$ for $u = r_z / t \ge 1$. Taking $(C'_J + C''_J) L^{-2} \le \frac{1}{4} b_f$ absorbs both sums into $\frac{1}{4} b_f t r_z$, leaving $\ge \frac{1}{2} b_f t r_z$ on every $z \in A$ with $r_z > t$.

For $E_{\mathrm{noise}}(b_{\mathrm{bond}})$, $|Y_{b_{\mathrm{bond}}}| \le \sqrt{\kappa}\, n_{b_{\mathrm{bond}}}$ gives $E_{\mathrm{noise}}(b_{\mathrm{bond}}) \ge \frac{1}{2}(\sqrt{\kappa}\, n_{b_{\mathrm{bond}}} - |z_{b_{\mathrm{bond}}}|)^2 \ge 0$. For $b_{\mathrm{bond}} \in S_n \cap A$, $n_{b_{\mathrm{bond}}} \ge W_0 t$ and $|z_{b_{\mathrm{bond}}}| \le C_J t$; choosing $W_0 \ge 2 \kappa^{-1/2} C_J$ leaves $E_{\mathrm{noise}}(b_{\mathrm{bond}}) \ge \frac{\kappa}{8} n_{b_{\mathrm{bond}}}^2 \ge \frac{\kappa}{8} W_0^2 t^2$.

**Step 2 (Coarse curvature and output flags).** Since $v'_{1, q} = m'_q e'_{1, q}$ and $(m'_q)^2 = m'_q$, the second component of $E_{\mathrm{coarse}}(q)$ cancels identically, leaving
$$
E_{\mathrm{coarse}}(q) = c'_d \left(\operatorname{clamp}(r'_q) - \frac{1}{2} \operatorname{clamp}(r'_q)^2\right) |k(V_q)|^2 - s'_d(r'_q).
$$
Fix $\delta_* \in (0, \delta_0(G)]$ before $L$ so small that $C_G \delta_*^2 \le \frac{1}{4}$, hence $|k(V_q)|^2 \ge \frac{3}{4} (r'_q)^2$ for $r'_q \le \delta_*$. Using $|k(V_q)|^2 \ge (r'_q)^2 - C_G (r'_q)^4$ for $r'_q \le t'$, $\operatorname{clamp}(u) - \frac{1}{2}\operatorname{clamp}(u)^2 = \frac{t'}{u}(1 - \frac{t'}{2u}) \ge \frac{t'}{2u}$ together with $b_c < c'_d / 16$ for $t' < r'_q \le \delta_*$, and nonnegativity of the first term for $r'_q > \delta_*$, we obtain
$$
E_{\mathrm{coarse}}(q) \ge \begin{cases}
-C_J t^4, & r'_q \le t', \\
\bigl(\frac{3}{8} c'_d - b_c\bigr) t' r'_q \ge \frac{1}{4} c'_d t' r'_q, & t' < r'_q \le \delta_*, \\
-b_c t' r'_q, & r'_q > \delta_*.
\end{cases} \tag{10.12}
$$
Every flag site in $A \cap \operatorname{Bad}(V)$ is incident to at least one coarse plaquette $q \in \Omega_A$ with $r'_q > t'$. If $t' < r'_q \le \delta_*$, $\frac{1}{4} c'_d t' r'_q \ge \frac{1}{16} c'_d t^2$ controls its bounded number of incident flags. For $r'_q > \delta_*$, set
$$
t_{\mathrm{large}} := g^{0.98}.
$$
At fixed $L, W_0$, as $y \to \infty$, $W_0 t \ll t_{\mathrm{large}} \ll \delta_* / C_L$. By (10.5), $r'_q > \delta_*$ forces $\operatorname{Box}(q)$ to contain at least one fine plaquette or noise bond exceeding $t_{\mathrm{large}} > 2 W_0 t$, which therefore belongs to $A$ with its positive row assigned to $\Omega_A$.

**Step 3 (Mismatch and defect away from very large inputs).** Call an anchor $q \in \Omega_A$ *affected* if some fine plaquette with $r_p > t_{\mathrm{large}}$ or noise bond with $n_{b_{\mathrm{bond}}} > t_{\mathrm{large}}$ lies within coarse distance $0.8 b$ of $q$. If $m_{\mathrm{large}}$ counts such inputs in $A$, at most $C b^4 m_{\mathrm{large}}$ anchors are affected.

For an *unaffected* anchor $q$, on the coarse box $B_{0.6}(q)$ of radius $0.6 b$, (10.5) bounds all coarse plaquettes by $C_L t_{\mathrm{large}}$. Lemma 10.2 supplies a coarse axial gauge on $B_{0.6}(q)$, extended constantly through fine cells, in which all coarse logarithms $B_1$ obey $|B_1| \le C_L b t_{\mathrm{large}}$. On the inner box $B_{0.4}(q)$ (which contains the entire $b / 50$ numerical stencil of row $q$), (10.6) gives $r(U_e \overline{V}_e^{-1}) \le C_L t_{\mathrm{large}}$, so all fine logarithms $A_1$ obey $|A_1| \le C'_L b t_{\mathrm{large}}$ and all predictor patches lie on their smooth minimizing branches. Extending $A_1, B_1$ by zero outside $B_{0.4}(q)$, the untruncated flat linear operators satisfy $Q_r = Q_1 + d'_0 \psi$, $\sqrt{\kappa} M_n^* = J' d'_1$ (hence $\sqrt{\kappa} M_n^* d'_0 \psi = J' d'_1 d'_0 \psi = 0$), and $M^*(J d_1, -\sqrt{\kappa} Q_1)^t = 0$, giving the exact linear cancellation
$$
M^* \bigl((e, Y)_{\mathrm{lin}}\bigr) - e'_{\mathrm{lin}} = M^* \begin{pmatrix} J d_1 A_1 \\ \sqrt{\kappa}(B_1 - Q_r A_1) \end{pmatrix} - J' d'_1 B_1 = 0. \tag{10.13}
$$
Truncating at $R_d$ introduces an error $C_L \mathrm{e}^{-c_L b} b t_{\mathrm{large}}$, while transport deviations $\|\operatorname{Ad}(\text{path}) - I\| \le C_L \ell_{\mathrm{fine}} b t_{\mathrm{large}}$ and quadratic Taylor remainders of $k$ and $Q$ contribute $C_L (b t_{\mathrm{large}})^2$. Pairing with $|v'_q| \le C_J t$ and using $I - M^* M - N^* N = 0$ on flat two-forms yields
$$
|E_{\mathrm{mismatch}}(q)| \le C_L t \bigl((b t_{\mathrm{large}})^2 + \mathrm{e}^{-c_L b}\bigr), \qquad |E_{\mathrm{defect}}(q)| \le C_L t^2 \bigl(b t_{\mathrm{large}} + \mathrm{e}^{-c_L b}\bigr).
$$

**Step 4 (Affected rows and absorption).** On affected anchors (including all Range-3 coarse rows), applying (10.8), the row bounds $\|M_f\|_{\infty \to \infty} \le C_J L^{-2}$ and $\|M_n\|_{\infty \to \infty} \le C_J$, column bounds $\|\ell_R\|_{1 \to 1}, \|\ell'_R\|_{1 \to 1} \le C_J$, and (10.5) bounds the total negative contribution of $E_{\mathrm{mismatch}}$, $E_{\mathrm{defect}}$, and Range-3 $E_{\mathrm{coarse}}$ by
$$
C_J t L^{-2} \sum_{p \in A : r_p > t} r_p + C_J t \sum_{b_{\mathrm{bond}} \in A : n_{b_{\mathrm{bond}}} > 2 W_0 t} n_{b_{\mathrm{bond}}} + C_L t^2 b^4 m_{\mathrm{large}}, \tag{10.14}
$$
while $E_{\mathrm{complement}}(i) \ge 0$ everywhere. Choosing $L$ large absorbs the first sum of (10.14) into $\frac{1}{4} b_f t \sum_{r_p > t} r_p$; choosing $W_0$ large after $L$ absorbs the second sum into $\frac{\kappa}{16} \sum_{n_{b_{\mathrm{bond}}} > 2 W_0 t} n_{b_{\mathrm{bond}}}^2$. Each very large input counted by $m_{\mathrm{large}}$ still retains at least $c_J t t_{\mathrm{large}}$ (fine plaquette) or $c_J t_{\mathrm{large}}^2 \gg c_J t t_{\mathrm{large}}$ (noise bond), and
$$
\frac{b^4 t^2}{t t_{\mathrm{large}}} = b^4 g^{0.02} S_y \longrightarrow 0
$$
absorbs the third term of (10.14) while leaving $c_L t^2$ for the input seed and its $\le C_J$ witnessed Range-3 flags. Summing the Range-1 coarse loss and unaffected-row errors over the at most $C_L b^4 |A|$ anchors in $\Omega_A$ gives an error relative to $t^2 |A|$ of at most
$$
C_L \left(b^4 t^2 + \frac{b^6 t_{\mathrm{large}}^2}{t} + b^5 t_{\mathrm{large}} + \frac{b^4 \mathrm{e}^{-c_L b}}{t}\right) = C_L \left(b^4 g^2 S_y^2 + b^6 g^{0.96} S_y^{-1} + b^5 g^{0.98} + b^4 g^{-1} S_y^{-1} \mathrm{e}^{-c_L b}\right) \longrightarrow 0,
$$
proving (10.11). $\square$

---

### Corollary 10.4 (Affine subtraction outside the energy regions and joint $m$-seed bound)

Let $\mathcal{F}$ be the set of non-tree fine links within coarse distance $10 b$ of $\Sigma$, and let $L_{\mathrm{aff}} a + f$ be the channel-weighted selected affine rows (10.15)–(10.16) constructed in Section 2 below (every selected row is anchored at distance $\ge 9.9 b$ from $\Sigma$, hence outside $\Omega_A = H_2(A)$). For fixed $D_c \le 200$, under the intact sector and broad-chart conditions through $H_{D_c + 5}(\Sigma)$, the sum $E_{\mathrm{ann}}$ of all (10.9) rows anchored in $H_{D_c}(\Sigma) \setminus \bigsqcup_A \Omega_A$ minus all corresponding selected affine squares $\frac{1}{2}\|(L_{\mathrm{aff}} a + f)_r\|^2$ satisfies
$$
E_{\mathrm{ann}} \ge -C_L b^6 \bigl(t^3 + t \mathrm{e}^{-c_L b}\bigr) |\Sigma|.
$$
Consequently, for a $500 b$-connected seed component $\mathcal{C}$ containing $m$ typed seeds and complex $\beta$ in the admitted strip, combining the $H_{200}(\mathcal{C})$ energy rows, affine subtractions, nonpositive real-part mean square, paired local window logarithms, $H_1(\mathcal{C})$ likelihoods, and frozen deficits $|s_\beta|^{-|\mathcal{F}_{\mathcal{C}}|}$ yields the compulsory product bound
$$
|B_{\mathcal{C}}| \le \exp\bigl(-c'_L S_y^2 m\bigr). \tag{11.5}
$$

#### Proof

On the annulus $H_{D_c}(\Sigma) \setminus \bigsqcup_A \Omega_A$, every numerical row and its $0.8 b$ comparison neighborhood avoid $\Sigma$, so $r_p \le 2 \delta_{\mathrm{fine}} t < t$, $n_{b_{\mathrm{bond}}} \le 2 W_0 t$, $r'_q \le t'$, and $m_p = m'_q = 1$. Unselected fine and noise rows are nonnegative squares (using $|k| \le r$). Where an affine square (10.15) is subtracted, (10.6) gives $|a_e| \le C_L t$, so the frozen cutoff extension $a_{\mathcal{F}}$ agrees identically with the true logarithm $a_e = \log(U_e \overline{V}_e^{-1})$. Every elementary plaquette of $\overline{V}$ is either $I$ or conjugate to a coarse plaquette $V_q$, hence $k(\overline{V}_p) = O_L(t)$. Taylor expansion of $k(U_{\overline{V}}(a)_p) = k(\overline{V}_p) + (d_{\overline{V}} a)_p + O_L(|a|^2)$, transport difference $\|\ell_R^U - \ell_R^{\overline{V}}\| \le C_L t$ multiplying $O_L(t)$ curvature, and local-gauge comparison
$$
\left.\partial_s k\Bigl(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}\bigl(U_{\overline{V}}(s a)\bigr)^{-1}\Bigr)\right|_{s=0} = -(Q_{\overline{V}} a)_{b_{\mathrm{bond}}} + O_L\bigl(t \|a\|_\infty\bigr)
$$
show that both the true and affine row vectors have size $O_L(t)$ and differ by $O_L(t^2)$, so the difference of their half-squared norms is bounded by $C_L t^3$ per selected anchor (and $\frac{1}{2} c_d (r_p^2 - |k_p|^2) = O_L(t^4)$). Applying Step 3 of Lemma 10.3 with $t_{\mathrm{large}}$ replaced by $C_L t$ bounds $|E_{\mathrm{mismatch}}(q)| + |E_{\mathrm{defect}}(q)| \le C_L b^2 (t^3 + t \mathrm{e}^{-c_L b})$ per anchor, while $E_{\mathrm{coarse}}(q) \ge -C_J t^4$ and $E_{\mathrm{complement}}(i) \ge 0$. Multiplying by at most $C_L b^4 |\Sigma|$ anchors in $H_{D_c}(\Sigma)$ gives $E_{\mathrm{ann}} \ge -C_L b^6 (t^3 + t \mathrm{e}^{-c_L b}) |\Sigma|$.

For $B_{\mathcal{C}}$ on $m$ typed seeds, all (10.9) rows, affine subtractions, and mean-square rows $\frac{1}{2}\|(L_{\mathrm{aff}} \bar{a} + f)_r\|^2$ are real-valued, while $\operatorname{Re}\beta \ge y / 2 > 0$ and $|\beta| \le 3 y$. Partitions, $q_x$, broad charts, and $j_H(a_e)/j_H(0) \in [0, 1]$ have modulus at most $1$; paired local window logarithms in $H_{200}(\mathcal{C})$ ($\le C_L (1 + b)^4 m$ blocks of cost $O_L(1)$), $H_1(\mathcal{C})$ likelihoods ($\le C(1 + b)^4 m$ tags of density $\le C_L$), and frozen deficits $|s_\beta|^{-|\mathcal{F}_{\mathcal{C}}|}$ ($|\mathcal{F}_{\mathcal{C}}| \le C_L (1 + b)^4 m$, $|s_\beta|^{-1} = (|\beta| / 2\pi)^{d_{\mathfrak{g}}/2} j_H(0)^{-1} \le C_G y^{d_{\mathfrak{g}}/2}$) cost at most $C_L (1 + b)^4 (1 + \log y) m$ in the exponent. Therefore
$$
\begin{aligned}
\log |B_{\mathcal{C}}| &\le -(\operatorname{Re}\beta)\bigl(c_L t^2 m\bigr) + (\operatorname{Re}\beta) C_L b^6 \bigl(t^3 + t \mathrm{e}^{-c_L b}\bigr) m - \frac{\operatorname{Re}\beta}{2} \|L_{\mathrm{aff}} \bar{a} + f\|_{H_{200}(\mathcal{C})}^2 + C_L (1 + b)^4 (1 + \log y) m \\
&\le -\frac{1}{2} c_L S_y^2 m + C_L b^6 |\beta| \bigl(t^3 + t \mathrm{e}^{-c_L b}\bigr) m + C_L (1 + b)^4 (1 + \log y) m \le -c'_L S_y^2 m,
\end{aligned}
$$
since $b^6 |\beta| (t^3 + t \mathrm{e}^{-c_L b}) \le 3 b^6 (y^{-1/2} S_y^3 + y^{1/2} S_y \mathrm{e}^{-c_L b}) = o(1)$ and $(1 + b)^4 (1 + \log y) = O((\log y)^9) = o(S_y^2)$. $\square$

---

## 2. Truncated affine system and midpoint-windowed principal Gram inverse

### Frozen shell, active coordinates, and truncated affine rows (10.15)–(10.19)

Freeze every non-tree positive fine link whose minimum coarse distance from either projected endpoint to $\Sigma$ is at most $10 b$; denote this frozen set by $\mathcal{F}$ and retain $U_{\mathcal{F}} := U|_{\mathcal{F}}$ with product probability Haar measure. The remaining non-tree positive fine links (coarse distance $> 10 b$ from $\Sigma$) are **active**; let $P$ be the orthogonal projection on $\ell^2(E_f^+; \mathfrak{g})$ onto the active coordinates (tree coordinates have $a_e \equiv 0$). On each active link insert the broad chart cutoff $\chi_{\mathrm{chart}, e}(a_e) := \chi(|a_e|^2 / (c_{\mathrm{chart}} t)^2)$ ($c_{\mathrm{chart}}$ chosen large after $L, W_0$), and on each frozen link $e \in \mathcal{F}$ define the smooth compactly supported frozen logarithm extension
$$
(a_{\mathcal{F}})_e(U_{\mathcal{F}}, V) := a_e\, \chi\!\left(\frac{|a_e|^2}{(c_{\mathrm{frozen}} t)^2}\right), \qquad a_e = \log\bigl(U_e \overline{V}_e^{-1}\bigr) \text{ in the chart} \tag{10.16}
$$
(extended by $0$ outside the chart, with $c_{\mathrm{frozen}}$ chosen large with $c_{\mathrm{chart}}$). At fixed $U_{\mathcal{F}}$, unscaled $V$-derivatives of order $j \ge 0$ obey $|\partial_{\mathrm{phys}}^j (a_{\mathcal{F}})_e| \le C_{L, j} t^{1 - j}$.

For $U_{\overline{V}}(a)_e := \mathrm{e}^{a_e} \overline{V}_e$, define the linearized curvature and right-trivialized rooted predictor derivative at $a = 0$:
$$
(d_{\overline{V}} a)_p := \left.\partial_s k\bigl(U_{\overline{V}}(s a)_p\bigr)\right|_{s=0}, \qquad (Q_{\overline{V}} a)_{b_{\mathrm{bond}}} := \left.\partial_s Q_{b_{\mathrm{bond}}}\bigl(U_{\overline{V}}(s a)\bigr)\right|_{s=0} Q_{b_{\mathrm{bond}}}(\overline{V})^{-1}.
$$
In each orientation channel, the two-component affine fine row and affine noise row are
$$
\mathcal{R}_{\mathrm{fine}, p}(a) := \begin{pmatrix} \sqrt{c_d}\,\bigl\{k(\overline{V}_p) + (d_{\overline{V}} a)_p\bigr\} - v_{0, p} \\ \bigl(\ell_R^{\overline{V}}(k(\overline{V}) + d_{\overline{V}} a)\bigr)_p - v_{1, p} \end{pmatrix}, \qquad \mathcal{R}_{\mathrm{noise}, b_{\mathrm{bond}}}(a) := \sqrt{\kappa}\, k\bigl(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}(\overline{V})^{-1}\bigr) - \sqrt{\kappa}\, (Q_{\overline{V}} a)_{b_{\mathrm{bond}}} - z_{b_{\mathrm{bond}}}. \tag{10.15}
$$
Select a row geometrically whenever its *potential link set* (all fine links within its $\le b / 1000$ stencil that can appear as $a$-arguments) meets at least one active link. Every selected row anchor lies at coarse distance $\ge 9.9 b$ from $\Sigma$ and its numerical data avoid $H_{9.8}(\Sigma)$ (hence $\operatorname{Bad}(V) = \emptyset$ there, placing $Q(\overline{V}), Q_{\overline{V}}, v, z$ strictly on their smooth minimizing/unclipped good branches). Evaluating frozen inputs via $a_{\mathcal{F}}$ and multiplying by channel weights $|H|^{-1/2}$, stack the selected rows as $L_{\mathrm{aff}} a + f$ ($L_{\mathrm{aff}} = L_{\mathrm{aff}} P$) and set
$$
A_0 := P L_{\mathrm{aff}}^* L_{\mathrm{aff}} P + (I - P), \qquad j_0 := P L_{\mathrm{aff}}^* f.
$$
Under any signed lattice symmetry $\sigma \in H$ or cell-constant coarse gauge transformation (with orthogonal action $O_{\mathrm{in}}$ on stored positive fine increments, $a_e \mapsto -\operatorname{Ad}(\overline{V}_e^{-1}) a_e$ under edge reversal, and row isometry $O_{\mathrm{row}}$), $L_{\mathrm{aff}}^\sigma O_{\mathrm{in}} = O_{\mathrm{row}} L_{\mathrm{aff}}$, $f^\sigma = O_{\mathrm{row}} f$, $P^\sigma O_{\mathrm{in}} = O_{\mathrm{in}} P$, whence $A_0^\sigma = O_{\mathrm{in}} A_0 O_{\mathrm{in}}^{-1}$ and $j_0^\sigma = O_{\mathrm{in}} j_0$.

For each positive fine-link block $i \in E_f^+$, let $\operatorname{mid}(i) \in (\mathbb{R} / L n_s \mathbb{Z})^4$ be its physical midpoint and define the $H$-covariant midpoint window
$$
O_i := \left\{ j \in E_f^+ : \frac{1}{L} \bigl|\operatorname{mid}(j) - \operatorname{mid}(i)\bigr|_{\infty, \mathrm{tor}} \le \frac{b}{20} \right\}
$$
(including all $d_{\mathfrak{g}}$ color components; reaching $O_i^c$ requires coarse pseudometric distance $d_L(i, j) \ge b / 25$ after delay). For $u \ge 0$, define the principal-compression inverse columns and residuals
$$
(\widetilde{R}_u)_{j i} := \mathbf{1}_{j \in O_i} \bigl[(A_0|_{O_i} + u I_{O_i})^{-1}\bigr]_{j i}, \qquad E_u := (A_0 + u I)\widetilde{R}_u - I, \tag{10.18}
$$
where $A_0|_{O_i}$ retains all Gram contributions of $L_{\mathrm{aff}}^* L_{\mathrm{aff}}$ including rows crossing $\partial O_i$, and set
$$
C := \frac{1}{2}\bigl(\widetilde{R}_0 + \widetilde{R}_0^*\bigr), \qquad E := A_0 C - I, \qquad \bar{a} := -\widetilde{R}_0^* j_0. \tag{10.19}
$$
Because $A_0$ is block-diagonal between active and inactive coordinates with $(A_0)_{\mathrm{inact}} = I$, every $A_0|_{O_i}$, $\widetilde{R}_u$, and $C$ is likewise block-diagonal, with $C_{j i} = \delta_{j i}$, $E_{j i} = 0$, and $\bar{a}_i = 0$ whenever $i$ or $j$ is inactive, and $C_{j i} = 0$ identically whenever $\frac{1}{L}|\operatorname{mid}(j) - \operatorname{mid}(i)|_{\infty, \mathrm{tor}} > \frac{b}{20}$.

---

### Lemma 10.5 and Lemma 10.6 (Spectral bounds, exponential decay, and $O_L(\mathrm{e}^{-c_L b})$ residual)

Define the two-sided exponential block norm
$$
\|K\|_{\mathrm{exp}, c} := \max\left\{\sup_i \sum_{i'} \mathrm{e}^{c d_L(i, i')} \|K_{i i'}\|,\, \sup_{i'} \sum_i \mathrm{e}^{c d_L(i, i')} \|K_{i i'}\|\right\}.
$$
Uniformly in $\Sigma$, the period $n_s$, shared tags $\vartheta$, and $U_{\mathcal{F}}$, there exist $c_L, C_L > 0$ such that:
1. $c_L I \le A_0 \le C_L I$, $c_L I_O \le A_0|_O \le C_L I_O$ for every subset $O \subseteq E_f^+$, and $\|A_0\|_{\mathrm{exp}, c_L} \le C_L$.
2. For all $u \ge 0$, after the post-$L$ coupling delay,
   $$
   \|\widetilde{R}_u\|_{\mathrm{exp}, c_L} \le \frac{C_L}{1 + u}, \qquad \|E_u\|_{\mathrm{exp}, c_L} \le \frac{C_L \mathrm{e}^{-c_L b}}{1 + u}, \qquad \|E\|_{\mathrm{exp}, c_L} = \|A_0 C - I\|_{\mathrm{exp}, c_L} \le C_L \mathrm{e}^{-c_L b},
   $$
   with pointwise entry decay $\|E_{i i'}\| \le C_L \mathrm{e}^{-c_L b - c_L d_L(i, i')}$, and $c_L I \le C \le C_L I$.

#### Proof

**Step 1 (Uniform spectral gap on $A_0$ and all principal compressions $A_0|_O$).** Let $a = P a$ (so $a|_{\mathrm{tree}} = 0$) and let $e$ be an active non-tree fine link from cell $y$ to $z \in \{y, y \pm e_\mu\}$. The tree-completed path $\mathcal{P}_e$ from $L y$ along $T_y$ to $e_-$, across $e$, and back along $T_z$ to $L z$ has signed path sum $I_{\mathcal{P}_e}(a) = a_e$. On a fixed-size rectangular patch $B_e$ of fine side $C_J L$ containing $\mathcal{P}_e$ and (if $z \ne y$) the predictor patches of $b_{\mathrm{bond}} = (y, z)$, let $u_x := I_{\gamma^{\pi}_{L y, x}}(a)$ ($u_{L y} = 0$). Sliding each edge across the axial path gives $|a_{e'} - (d_0 u)_{e'}| \le C_L \max_{p \subset B_e} |(d_1 a)_p|$. If $z = y$, $I_{\mathcal{P}_e}(d_0 u) = 0$; if $z = y \pm e_\mu$, exact gauge covariance of the rooted predictor gives $(Q_r d_0 u)_{b_{\mathrm{bond}}} = u_{L z} - u_{L y} = I_{\mathcal{P}_e}(d_0 u)$, so $a_e - (Q_r a)_{b_{\mathrm{bond}}} = (I_{\mathcal{P}_e} - (Q_r)_{b_{\mathrm{bond}}})(a - d_0 u)$. In both cases,
$$
|a_e|^2 \le C^{(0)}_L \left(\sum_{p \subset B_e} |(d_1 a)_p|^2 + \sum_{b_{\mathrm{bond}} \subset B_e} |(Q_r a)_{b_{\mathrm{bond}}}|^2\right). \tag{8.37}
$$
Because $e$ is active ($d_L(e, \Sigma) > 10 b$), $B_e$ avoids $\operatorname{Bad}(V)$. In a local coarse axial gauge on $B_e$ extended constantly through fine cells, all $V, \overline{V}$ logarithms on $B_e$ are $O_L(t') = O_L(t)$, so $\|d_{\overline{V}} - d_1\|_{B_e} + \|Q_{\overline{V}} - Q_r\|_{B_e} \le C_L t$. Every row on $B_e$ with $(d_{\overline{V}} P a)_p \ne 0$ or $(Q_{\overline{V}} P a)_{b_{\mathrm{bond}}} \ne 0$ meets an active link and is therefore selected in $L_{\mathrm{aff}}$ with positive direct/noise weight $\min(c_d, \kappa) > 0$. Rotating back to the original gauge and summing over active $e$ (bounded patch overlap $\le C_L$) gives
$$
\|P a\|_2^2 \le C_L \|L_{\mathrm{aff}} P a\|_2^2 + C'_L t^2 \|P a\|_2^2.
$$
Absorbing $C'_L t^2 \le 1/2$ and adding $\|(I - P)a\|_2^2$ proves $A_0 \ge c_{\mathrm{gap}} I$. Exponential row/column bounds of $\ell_R^{\overline{V}}$ and finite-range $d_{\overline{V}}, Q_{\overline{V}}$ give $\|A_0\|_{\mathrm{exp}, c_0} \le C_0$, whence $A_0 \le C_0 I$ by Schur's test. Extending any $u \in \ell^2(O; \mathfrak{g})$ by zero to $\tilde{u}$ gives $\langle u, (A_0|_O) u \rangle = \langle \tilde{u}, A_0 \tilde{u} \rangle$, so $c_{\mathrm{gap}} I_O \le A_0|_O \le C_0 I_O$.

**Step 2 (Combes-Thomas resolvent decay on every compression $R_O(u) := (A_0|_O + u I_O)^{-1}$).** For any $1$-Lipschitz function $f : O \to \mathbb{R}$ ($|f(j) - f(j')| \le d_L(j, j')$) and $0 < \nu \le c_0 / 4$, set $B_\nu := \mathrm{e}^{\nu f} (A_0|_O + u I_O) \mathrm{e}^{-\nu f} - (A_0|_O + u I_O)$, which is independent of $u$ with entries $(B_\nu)_{j j'} = (\mathrm{e}^{\nu(f(j) - f(j'))} - 1) (A_0)_{j j'}$. Using $|\mathrm{e}^s - 1| \le |s| \mathrm{e}^{|s|}$ and Schur's test gives $\|B_\nu\|_{\mathrm{op}} \le C_1 \nu$. Choosing $\nu_L := \min(c_0 / 4, c_{\mathrm{gap}} / (2 C_1)) > 0$ yields $\|(A_0|_O + u I_O)^{-1} B_{\nu_L}\|_{\mathrm{op}} \le \frac{C_1 \nu_L}{c_{\mathrm{gap}} + u} \le \frac{1}{2}$ for all $u \ge 0$, so Neumann inversion gives
$$
\bigl\|\mathrm{e}^{\nu_L f} R_O(u) \mathrm{e}^{-\nu_L f}\bigr\|_{\mathrm{op}} \le \frac{2}{c_{\mathrm{gap}} + u} \le \frac{C_2}{1 + u}.
$$
Setting $f(j) := d_L(j, i')$ for fixed $i' \in O$ yields $\|R_O(u)_{i i'}\| \le \frac{C_2}{1 + u} \mathrm{e}^{-\nu_L d_L(i, i')}$ for all $i, i' \in O$ (including $O = E_f^+$, where $R_{\mathrm{full}}(u) := (A_0 + u I)^{-1}$). Summing over $i$ or $i'$ at rate $\nu_L / 2$ (using $\#\{j : d_L(i, j) = R\} \le C_L (1 + R)^4$) proves $\|\widetilde{R}_u\|_{\mathrm{exp}, \nu_L / 2} \le \frac{C_L}{1 + u}$.

**Step 3 (Window residual $E_u$, symmetrized residual $E = A_0 C - I$, and positivity of $C$).** Inside $O_i$, $[(A_0 + u I)\widetilde{R}_u]_{j i} = [(A_0|_{O_i} + u I_{O_i}) R_{O_i}(u)]_{j i} = \delta_{j i}$, so $(E_u)_{j i} = 0$ for all $j \in O_i$. For $j \notin O_i$, $d_L(j, i) \ge b / 25$ and $(E_u)_{j i} = \sum_{i' \in O_i} (A_0)_{j i'} R_{O_i}(u)_{i' i}$; splitting $\mathrm{e}^{-\nu_L (d_L(j, i') + d_L(i', i))} \le \mathrm{e}^{-(\nu_L / 2)(b / 25) - (\nu_L / 2) d_L(j, i)}$ gives
$$
\|(E_u)_{j i}\| \le \frac{C_L \mathrm{e}^{-c'_L b - c'_L d_L(j, i)}}{1 + u}, \qquad \|E_u\|_{\mathrm{exp}, c''_L} \le \frac{C_L \mathrm{e}^{-c'_L b}}{1 + u}.
$$
Multiplying $(A_0 + u I)\widetilde{R}_u - I = E_u$ on the left by $R_{\mathrm{full}}(u)$ gives the exact resolvent identity
$$
\widetilde{R}_u - R_{\mathrm{full}}(u) = R_{\mathrm{full}}(u) E_u.
$$
At $u = 0$, taking the real adjoint uses $(A_0^{-1})^* = A_0^{-1}$ to give $\widetilde{R}_0^* - A_0^{-1} = E_0^* A_0^{-1}$. Since $\|\cdot\|_{\mathrm{exp}, c}$ is a $*$ -invariant Banach algebra norm, $\|C - A_0^{-1}\|_{\mathrm{exp}, c''_L} \le \frac{1}{2}(\|A_0^{-1} E_0\|_{\mathrm{exp}, c''_L} + \|E_0^* A_0^{-1}\|_{\mathrm{exp}, c''_L}) \le C'_L \mathrm{e}^{-c'_L b}$, and $E = A_0(C - A_0^{-1}) = \frac{1}{2} E_0 + \frac{1}{2} A_0 E_0^* A_0^{-1}$ obeys both $\|E_{i i'}\| \le C_L \mathrm{e}^{-c_L b - c_L d_L(i, i')}$ and $\|E\|_{\mathrm{exp}, c_L} \le C_L \mathrm{e}^{-c_L b}$. Finally, since $C_0^{-1} I \le A_0^{-1} \le c_{\mathrm{gap}}^{-1} I$ and $\|C - A_0^{-1}\|_{\mathrm{op}} \le \|C - A_0^{-1}\|_{\mathrm{exp}, c''_L} \le \frac{1}{2} C_0^{-1}$ after delay, self-adjointness of $C$ yields $\frac{1}{2} C_0^{-1} I \le C \le (c_{\mathrm{gap}}^{-1} + \frac{1}{2} C_0^{-1}) I$. $\square$

---

## 3. Weighted directional sensitivities of mean and windowed covariance

Fix a coarse origin $o_c \in \Lambda_c$, direction power $P \ge 2$, and derivative order $k = R + 2 \ge 6$ (specifically $P = 2$ and $k = 6$ at base quartic schedule $R = 4$). Set
$$
\tau(i) := \bigl(1 + d_L(i, o_c)\bigr)^P, \qquad \tau(i') \le \tau(i)\bigl(1 + d_L(i, i')\bigr)^P.
$$
For $1 \le j \le k$ and coarse direction arrays $h_1, \dots, h_j$ obeying $|h_\sigma(e_c)| \le t' \tau(e_c)$, write $\partial^j$ for ordered successive left derivatives under $V_{e_c} \mapsto \mathrm{e}^{s h_\sigma(e_c)} V_{e_c}$ on the good analytic branch, holding sector geometry $\Sigma$, frozen links $U_{\mathcal{F}}$, tags $\vartheta$, and local evaluation-point comparison gauges fixed.

### Proposition 3.1 (Weighted directional sensitivities of $A_0, j_0, \bar{a}, A_0 \bar{a} + j_0, C$, and remote $U_e$)

1. **Precision, source, mean, residual, and covariance bounds ((10.17), (10.20))**:
   $$
   \begin{aligned}
   \sup_i \tau(i)^{-j} \sum_{i'} \mathrm{e}^{c_L d_L(i, i')} \Bigl(\bigl\|\partial^j (A_0)_{i i'}\bigr\| + \bigl\|\partial^j (A_0)_{i' i}\bigr\|\Bigr) &\le C_L t \qquad (1 \le j \le k), \\
   \sup_i \tau(i)^{-j} \bigl|\partial^j (j_0)_i\bigr| &\le C_L t \qquad (0 \le j \le k),
   \end{aligned} \tag{10.17}
   $$
   and
   $$
   \begin{aligned}
   \sup_i \tau(i)^{-j} \bigl|\partial^j \bar{a}_i\bigr| &\le C_L t \qquad (0 \le j \le k), \\
   \sup_i \tau(i)^{-j} \bigl|\partial^j (A_0 \bar{a} + j_0)_i\bigr| &\le C_L t \mathrm{e}^{-c_L b} \qquad (0 \le j \le k), \\
   \sup_i \tau(i)^{-j} \sum_{i'} \mathrm{e}^{c_L d_L(i, i')} \Bigl(\bigl\|\partial^j C_{i i'}\bigr\| + \bigl\|\partial^j C_{i' i}\bigr\|\Bigr) &\le C_L t \qquad (1 \le j \le k).
   \end{aligned} \tag{10.20}
   $$
2. **Remote fine-link sensitivity at fixed $Z$ ((10.29)–(10.30))**: Let $e$ be a remote active fine link (whose $100 b$ coarse neighborhood avoids $\Sigma$ and $\mathcal{F}$), let $o \in \Lambda_f$ be any fine anchor with coarse projection $o_c = \operatorname{cell}(o)$, and hold $Z$ fixed in $U_e = \mathrm{e}^{\bar{a}_e + g Z_e} \overline{V}_e$. Then the first directional sensitivity satisfies
   $$
   \frac{|\partial^1 U_e|}{t\bigl(1 + d(e, o)\bigr)^P} \le C_J + C_L b^C t \bigl(1 + |Z_e|\bigr)^C, \tag{10.30}
   $$
   where $d(e, o)$ is native fine distance and $C_J$ is independent of $L$. For higher orders $2 \le j \le k$, $|\partial^j U_e| / [t(1 + d(e, o))^P]$ (and the corresponding left-velocity derivatives) is bounded by $C_L b^C t (1 + |Z_e|)^C (1 + d(e, o))^{(j - 1)P}$.

#### Proof

**Step 1 (Proof of (10.17)).** On each fixed-$L$ local stencil of $d_{\overline{V}}$ and $Q_{\overline{V}}$, an order-$j$ ($j \ge 1$) derivative supplies $(t')^j \max_{e_c} \tau(e_c)^j \le C_L t \tau(i)^j$ (using $t' \le 2 t$ and $t^j \le t$ for $j \ge 1$). Differentiating an isometric transporter $\operatorname{Ad}(\overline{V}(\gamma))$ along a kernel path $\gamma$ of coarse length $\ell$ inserts up to $j$ directions bounded by $t' \tau(i)(1 + \ell + C)^P$ at $(\ell L)^j$ possible positions; reducing the exponential decay rate of $\ell_R$ absorbs $(1 + \ell)^{k(P + 1)}$ and proves the $A_0$ bound in (10.17). On selected rows, $k(\overline{V}_p)$, $k(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}(\overline{V})^{-1})$, $v, z$, and $a_{\mathcal{F}}$ are all $O_L(t)$ at $j = 0$, while for $1 \le j_1 \le k$ the frozen cutoff bound $|\partial_{\mathrm{phys}}^{j_1} (a_{\mathcal{F}})_e| \le C_{L, j_1} t^{1 - j_1}$ combines with $(t')^{j_1} \tau(e)^{j_1}$ to give $C'_{L, j_1} t \tau(e)^{j_1}$. Product differentiation of $j_0 = P L_{\mathrm{aff}}^* f$ proves the source bound in (10.17).

**Step 2 (Resolvent derivatives and proof of (10.20)).** For a nonempty direction list $I$ of length $1 \le j \le k$, iterated differentiation of $R_O(u) = (A_0|_O + u I_O)^{-1}$ gives
$$
\partial_I R_O(u) = \sum_{n=1}^j \sum_{(I_1, \dots, I_n) \in \operatorname{Part}(I)} (-1)^n R_O(u) \bigl(\partial_{I_1} A_0|_O\bigr) R_O(u) \cdots \bigl(\partial_{I_n} A_0|_O\bigr) R_O(u),
$$
over ordered partitions into nonempty sublists. There are $n + 1 \ge 2$ resolvent factors, giving $(1 + u)^{-(n + 1)} \le (1 + u)^{-2}$, and $n \ge 1$ differentiated $A_0$ factors, giving $t^n \le t$. Transferring all $\tau(m_r)^{|I_r|}$ to endpoint $i$ (or $i'$) via $\tau(m_r) \le \tau(i)(1 + d_L(i, m_r))^P$ and absorbing the intermediate distance polynomials into half the Combes-Thomas exponential decay yields
$$
\bigl\|\partial^j R_O(u)_{i i'}\bigr\| \le \frac{C_L t \min\bigl(\tau(i)^j, \tau(i')^j\bigr) \mathrm{e}^{-c'_L d_L(i, i')}}{(1 + u)^2} \qquad (1 \le j \le k). \tag{10.21}
$$
At $u = 0$, (10.21) directly implies the covariance bound in (10.20), and combining with (10.17) in $\bar{a} = -\widetilde{R}_0^* j_0$ (where every Leibniz term carries $t$ from $\partial^{j_2} j_0$) proves $|\partial^j \bar{a}_i| \le C_L t \tau(i)^j$. Differentiating $(E_u)_{j i} = \mathbf{1}_{j \notin O_i} \sum_{i' \in O_i} (A_0)_{j i'} R_{O_i}(u)_{i' i}$ gives
$$
\bigl\|\partial^h (E_u)_{j i}\bigr\| \le C_L \min\bigl(\tau(i)^h, \tau(j)^h\bigr) \frac{\mathrm{e}^{-c_L b - c_L d_L(i, j)}}{1 + u} \cdot \begin{cases} 1, & h = 0, \\ t, & 1 \le h \le k. \end{cases} \tag{10.22}
$$
Using the exact residual identity
$$
A_0 \bar{a} + j_0 = -A_0\bigl(\widetilde{R}_0^* - A_0^{-1}\bigr) j_0 = -A_0 E_0^* A_0^{-1} j_0,
$$
Leibniz's rule with (10.17), (10.21) on $O = E_f^+$, and (10.22) at $u = 0$ proves $|\partial^j(A_0 \bar{a} + j_0)_i| \le C_L t \mathrm{e}^{-c_L b} \tau(i)^j$ as well as
$$
\bigl\|\partial^j E_{i i'}\bigr\| \le C_L \min\bigl(\tau(i)^j, \tau(i')^j\bigr) \mathrm{e}^{-c_L b - c_L d_L(i, i')} \cdot \begin{cases} 1, & j = 0, \\ t, & 1 \le j \le k. \end{cases} \tag{10.23}
$$

**Step 3 (Stationary comparison (10.28)–(10.29) and proof of (10.30)).** Fix a local coarse axial gauge at the evaluation point $V$ on the $10 b$-ball around $\operatorname{cell}(e_-)$, extended constantly through fine cells, and let $B_{\mathrm{ext}}$ equal the gauged $\log V$ on radius $5 b$ cut off smoothly to $0$ by radius $10 b$, so $\|B_{\mathrm{ext}}\|_\infty \le C_L b t$. Let $A_{\mathrm{tr}} = A_{\mathrm{st}} + d_0 \varphi$ be the tree-slice linear stationary map (satisfying $K A_{\mathrm{st}} = Q_1^* K_0$, $Q_r A_{\mathrm{tr}} = I - \kappa^{-1} K_0$, $A_{\mathrm{tr}}|_{\mathrm{tree}} = 0$, and pre-$L$ coarse exponential row bound $\|A_{\mathrm{tr}}\|_{\mathrm{row}} \le C_J$), let $T_{\mathrm{cp}} B_{\mathrm{ext}}$ copy $B_{\mathrm{ext}}$ to crossing links ($0$ on internal links), and set $a_{\mathrm{lin}}(B_{\mathrm{ext}}) := (A_{\mathrm{tr}} - T_{\mathrm{cp}}) B_{\mathrm{ext}}$. On the untruncated flat affine operator $L^{(0)}$ with linear coarse source $f_1(B_{\mathrm{ext}})$, the identities $d_1(T_{\mathrm{cp}} B_{\mathrm{ext}} + a_{\mathrm{lin}}) = d_1 A_{\mathrm{st}} B_{\mathrm{ext}}$, $M_f J' d'_1 = J d_1 A_{\mathrm{st}}$, $B_{\mathrm{ext}} - Q_r A_{\mathrm{tr}} B_{\mathrm{ext}} = \kappa^{-1} K_0 B_{\mathrm{ext}}$, and $M_n J' d'_1 = \kappa^{-1/2} K_0$ give
$$
L^{(0)} a_{\mathrm{lin}}(B_{\mathrm{ext}}) + f_1(B_{\mathrm{ext}}) = 0. \tag{10.28}
$$
On $O_e$ (well inside radius $5 b$ and free of $\Sigma, \mathcal{F}$), replacing untruncated flat $(L^{(0)}, f_1)$ by truncated curved $(L_{\mathrm{aff}}, f)$ introduces kernel-cut error $O_L(b^C t \mathrm{e}^{-c_L b})$ and nonlinear Taylor error $O_L(b^C t^2)$ (each term having at least two weak factors), giving $|\partial_I(A_0 a_{\mathrm{lin}} + j_0)_i| \le C_L b^C t(t + \mathrm{e}^{-c_L b}) \tau(e)^{|I|}$ for $i \in O_e$ and $|I| \le k$. Since $A_0|_{O_e}$ is symmetric, $\bar{a}_e = -[(A_0|_{O_e})^{-1} (j_0|_{O_e})]_e$, yielding the exact window decomposition
$$
\bigl(\bar{a} - a_{\mathrm{lin}}(B_{\mathrm{ext}})\bigr)_e = -\Bigl[(A_0|_{O_e})^{-1} (A_0 a_{\mathrm{lin}} + j_0)|_{O_e}\Bigr]_e + \Bigl[(A_0|_{O_e})^{-1} (A_0)_{O_e, O_e^c} (a_{\mathrm{lin}}|_{O_e^c})\Bigr]_e.
$$
By (10.21) and $d_L(e, i') \ge b / 50$ for $(A_0)_{i', m} \ne 0$ with $m \in O_e^c$, we obtain
$$
\max_{|I| \le k} \tau(e)^{-|I|} \bigl|\partial_I\bigl(\bar{a} - a_{\mathrm{lin}}(B_{\mathrm{ext}})\bigr)_e\bigr| \le C_L b^C t \bigl(t + \mathrm{e}^{-c_L b}\bigr). \tag{10.29}
$$
In the fixed patch gauge, $U_e = \mathrm{e}^{\bar{a}_e + g Z_e} \mathrm{e}^{(T_{\mathrm{cp}} B_{\mathrm{ext}})_e}$ with $|\bar{a}_e + g Z_e| \le C_L b^C t + g |Z_e|$. At order $j = 1$, differentiating at fixed $Z_e$ cancels $(T_{\mathrm{cp}} \partial^1 B_{\mathrm{ext}})_e$ between $\partial^1 a_{\mathrm{lin}} = (A_{\mathrm{tr}} - T_{\mathrm{cp}})\partial^1 B_{\mathrm{ext}}$ and $\partial^1 \overline{V}_e$, leaving leading velocity $(A_{\mathrm{tr}} \partial^1 B_{\mathrm{ext}})_e$ plus errors bounded by $C_L b^C t(t + \mathrm{e}^{-c_L b})(1 + |Z_e|) \tau(e)$. Using $\partial^1 B_{\mathrm{ext}}(i) = \tilde{h}_1(i) + O_L(b t^2 \tau(i))$ on radius $5 b$, $d_L(i, o_c) \le d_L(i, e) + C + d(e, o)/L$, and $\|A_{\mathrm{tr}}\|_{\mathrm{row}} \le C_J$, the leading term satisfies $|(A_{\mathrm{tr}} \tilde{h}_1)_e| \le C'_J t (1 + d(e, o)/L)^P \le C'_J t (1 + d(e, o))^P$, proving (10.30) (since $\mathrm{e}^{-c_L b} \le t$). At orders $2 \le j \le k$, $\partial^j B_{\mathrm{ext}}$ itself contains at least two factors of $t'$, so $A_{\mathrm{tr}} \partial^j B_{\mathrm{ext}}$ and all nonlinear products carry $C_L b^C t^2 (1 + |Z_e|)^C \tau(e)^j \le C'_L b^C t^2 (1 + |Z_e|)^C (1 + d(e, o))^{j P}$. $\square$

---

## 4. Paired local window determinant chain and complex Gaussian marginal envelopes

### Tree-tag independence of $\det A^\flat$ and scalar extraction

Let $A^\flat$ denote the truncated Gram matrix with tree tag $T = (T_y)_{y \in \Lambda_c}$, empty seed set $\Sigma = \emptyset$, and flat coarse field $V \equiv I$. Because every fine plaquette is a 4-cycle (hence cannot lie inside the acyclic forest $T$) and every nonzero straight length-$L$ connector crosses a cell boundary (disjoint from $T$), **every** fine and noise row is selected in $A^\flat$, so $A^\flat = P_T (L^\flat)^* L^\flat P_T + (I - P_T)$ for one tree-independent ambient operator $L^\flat$ acting on $\ell^2(E_f^+; \mathfrak{g})$.

### Lemma 4.1 (Tag-independence of $\det A^\flat$ and complex noise normalizer)

1. $\det A^\flat = \det(A^\flat|_{W_T})$ on $W_T := \ell^2(E_f^+ \setminus T; \mathfrak{g})$ is independent of the tree choice $T$.
2. For $a_0 := \operatorname{Re}\beta \in [y / 2, 2 y]$, the one-bond block-noise normalizer $Z_{\beta \kappa} := \int_G \mathrm{e}^{-\beta \kappa s(W)}\,\mathrm{d}\mu_G(W)$ satisfies $Z_{a_0 \kappa} \ge c_{L, G} a_0^{-d_{\mathfrak{g}}/2}$, $\int_G s(W) \mathrm{e}^{-a_0 \kappa s(W)}\,\mathrm{d}\mu_G(W) \le C_{L, G} a_0^{-(d_{\mathfrak{g}}/2 + 1)}$, and
   $$
   \left|\frac{Z_{\beta \kappa}}{Z_{a_0 \kappa}} - 1\right| \le C'_{L, G} \frac{|\operatorname{Im}\beta|}{a_0} \le \frac{6 C'_{L, G}}{(1 + \log y)^{30}},
   $$
   admitting a consistent holomorphic logarithm across the coupling strip.

#### Proof

For (1), let $\Phi_0 := \{\varphi \in \ell^2(\Lambda_f; \mathfrak{g}) : \varphi(L y) = 0\ \forall y \in \Lambda_c\}$. Every row of $L^\flat$ annihilates $d_0 \varphi$ for $\varphi \in \Phi_0$ because $d_1 d_0 \varphi = 0$ (hence $\ell_R d_1 d_0 \varphi = 0$) and $(Q_r d_0 \varphi)_{b_{\mathrm{bond}}} = (d'_0(\varphi|_{\mathrm{roots}}))_{b_{\mathrm{bond}}} = 0$. Define $\mathcal{B}_T : W_T \oplus \Phi_0 \to \ell^2(E_f^+ \setminus T; \mathfrak{g}) \oplus \ell^2(T; \mathfrak{g})$ by $\mathcal{B}_T(a, \varphi) := a + d_0 \varphi$:
$$
\mathcal{B}_T = \begin{pmatrix} I_{E_f^+ \setminus T} & (d_0)_{(E_f^+ \setminus T),\, \Lambda_f \setminus \mathrm{roots}} \\ 0 & (d_0)_{T,\, \Lambda_f \setminus \mathrm{roots}} \end{pmatrix}.
$$
Ordering non-root sites in each cell $y$ by successive leaf elimination on $T_y$ makes $(d_0)_{T_y, \Lambda_{f, y} \setminus \{L y\}}$ triangular with diagonal blocks $\pm I_{\mathfrak{g}}$, so $|\det \mathcal{B}_T| = 1$ for every $T$. Given two trees $T, T'$, let $\Psi_{T \to T'}(a) := a + d_0 \varphi_a \in W_{T'}$ where $\varphi_a \in \Phi_0$ integrates $-a$ along $T'_y$ from $L y$. Since $\mathcal{B}_{T'}^{-1} \mathcal{B}_T(a, \varphi) = (\Psi_{T \to T'}(a),\, \varphi - \varphi_a)$ is block lower-triangular with unit lower-right block $I_{\Phi_0}$, $|\det \Psi_{T \to T'}| = |\det \mathcal{B}_T| / |\det \mathcal{B}_{T'}| = 1$. As $L^\flat \Psi_{T \to T'} = L^\flat|_{W_T}$, we have $A^\flat_T|_{W_T} = \Psi_{T \to T'}^* (A^\flat_{T'}|_{W_{T'}}) \Psi_{T \to T'}$, whence $\det A^\flat_T = (\det \Psi_{T \to T'})^2 \det A^\flat_{T'} = \det A^\flat_{T'}$.

For (2), on a fixed exponential ball $B_{\delta_0}(0) \subset \mathfrak{g}$, $c_1 |X|^2 \le s(\mathrm{e}^X) \le c_2 |X|^2$ and $c_3 \le j_H(X) \le c_4$, while outside $\exp(B_{\delta_0}(0))$ compactness gives $s(W) \ge s_{\min} > 0$. Gaussian integration on $\mathbb{R}^{d_{\mathfrak{g}}}$ gives $Z_{a_0 \kappa} \ge c_{L, G} a_0^{-d_{\mathfrak{g}}/2}$ and $\int_G s(W) \mathrm{e}^{-a_0 \kappa s(W)}\,\mathrm{d}\mu_G(W) \le C_{L, G} a_0^{-(d_{\mathfrak{g}}/2 + 1)}$; bounding $|\mathrm{e}^{-\mathrm{i}(\operatorname{Im}\beta)\kappa s(W)} - 1| \le |\operatorname{Im}\beta| \kappa s(W)$ completes the proof. $\square$

---

### Complex Gaussian substitution, marginal density ratio, and Proposition 10.7

Substitute $a = \bar{a} + g Z$ ($g = y^{-1/2}$) on the $n_a = d_{\mathfrak{g}} (N_{\mathrm{nt}} - |\mathcal{F}|)$ real active Lie coordinates, completing inactive coordinates with identity covariance. Completing the square gives
$$
-\frac{1}{2} \beta \|L_{\mathrm{aff}} a + f\|^2 = -\frac{\beta}{2 y} Z^t C^{-1} Z - \frac{1}{2} \beta \|L_{\mathrm{aff}} \bar{a} + f\|^2 - \beta g (A_0 \bar{a} + j_0)^t Z + \frac{1}{2} \beta g^2 Z^t (C^{-1} - A_0) Z.
$$
With $\mathrm{d}a = y^{-n_a / 2} \mathrm{d}Z$, define the normalized complex Gaussian reference law $\mathrm{d}\mu_{y C / \beta}(Z) := (\frac{\beta}{2\pi y})^{n_a / 2} (\det C)^{-1/2} \exp(-\frac{\beta}{2 y} Z^t C_a^{-1} Z)\,\mathrm{d}Z$ (principal branch from $\beta > 0$) and per-link constant $s_\beta := (2\pi / \beta)^{d_{\mathfrak{g}}/2} j_H(0)$. Factoring out the global prefactor $\mathrm{e}^{v |\Lambda_f|} Z_{\beta \kappa}^{-4 n_s^4} s_\beta^{(3 L^4 + 1) n_s^4} (\det A^\flat)^{-1/2}$ leaves inside the integrand exponent the scalar determinant/deficit sum
$$
-|\mathcal{F}| \log s_\beta - \frac{1}{2}\bigl(\log\det A_0 - \log\det A^\flat\bigr) + \frac{1}{2} \operatorname{Tr}\log(A_0 C), \tag{11.4}
$$
active Haar ratios $\log(j_H(a_e)/j_H(0))$, and the linear-plus-quadratic Gaussian ratio exponent.

For any subset $I$ of $d_I$ real active coordinates with principal covariance submatrix $C_I := C[I, I] > 0$, analytic continuation of the Gaussian marginal integral from $\beta > 0$ to $\operatorname{Re}\beta > 0$ gives marginal density $\mathrm{d}\mu_{y C_I / \beta}(Z_I) = (\frac{\beta}{2\pi y})^{d_I / 2} (\det C_I)^{-1/2} \exp(-\frac{\beta}{2 y} Z_I^t C_I^{-1} Z_I)\,\mathrm{d}Z_I$. Since $Z_I \in \mathbb{R}^{d_I}$ and $C_I^{-1} > 0$ are real, its total-variation density is
$$
\bigl|\mathrm{d}\mu_{y C_I / \beta}\bigr|(Z_I) = \left(\frac{|\beta|}{\operatorname{Re}\beta}\right)^{d_I / 2} \mathrm{d}N\!\left(0, \frac{y}{\operatorname{Re}\beta} C_I\right)(Z_I), \qquad \left(\frac{|\beta|}{\operatorname{Re}\beta}\right)^{d_I / 2} \le \exp\!\left(\frac{9 d_I}{(1 + \log y)^{60}}\right),
$$
using $\frac{|\operatorname{Im}\beta|}{\operatorname{Re}\beta} \le \frac{3 y / (1 + \log y)^{30}}{y / 2} = \frac{6}{(1 + \log y)^{30}}$ and $(1 + u^2)^{d_I / 4} = \exp(\frac{d_I}{4}\log(1 + u^2)) \le \exp(\frac{d_I}{4} u^2)$.

### Proposition 10.7 (Ordered window determinant chains and joint fourth-moment ratio envelopes)

1. **Exact ordered determinant and ratio chains (10.24)**: With $E_u = (A_0 + u I)\widetilde{R}_u - I$, $E = A_0 C - I$, and $j_{\mathrm{res}} := -g^{-1}(A_0 \bar{a} + j_0)$,
   $$
   \begin{aligned}
   -\frac{1}{2}\bigl(\log\det A_0 - \log\det A^\flat\bigr) + \frac{1}{2} \operatorname{Tr}\log(A_0 C)
   &= -\frac{1}{2} \sum_{x \in E_f^+} \operatorname{tr}_{\mathfrak{g}}\Bigl(\bigl[\log(A_0|_{O_x})\bigr]_{x x} - \bigl[\log(A^\flat|_{O_x})\bigr]_{x x}\Bigr) \\
   &\quad + \frac{1}{2} \sum_{x \in E_f^+} \sum_{n=1}^\infty (-1)^n \int_0^\infty \operatorname{tr}_{\mathfrak{g}}\Bigl(\widetilde{R}_u E_u^n - \widetilde{R}^\flat_u (E^\flat_u)^n\Bigr)_{x x} \mathrm{d}u \\
   &\quad + \frac{1}{2} \sum_{x \in E_f^+} \sum_{n=1}^\infty \frac{(-1)^{n - 1}}{n} \operatorname{tr}_{\mathfrak{g}}(E^n)_{x x},
   \end{aligned} \tag{10.24}
   $$
   and
   $$
   -\beta g (A_0 \bar{a} + j_0)^t Z + \frac{1}{2} \beta g^2 Z^t (C^{-1} - A_0) Z = \frac{\beta}{y} \left[j_{\mathrm{res}}^t Z + \frac{1}{2} Z^t \left(\sum_{n=1}^\infty (-E)^n A_0\right) Z\right] = \sum_\gamma \phi_\gamma(Z),
   $$
   where $\gamma$ runs over single-index linear terms and ordered block-index products $(i_0, i_1, \dots, i_{n + 1})$ retaining repeated indices. An $n$-error chain $\gamma$ has coarse cover $d_b(\operatorname{supp}\gamma) \le C(n + 1)$. For any fixed $A_{\mathrm{out}} > 0$, each paired local window logarithm is bounded by $C_L$ (derivatives through $k$ by $C_L b^C$), and the hit sum of $n \ge 1$ determinant chains weighted by $\mathrm{e}^{A_{\mathrm{out}} d_b(\operatorname{supp}\gamma)}$ is at most $C_L b^C \mathrm{e}^{-c_L b}$ through $k$ derivatives.
2. **Ratio envelopes and $L^4$ product bound ((10.25), (10.27))**: Putting $P_\gamma(Z) := 1 + \sum_{i \in \operatorname{end}(\gamma)} |Z_i|^2$ (counting both endpoints if they coincide), there exist scalar envelopes $b_\gamma \ge 0$ such that $|\partial^j \phi_\gamma(Z)| \le b_\gamma P_\gamma(Z)$ for $0 \le j \le k$ at fixed $Z$,
   $$
   \sup_{y_{\mathrm{site}} \in \Lambda_c} \sum_{\gamma : y_{\mathrm{site}} \in \operatorname{supp}\gamma} \mathrm{e}^{A_{\mathrm{out}} d_b(\operatorname{supp}\gamma)} \sqrt{b_\gamma} \le C_L \bigl(1 + b + S_y\bigr)^C \mathrm{e}^{-c_L b}, \tag{10.25}
   $$
   and, for any finite set $\mathcal{Y}$ of distinct ordered ratio labels under the real comparison marginal $\widetilde{C}_I := \frac{y}{\operatorname{Re}\beta} C_I$ on the union $I$ of active endpoints,
   $$
   \left\|\prod_{\gamma \in \mathcal{Y}} \bigl(\mathrm{e}^{\phi_\gamma(Z)} - 1\bigr)\right\|_{L^4(N(0, \widetilde{C}_I))} \le \prod_{\gamma \in \mathcal{Y}} \bigl(C_L \sqrt{b_\gamma}\bigr). \tag{10.27}
   $$

#### Proof

For $M > 0$, $\log M = \int_0^\infty ((1 + u)^{-1} I - (M + u I)^{-1})\,\mathrm{d}u$. Since $\|E_u\|_{\mathrm{op}} \le \frac{C_L \mathrm{e}^{-c_L b}}{1 + u} < \frac{1}{2}$, $(A_0 + u I)^{-1} = \widetilde{R}_u (I + E_u)^{-1} = \widetilde{R}_u + \sum_{n=1}^\infty (-1)^n \widetilde{R}_u E_u^n$. The $n = 0$ diagonal block $(\widetilde{R}_u)_{x x} = [(A_0|_{O_x} + u I_{O_x})^{-1}]_{x x}$ integrates to $[\log(A_0|_{O_x})]_{x x}$. Subtracting the identical expansion for $A^\flat$ with the same tree tag $T$ gives the first two sums of (10.24). Moreover, $A_0^{-1/2}(A_0 C)A_0^{1/2} = A_0^{1/2} C A_0^{1/2} > 0$ is similar to $I + E$ with $\|E\|_{\mathrm{op}} \le C_L \mathrm{e}^{-c_L b} < \frac{1}{2}$, so $\operatorname{Tr}\log(A_0 C) = \sum_{n=1}^\infty \frac{(-1)^{n - 1}}{n} \operatorname{Tr}(E^n)$, and $C^{-1} - A_0 = ((I + E)^{-1} - I)A_0 = \sum_{n=1}^\infty (-E)^n A_0$.

By (10.21)–(10.23) and (10.17), an ordered product with $n \ge 1$ factors of $E_u$ or $E$ has color-block norm (including through $k$ derivatives, with $(1 + C(n + 1)b)^C$ direction-transfer weight and $\le C(1 + n)^k$ Leibniz placements) bounded by
$$
C_L^{n + 1} (1 + n)^C \bigl(1 + (1 + n) b\bigr)^C \mathrm{e}^{-c_L b n} \mathrm{e}^{-c_L \sum_{\mathrm{steps}} d_L(i_r, i_{r + 1})} (1 + u)^{-2}, \tag{10.26}
$$
where $(1 + u)^{-2}$ is omitted for $E$-chains. Integrating $u \in [0, \infty)$, using half of $\mathrm{e}^{-c_L \sum d_L}$ to sum intermediate indices, counting $\le C_L (1 + (1 + n)b)^4$ starting blocks hitting $y_{\mathrm{site}}$, and absorbing $\mathrm{e}^{A_{\mathrm{out}} C(n + 1)}$ into $(C_L \mathrm{e}^{-c_L b})^n$ after delay gives $C_L b^C \mathrm{e}^{-c_L b}$. Taking $b_\gamma$ to be $|\beta / y| \le 3$ times the absolute coefficient bound (with $|(j_{\mathrm{res}})_i| \le g^{-1} C_L t \mathrm{e}^{-c_L b} = C_L S_y \mathrm{e}^{-c_L b}$ for linear $\gamma$) gives $|\partial^j \phi_\gamma(Z)| \le b_\gamma P_\gamma(Z)$; summing $\sqrt{b_\gamma}$ uses half the exponential decay of (10.26) and yields (10.25).

For (10.27), set $x_\gamma := \sqrt{b_\gamma} \le 1$. Since $|\phi_\gamma(Z)| \le x_\gamma (x_\gamma P_\gamma(Z)) \le x_\gamma \mathrm{e}^{x_\gamma P_\gamma(Z)}$ and $|\phi_\gamma(Z)| = x_\gamma^2 P_\gamma(Z) \le x_\gamma P_\gamma(Z)$, the bound $|\mathrm{e}^z - 1| \le |z| \mathrm{e}^{|z|}$ implies
$$
\bigl|\mathrm{e}^{\phi_\gamma(Z)} - 1\bigr| \le x_\gamma \mathrm{e}^{2 x_\gamma P_\gamma(Z)} \qquad \forall Z \in \mathbb{R}^{d_I}.
$$
Define the diagonal matrix $M \ge 0$ on $\mathbb{R}^{d_I}$ by $Z_I^t M Z_I := \sum_{\gamma \in \mathcal{Y}} x_\gamma (P_\gamma(Z) - 1)$; each diagonal entry $m_i$ of $M$ satisfies $m_i \le 2 \sup_{y_{\mathrm{site}}} \sum_{\gamma \ni y_{\mathrm{site}}} x_\gamma \ll 1$ by (10.25). Since $\widetilde{C}_I = \frac{y}{\operatorname{Re}\beta} C_I \le 2 C_L I_I$, the symmetric matrix $S := 16 \widetilde{C}_I^{1/2} M \widetilde{C}_I^{1/2}$ has eigenvalues $0 \le \lambda_\alpha \le 32 C_L \max_i m_i < \frac{1}{2}$ after delay. Using $-\frac{1}{2}\log(1 - \lambda) \le \lambda$ for $\lambda \in [0, 1/2]$,
$$
\mathbb{E}_{N(0, \widetilde{C}_I)}\bigl[\exp(8 Z_I^t M Z_I)\bigr] = \det(I - S)^{-1/2} \le \exp\bigl(\operatorname{Tr} S\bigr) \le \exp\Bigl(32 C_L \operatorname{Tr} M\Bigr) \le \exp\Bigl(64 C_L d_{\mathfrak{g}} \sum_{\gamma \in \mathcal{Y}} x_\gamma\Bigr).
$$
Multiplying by $\exp(8 \sum_{\gamma \in \mathcal{Y}} x_\gamma) \prod_{\gamma \in \mathcal{Y}} x_\gamma^4$ and taking fourth roots proves (10.27). Differentiating at most $k$ factors at fixed $Z$ multiplies by powers $(x_\gamma^2 P_\gamma)^m \le m! x_\gamma^{m - 1} \mathrm{e}^{x_\gamma P_\gamma}$, preserving (10.27) with constant $C_{L, k}$ on the differentiated factors. $\square$

---

## 5. Strict plateau chart guard

### Lemma 10.8 (Strict plateau chart guard along $0 \le s \le 1$)

Consider any remote local test (or finite list of tests) whose $100 b$ coarse neighborhood around all required stencils, windows, and predictor patches contains no seed of $\Sigma$ and no frozen coordinate of $\mathcal{F}$. On the tree slice, consider the interpolated family
$$
U(s)_e := U_{\overline{V}}\bigl(\bar{a} + s g Z\bigr)_e = \exp\bigl(\bar{a}_e + s g Z_e\bigr) \overline{V}_e \qquad (0 \le s \le 1),
$$
and suppose $|Z_i| \le \delta_L S_y$ holds at every active coordinate $i$ in the complete input stencil of the test (including all plaquette edges, frame/connector patches of $Q$, and chart links). Fix $\delta_{\mathrm{fine}} \in (0, 1/2)$ before $L$, choose $L$ sufficiently large, then choose $W_0$ and $c_{\mathrm{chart}}$ sufficiently large at fixed $L$, then choose $\delta_L > 0$ sufficiently small at fixed $(L, W_0, c_{\mathrm{chart}})$, and finally take $y$ sufficiently large (so $t' / t \to 1$ and coupling $g = y^{-1/2} \to 0$). Then for **every** $0 \le s \le 1$ simultaneously:
1. **Fine plaquette plateau**: $r\bigl(U(s)_p\bigr) < \frac{1}{2} \delta_{\mathrm{fine}} t$ (strictly inside the unit plateau $[0, \delta_{\mathrm{fine}} t]$ of $\chi_{\mathrm{fine}}$ and the good domain $[0, t]$ of $\mathbf{1}_{G_X}$ and $m_p$);
2. **Block-noise plateau**: $r\bigl(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}(U(s))^{-1}\bigr) < \frac{1}{2} W_0 t$ (strictly inside the unit plateau $[0, W_0 t]$ of $\chi_{\mathrm{noise}}$);
3. **Predictor analyticity**: every inspected frame and bond predictor $Q(U(s))$ lies strictly inside its smooth minimizing neighborhood;
4. **Broad link-chart plateau**: $|\bar{a}_e + s g Z_e| < \frac{1}{2} c_{\mathrm{chart}} t$ (strictly inside the unit plateau $[0, c_{\mathrm{chart}} t]$ of $\chi_{\mathrm{chart}, e}$ and $\chi_{\mathrm{hard}, e}$).

#### Proof

Fix a local coarse axial gauge at $V$ on radius $10 b$ around the tested patch, extended constantly through fine cells, with cutoff coarse logarithm extension $B_{\mathrm{ext}}$ ($\|B_{\mathrm{ext}}\|_\infty \le C_L b t'$, equal to $\log V$ on radius $5 b$). Define the deterministic linear tree-slice field $U_{*, e'} := \exp((A_{\mathrm{tr}} B_{\mathrm{ext}})_{e'})$.

First, we bound the curvature, block noise, and relative logarithms of $U_*$. By $A_{\mathrm{tr}} = A_{\mathrm{st}} + d_0 \varphi$, $d_1 d_0 = 0$, and $d_1 A_{\mathrm{st}} = \Psi d'_1$ where $\Psi$ has pre-$L$ coarse exponential row bound $\|\Psi\|_{\mathrm{row}} \le C_J L^{-2}$, while $|(d'_1 B_{\mathrm{ext}})_q| \le r(V_q) + C_L b^2 (t')^2 \le t' + C_L b^2 (t')^2$ on radius $4 b$ (as $\operatorname{Bad}(V) = \emptyset$ there), Taylor expansion of $U_{*, p}$ gives
$$
r(U_{*, p}) \le |(d_1 A_{\mathrm{tr}} B_{\mathrm{ext}})_p| + C_L b^2 (t')^2 \le C_J L^{-2} t' + C_L b^C \bigl(t^2 + t \mathrm{e}^{-c_J b}\bigr).
$$
Second, $Q_r A_{\mathrm{tr}} B_{\mathrm{ext}} = B_{\mathrm{ext}} - \kappa^{-1} K_0 B_{\mathrm{ext}}$ together with the pre-$L$ curvature bound $\|K_0 B_{\mathrm{ext}}\|_\infty \le C_J \|d'_1 B_{\mathrm{ext}}\|_{\infty, \mathrm{row}}$ gives
$$
r\bigl(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}(U_*)^{-1}\bigr) \le (1 + \kappa^{-1} C_J) t' + C_L b^C \bigl(t^2 + t \mathrm{e}^{-c_J b}\bigr) = C'_J t' + C_L b^C \bigl(t^2 + t \mathrm{e}^{-c_J b}\bigr), \tag{10.32}
$$
with $C'_J = 1 + \kappa^{-1} C_J$ fixed **before $L$**. Third, applying (10.6) to $U_*$ on the fixed-$L$ box $\operatorname{Box}(e)$ (so no growing power of $b$ multiplies the leading term) yields $|\log(U_{*, e} \overline{V}_e^{-1})| \le C^{(1)}_L t' + C_L b^C(t^2 + t \mathrm{e}^{-c_J b})$. Since $\log \overline{V}_e = (T_{\mathrm{cp}} B_{\mathrm{ext}})_e$, the Baker-Campbell-Hausdorff formula gives $\log(U_{*, e} \overline{V}_e^{-1}) = ((A_{\mathrm{tr}} - T_{\mathrm{cp}})B_{\mathrm{ext}})_e + O_L(b^2 t^2) = (a_{\mathrm{lin}})_e + O_L(b^2 t^2)$. Combining with (10.29) yields
$$
|\bar{a}_e| \le C^{(1)}_L t' + C^{(2)}_L b^C \bigl(t^2 + t \mathrm{e}^{-c_L b}\bigr), \qquad r\bigl(U(0)_e U_{*, e}^{-1}\bigr) \le C^{(2)}_L b^C \bigl(t^2 + t \mathrm{e}^{-c_L b}\bigr).
$$

Now vary $s \in [0, 1]$. For every required stencil coordinate $i$, $|Z_i| \le \delta_L S_y$ and $g S_y = t$ imply
$$
s g |Z_i| \le g |Z_i| \le \delta_L t \qquad \forall s \in [0, 1].
$$
Perturbing the links of a fixed-$L$ stencil from $U(0)$ to $U(s)$ by at most $\delta_L t$ changes $r(U(s)_p)$, $r(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}(U(s))^{-1})$, and $|\bar{a}_e + s g Z_e|$ by at most $C^{\mathrm{st}}_L \delta_L t$. Choose parameters in the prescribed order:
1. Choose $L$ large so $C_J L^{-2} \le \frac{1}{6} \delta_{\mathrm{fine}}$.
2. At this fixed $L$, choose $W_0 \ge 6 C'_J$ and $c_{\mathrm{chart}} \ge 6 C^{(1)}_L$.
3. Choose $\delta_L > 0$ small so $C^{\mathrm{st}}_L \delta_L \le \frac{1}{8} \min(\delta_{\mathrm{fine}}, W_0, c_{\mathrm{chart}})$ and within half the fixed-$L$ predictor branch thresholds $(\delta_F, \delta_Q)$.
4. Take $y$ large enough that $t' / t \le \frac{4}{3}$, all $C_L b^C (t^2 + t \mathrm{e}^{-c_L b}) \le \frac{1}{12} \min(\delta_{\mathrm{fine}}, W_0, c_{\mathrm{chart}}) t$, and $C_L t < \frac{1}{4}\delta_{\mathrm{chart}}(L, J)$.

Then for every $0 \le s \le 1$, each of the ratios $r(U(s)_p)/(\delta_{\mathrm{fine}} t)$, $r(V_{b_{\mathrm{bond}}} Q_{b_{\mathrm{bond}}}(U(s))^{-1})/(W_0 t)$, and $|\bar{a}_e + s g Z_e|/(c_{\mathrm{chart}} t)$ is bounded above by $\frac{1}{6}\cdot\frac{4}{3} + \frac{1}{8} + \frac{1}{12} = \frac{31}{72} < \frac{1}{2}$, and all predictor tests stay strictly inside their analytic minimizing domains. (The same conclusion holds along the radial deterministic interpolation $s' B_{\mathrm{ext}}$, $0 \le s' \le 1$, at $Z = 0$.) $\square$
