# Contraction of the inherited regular interaction, low-order bulk cumulants, and local curvature conversion

Self-contained mathematical proofs for one blocking step $a_{\mathrm{f}} \to a_{\mathrm{c}} = L a_{\mathrm{f}}$ ($L \ge 3$ odd) on a four-dimensional periodic lattice torus $\Lambda_{\mathrm{f}} = (\mathbb{Z}/R L \mathbb{Z})^4 \to \Lambda_{\mathrm{c}} = (\mathbb{Z}/R \mathbb{Z})^4$ ($n_{\mathrm{c}} = R^4$), valid for every compact Lie group $G$ with simple real Lie algebra $\mathfrak{g}$ and faithful unitary representation $\rho : G \hookrightarrow \mathrm{U}(d_{\mathrm{rep}})$. All arguments cover $G = \mathrm{SU}(2)$ ($d_{\mathrm{rep}} = 2$, $\dim\mathfrak{g} = 3$) and $G = \mathrm{SU}(3)$ ($d_{\mathrm{rep}} = 3$, $\dim\mathfrak{g} = 8$, nonzero symmetric cubic tensor $d_{abc}$) uniformly, eliminating any external dependence on Sections 13–15 (pp. 160–189) of the November 2026 pure Yang–Mills manuscript.

### Group metric, scale parameters, and repository notation dictionary

Identify $U \in G$ and $X \in \mathfrak{g}$ with their unitary and skew-Hermitian $d_{\mathrm{rep}} \times d_{\mathrm{rep}}$ matrices ($U^\dagger = U^{-1}$, $X^\dagger = -X$). Define the $\operatorname{Ad}(G)$-invariant real inner product, norm, chord distance, Wilson density, and Lie-algebra coordinate by
$$
\langle X, Y \rangle := -\frac{1}{d_{\mathrm{rep}}} \operatorname{tr}(X Y) = \frac{1}{d_{\mathrm{rep}}} \operatorname{tr}(X^\dagger Y), \qquad |X| := \langle X, X \rangle^{1/2} = d_{\mathrm{rep}}^{-1/2} \|X\|_{\mathrm{HS}},
$$
$$
r(U) := d_{\mathrm{rep}}^{-1/2} \|U - I\|_{\mathrm{HS}}, \qquad s(U) := \frac{1}{2} r(U)^2 = 1 - \frac{1}{d_{\mathrm{rep}}} \operatorname{Re}\operatorname{tr}(U), \qquad k(U) := \operatorname{proj}_{\mathfrak{g}}\!\left(\frac{1}{2}(U - U^\dagger)\right),
$$
where $\operatorname{proj}_{\mathfrak{g}} : \mathfrak{u}(d_{\mathrm{rep}}) \to \mathfrak{g}$ is $\langle \cdot, \cdot \rangle$-orthogonal projection (for $G = \mathrm{SU}(N)$ with $d_{\mathrm{rep}} = N$, $\operatorname{proj}_{\mathfrak{su}(N)}(A) = A - \frac{\operatorname{tr} A}{N} I_N$). Unitarity and orthogonal projection give $r(U) \le 2$, $r(U_1 U_2) \le r(U_1) + r(U_2)$, $|k(U)| \le r(U)$, $k(g U g^{-1}) = \operatorname{Ad}(g) k(U)$, $k(U^{-1}) = -k(U)$, and $k(\mathrm{e}^X) = X + O(|X|^3)$.

| Quantity | Pure-gauge notation (§§13–15) | `n1/su3/proofs/` & `overlap_adjoint` notation | Relation / Scale regime |
| --- | --- | --- | --- |
| Fine / coarse link variables | $U_e$, $V_b$ | $V_e$, $U_b$ | Fine spacing $a_{\mathrm{f}}$, coarse spacing $L a_{\mathrm{f}}$ |
| Coupling & fluctuation scale | $\beta$, $g = \beta^{-1/2}$ (band $\widehat{g}$) | $\beta$ (complex band around $y$), $g = y^{-1/2}$ or $\beta^{-1/2}$ | $c_g \widehat{g} \le g \le C_g \widehat{g}$, $\widehat{g} \to 0$ after $L$ |
| Fine / coarse localization radii | $M_{\mathrm{f}}$, $r = M_{\mathrm{c}}$ | $b_{s+1}$, $b = b_x$ (or $b_s$) | $r \asymp (\log \widehat{g}^{-2})^2$ |
| Threshold multipliers & plaquette cuts | $S = \exp((\log\log \widehat{g}^{-2})^2)$, $S_* = t/g$, $t_{\mathrm{f}} = t$, $t_{\mathrm{c}} = t'$ | $S_x$, $S_y = t/g$, $t$, $t'$ | $t, t' \asymp \widehat{g} S$, $1/2 \le t'/t \le 2$ |
| Incoming regular norm & forced weight | $\|E\|_{a_{\mathrm{in}}, M_{\mathrm{f}}; k, t, P} \le \delta = \widehat{g}^{11/5}$, $w = \mathrm{e}^{-S_{\mathrm{f}}^{1/5}}$ | $\|E\|_{\mathrm{root}} \le \eta \le 16 w(x)$, $\|K\|_{\mathrm{hit}} \le 16 w(x)$ | $\delta$ (or $\eta$) $= o(g)$ |
| Support cover exponent & derivative order | $a_{\mathrm{in}}, a_{\mathrm{out}}$ with $C a_{\mathrm{out}}/L < a_{\mathrm{in}}/2$; $k \ge 6, P \ge 2$ | Prescribed output reserve $A$; $k = 6, P = 2$ (or $D-2$ in `jets.md`) | Constants $C_J$ (or $C_A$) fixed before $L$ |
| Allowed post-$L$ scale polynomial | $p = C_L(1 + r + S + \Upsilon)^M$ | $p = C_{L,h,A}(1 + b + S_y)^M$ | $g^\epsilon p \to 0$ for every fixed $\epsilon > 0$ |
| Period-limit gauge kinetic shift & base | $\alpha$, $\mathcal{A}_{\mathrm{base}}'$ | $u_{g,s}$ (plus fermion $u_{f,s}$), $S_{\mathrm{cl}, s}^{[2]}$ | $\beta' = \beta + \alpha + \varepsilon_{\mathrm{kin}}$ |

Let $d(e, o)$ denote native fine $\ell_\infty$ torus distance, $d_L(x, y) := |x/L - y|_\infty$ the coarse-scaled pseudometric (projecting fine locations to coarse units), $d_{M_{\mathrm{f}}}(X)$ and $d_r(X')$ the connected ball-cover numbers at radii $M_{\mathrm{f}}$ and $r$, and $\operatorname{Bad}(U) := \{x : \exists p \ni x \text{ with } r(U_p) > t\}$ with good-set event $G_X := \{U : \operatorname{Bad}(U) \cap X = \emptyset\}$ (and coarse analogue $\operatorname{Bad}(V), G'_{X'}$ at threshold $t'$). For an anchored regular family $E = \{E_i\}$ with anchors $o_i \in X_i$,
$$
\|E\|_{a_{\mathrm{in}}, M_{\mathrm{f}}; k, t, P} := \sup_x \sum_{i : o_i = x} \mathrm{e}^{a_{\mathrm{in}} d_{M_{\mathrm{f}}}(X_i)} \|E_i\|_{\mathrm{old}}, \qquad \|E_i\|_{\mathrm{old}} := \max_{0 \le j \le k} \sup_{U \in G_{X_i}} \sup_{\substack{|u_e^\sigma| \le t(1 + d(e, o_i))^P \\ 1 \le \sigma \le j}} \big|D_{\mathrm{left}}^j E_i(U)[u^1, \dots, u^j]\big|,
$$
where $D_{\mathrm{left}}$ differentiates $U_e \mapsto \exp(u_e) U_e$ on the smooth good-domain extension of $E_i$, and the coarse output norm $\|E'\|_{a_{\mathrm{out}}, r; k, t', P}$ replaces $(M_{\mathrm{f}}, t, d)$ by $(r, t', d_L)$. Each incoming $E_i$ is real and gauge-invariant on $G_{X_i}$ with $E_i(1) = 0$, and whenever $X_i$ is nonwrapping (fitting in an injective cover lift of radius $< \frac{1}{10} R L$), the Hessian of $a \mapsto E_i(\mathrm{e}^a)$ at $a = 0$ vanishes on every pair of affine link fields $(u_1)_\mu(x) = c_\mu^{(1)} + \sum_{\nu=1}^4 h_{\mu\nu}^{(1)} x_\nu$, $(u_2)_\mu(x) = c_\mu^{(2)} + \sum_{\nu=1}^4 h_{\mu\nu}^{(2)} x_\nu$ ($c_\mu^{(q)}, h_{\mu\nu}^{(q)} \in \mathfrak{g}$).

---

## 1. Two-stage guarded interpolation from fine tree slice to centered linear lift

To isolate the inherited regular interaction in the one-step blocked negative logarithm, compare the full one-step negative logarithm with incoming regular family $E$ against the same formula with $E \equiv 0$, holding the forced family $K$, reference tags $\vartheta$, typed seed set $\Sigma$, coupling $\beta = g^{-2}$, partition profiles, $C_n r_n$ curvature terms, and thresholds identical.

**Lemma 13.1 (Contraction of the inherited regular interaction).** *Before extracting its output constant and affine-pair Hessian, the difference between the one-step negative logarithms with $E$ and with $E = 0$ is a signed family $R_E$ of regular potentials, each carrying its complete output support and hard good-event indicator $\mathbf{1}_{G'_{X'}}$. For every required output support exponent $a_{\mathrm{out}}$ satisfying $C a_{\mathrm{out}}/L < a_{\mathrm{in}}/2$,*
$$
\|R_E\|_{a_{\mathrm{out}}, r; k, t', P} \le \big(C_J / L + \epsilon_L(g)\big) \delta, \tag{13.1}
$$
*where $C_J$ is fixed before $L$, $\delta \ge \|E\|_{a_{\mathrm{in}}, M_{\mathrm{f}}; k, t, P}$, and $\epsilon_L(g) \to 0$ as $g \to 0$ at fixed $L, k, J$ under the coupling delay. Every contribution to $R_E$ other than the isolated linear principal singleton $\operatorname{Lin}_i(V)$ of (13.4) (anchored at $o'_i = \pi o_i$) satisfies the stronger absolute hit bound, and hence anchored regular-norm bound,*
$$
p \, g \, \delta, \tag{13.2}
$$
*for an allowed scale polynomial $p = C_L(1 + r + S + \Upsilon)^M$ chosen from the finite pre-delay list.*

### 1.1 Reduction to the isolated principal singleton and large-support bound

Assume $\delta > 0$ (if $\delta = 0$, $R_E = 0$ identically). Expand the difference of negative-logarithm cluster series using the common label lists, retaining at least one $E$ factor in every surviving cluster. Any cluster that is *not* a single eligible remote principal factor $h_{\mathrm{pr}, i}$ alone in both its integrated component $\Gamma$ and its Ursell cluster $(\Gamma_1, \dots, \Gamma_n)$ contains a second small factor:
1. Either a second $E$ occurrence, or another optional factor (short analytic grade $\ge 1$ of hit $\le p g$, Gaussian ratio of fourth-moment weight $\le C_L(1 + r + S)^C \mathrm{e}^{-c_L r}$, determinant chain or long path tail of hit $\le C_L(1 + r)^C \mathrm{e}^{-c_L r}$, or incoming $K_\alpha$ accompanied by a required seed product of bound $\mathrm{e}^{-c_L S_y^2 m}$);
2. Or a single $E$ occurrence that is a companion $h_{\mathrm{comp}, i}$ (which vanishes on the small-noise plateau and therefore carries a grouped tail event $|Z_e| \ge c_L S_y$ of weight $\omega_{\mathrm{tail}} = C_L \mathrm{e}^{-c_L S_y^2}$) or an ineligible/non-remote $h_{\mathrm{raw}, i}$ (whose $600 r$ query halo meets a seed or freezing decision, placing a required seed product $|B| \le \mathrm{e}^{-c_L S_y^2 m}$ in the same component);
3. Or, inside the isolated remote principal singleton $h_{\mathrm{pr}, i} = \exp\big(-\chi_{\mathrm{int}, i}(Z) E_i(U) \prod_e \chi_{\mathrm{hard}, e}(a_e)\big) - 1$, the quadratic remainder $r_2\big(\chi_{\mathrm{int}, i}(Z) E_i(U)\big)$ from $\mathrm{e}^{-x} - 1 = -x + r_2(x)$, $r_2(x) = x^2 \int_0^1 (1 - \tau)\mathrm{e}^{-\tau x}\,\mathrm{d}\tau$ (since $\chi_{\mathrm{hard}, e} \equiv 1$ on $\operatorname{supp} \chi_{\mathrm{int}, i}$). Differentiating $r_2(\chi_{\mathrm{int}, i}(Z) E_i(U))$ through order $k$ in $V$ produces terms each containing two factors of $E_i$ or its derivatives; at each fine anchor $x$,
   $$
   \sum_{i : o_i = x} \mathrm{e}^{a_{\mathrm{in}} d_{M_{\mathrm{f}}}(X_i)/2} \|E_i\|_{\mathrm{old}}^2 \le \left(\sum_{i : o_i = x} \mathrm{e}^{a_{\mathrm{in}} d_{M_{\mathrm{f}}}(X_i)/2} \|E_i\|_{\mathrm{old}}\right)^2 \le \delta^2,
   $$
   while the remaining $\mathrm{e}^{a_{\mathrm{in}} d_{M_{\mathrm{f}}}(X_i)/2}$ pays the projected cover weight $\mathrm{e}^{a_{\mathrm{out}} d_r(X'_i)}$ (via $d_r(X'_i) \le C(1 + d_{M_{\mathrm{f}}}(X_i)/L)$ and $C a_{\mathrm{out}}/L < a_{\mathrm{in}}/2$) and the anchor-to-hit count $C_L(1 + r)^4(1 + d_{M_{\mathrm{f}}}(X_i))^4$.

Define the inverse-polynomial rescaling factor
$$
\epsilon_* := c \big[C_L(1 + r + S + \Upsilon)\big]^{-M}, \tag{13.3}
$$
with fixed $c > 0$ small and fixed post-$L$ integer $M$ large so that $\epsilon_*/\delta \ge 1$ and $\epsilon_*/g \ge 1$ after delay. Multiply every $E$ majorant weight by $\epsilon_*/\delta$ (and the quadratic singleton remainder by $(\epsilon_*/\delta)^2$) and every non-$E$ optional, seed, or tail majorant weight by $\epsilon_*/g$. Choosing $M$ to dominate the fixed component and second-logarithm polynomial costs keeps all rescaled hit sums below the positive-tree threshold $\frac{1}{2}$ at both levels of the tree recursion. Since every non-linear-singleton cluster carries either $(\epsilon_*/\delta)^2$ or $(\epsilon_*/\delta)(\epsilon_*/g)$, dividing back yields hit bound $\epsilon_*^{-2} \max(\delta^2, g \delta) \le p \, g \, \delta$ (using $\delta = \widehat{g}^{11/5} \le C g$ and $\epsilon_*^{-2} \le p$), proving (13.2).

What remains is the isolated linear principal expectation for each remote label $i$ (anchor $o = o_i$, projected anchor $o' = \pi o$, complete enlarged output support $X'_i$ including all remote queries, Gaussian windows, and tree-tag reads). The negative-logarithm sign cancels the minus sign of $-\chi_{\mathrm{int}, i}(Z) E_i(U)$, giving $\mathbf{1}_{G'_{X'_i}}(V) \operatorname{Lin}_i(V)$ with smooth unmasked value
$$
\operatorname{Lin}_i(V) = \int \mathrm{d}\vartheta_{\mathrm{tree}} \int \chi_{\mathrm{int}, i}(Z)\, E_i\big(U(\bar{a} + g Z)\big)\, \mathcal{N}\big(0, C[I_i, I_i]\big)(\mathrm{d}Z), \tag{13.4}
$$
where $I_i$ is the set of active non-tree Gaussian coordinates read by the complete label, $\mathrm{d}\vartheta_{\mathrm{tree}}$ is the product probability law of the block tree tags read on $X'_i$ (no frozen links occur and predictor likelihoods equal $1$ by remoteness), and $\bar{a}, C$ use the no-hole window formulas on those tags. (For complex $\beta$ in the coupling band $y/2 \le \operatorname{Re}\beta \le 2y$, $|\operatorname{Im}\beta| \le 3y/(1 + \log y)^{30}$, the fluctuation covariance is $y C[I_i, I_i]/\beta$, whose absolute density carries $(|\beta|/\operatorname{Re}\beta)^{d_{I_i}/2} \le \exp(9 d_{I_i}/(1 + \log y)^{60})$, absorbed by a vanishing cover reserve on large supports and tending to $1$ on bounded covers.)

**Large supports ($d_{M_{\mathrm{f}}}(X_i) \ge L^{1/3}$).** We prove
$$
\|\operatorname{Lin}_i\|_{k, t', P; o'} \le C_J \|E_i\|_{\mathrm{old}} + C_L\big(1 + r + d_{M_{\mathrm{f}}}(X_i)\big)^C t \, \|E_i\|_{\mathrm{old}}. \tag{13.5}
$$
On $\operatorname{supp} \chi_{\mathrm{int}, i}$, $|Z_e| \le \frac{1}{2}\delta_L S_y$ for every $e \in I_i$, so the remote guard estimate places $U(\bar{a} + g Z) \in G_{X_i}$ with strict margin. Differentiate (13.4) at fixed $Z$ along normalized coarse left directions $|h^\sigma(b)| \le t'(1 + d_L(b, o'))^P$ ($1 \le \sigma \le j \le k$). Applying the remote sensitivity bound separately at each coordinate $e$ in its own local coarse patch gauge (and rotating back to the global trivialization by an orthogonal adjoint map fixed at the evaluation point, so no single chart is needed even if $X_i$ winds around the torus), the first left velocity $(\partial_{h^\sigma} U_e) U_e^{-1}$ divided by the fine direction weight $t(1 + d(e, o))^P$ is bounded by $C_J + C_L r^C t(1 + |Z_e|)^C$, while higher sensitivities ($m \ge 2$ derivatives on one $U_e$) and chart conversions cost $C_L(1 + r + d_{M_{\mathrm{f}}}(X_i))^C t(1 + |Z_e|)^C$ (since $d(e, o) \le C_L r(1 + d_{M_{\mathrm{f}}}(X_i))$). Because $D_{\mathrm{left}}^j E_i$ acts on the entire link-direction array simultaneously, the purely first-sensitivity term with no density derivative costs $C_J^j \|E_i\|_{\mathrm{old}}$ with **no link-count factor** $|I_i|$. At fixed $Z$, $\chi_{\mathrm{int}, i}(Z)$ is independent of $V$, and any term differentiating the Gaussian density $\mathcal{N}(0, C[I_i, I_i])$ contains at least one covariance derivative $\partial C$, bounded via $\|\partial^\alpha C\| \le C_L t$ and $c_L I \le C[I_i, I_i] \le C_L I$ by $C_L(1 + r + d_{M_{\mathrm{f}}}(X_i))^C t(1 + |Z_{I_i}|)^{2k}$ (using $|I_i| \le C_L r^4(1 + d_{M_{\mathrm{f}}}(X_i))$). Gaussian moments of $|Z_{I_i}|$ yield (13.5). When $d_{M_{\mathrm{f}}}(X_i) \ge L^{1/3}$, writing $a_{\mathrm{out}} d_r(X'_i) \le C a_{\mathrm{out}} + \frac{1}{2} a_{\mathrm{in}} d_{M_{\mathrm{f}}}(X_i)$ leaves a spare incoming exponential $\mathrm{e}^{-p_0 d_{M_{\mathrm{f}}}(X_i)}$ ($p_0 = a_{\mathrm{in}}/4 > 0$ fixed before $L$, keeping the other $a_{\mathrm{in}}/4$ to absorb polynomials in $d_{M_{\mathrm{f}}}(X_i)$); summing over the $L^4$ fine preimage anchors $o \in \pi^{-1}(o')$ gives
$$
L^4 \mathrm{e}^{-p_0 d_{M_{\mathrm{f}}}(X_i)} \le L^4 \, \frac{15!}{\big(p_0 d_{M_{\mathrm{f}}}(X_i)\big)^{15}} \le \frac{15!}{p_0^{15} L},
$$
supplying $C_J / L$ with constant fixed before $L$.

### 1.2 Axial-to-tree-slice gauge bridge (13.6) and fluctuation bounds (13.7)

Suppose now $d_{M_{\mathrm{f}}}(X_i) < L^{1/3}$. Remoteness provides an injective rectangular lifted hull of coarse radius $\le 2 C r$ about $o'$ avoiding all seeds and freezing queries within $600 r$, and an output support $X'_i$ containing every query buffer. On $G'_{X'_i}$, fix the coarse axial gauge of $V$ based at $o'$ **at the evaluation point** (holding this gauge fixed under $V$-differentiation). By gauge covariance of $\bar{a}$, $C$, $\chi_{\mathrm{int}, i}$, and $E_i$, apply the same fixed orthogonal rotation to the normalized $V$-directions and to $Z$. Let $b = \log V$ in this fixed axial gauge on the hull and buffer, extended to the torus by one fixed spatial cutoff equal to $1$ across the entire buffer (radius $5r$, vanishing beyond $10r$). Along the canonical coarse axial path from $o'$ to bond $j$, sorting swaps at most $C(1 + d_L(j, o'))$ good coarse plaquettes of chord $\le t'$, so
$$
|b(j)| \le C t'\big(1 + d_L(j, o')\big), \qquad |\partial b(j)| \le C t'\big(1 + d_L(j, o')\big)^P, \qquad \max_{2 \le |\alpha| \le k} |\partial^\alpha b(j)| \le C_L r^C (t')^2,
$$
with $C$ fixed before $L$ and $C r t' \ll 1$ strictly inside the injective logarithm chart.

Recall that on the fine tree slice, $U(\bar{a} + s g Z)_e = \mathrm{e}^{\bar{a}_e + s g Z_e} \overline{V}_e$ for non-tree edges and $U_e = I$ on internal tree edges, where $\log \overline{V} = T_{\mathrm{cp}} b$ ($0$ on internal edges, $b_{\mathrm{bond}(e)}$ on block-crossing edges). Let $A_0$ be the free stationary column ($K A_0 = Q_1^* K'$, $Q_1 A_0 = I - \kappa^{-1} K'$) and $A_{\mathrm{tr}} b = A_0 b + d_0 \varphi(b)$ the tree-constrained stationary lift, where for fine site $x$ in the block with root $L y$,
$$
\varphi(b)_x := -\psi_y(A_0 b) - \sum_{e' \in \mathrm{tree}(L y, x)} \operatorname{sign}(e') (A_0 b)_{|e'|}, \qquad \big(d_0 \varphi(b)\big)_e = \varphi(b)_{e_+} - \varphi(b)_{e_-},
$$
so $(A_{\mathrm{tr}} b)_e = 0$ on every tree edge $e$. Inside the fine-gauge-invariant evaluation of $E_i$, apply the $V$-dependent fine gauge $\mathrm{e}^{\varphi(b)_x}$ by setting, on every edge $e = (e_-, e_+) \in E(X_i^+)$ (where $X_i^+$ contains the full fine input support of $E_i$ and its one-time flag-read plaquettes),
$$
u(V, s Z)_e := \log\!\Big(\mathrm{e}^{\varphi_{e_-}} U(\bar{a} + s g Z)_e \, \mathrm{e}^{-\varphi_{e_+}}\Big), \qquad 0 \le s \le 1, \quad \varphi = \varphi(b). \tag{13.6}
$$
Since $|\varphi_x| \le C_L r^C t$ (tree depth $\le 4 L$, $\|A_0\|_{\mathrm{row}} \le C_J/L$, $\|\psi A_0\|_{\mathrm{row}} \le C_J$) and $|\bar{a}_e + s g Z_e|, |(T_{\mathrm{cp}} b)_e| \le C_L r^C t + \frac{1}{2}\delta_L t$ on $\operatorname{supp} \chi_{\mathrm{int}, i}$, the group product in (13.6) stays strictly inside the injective logarithm chart, and fine gauge invariance gives $E_i\big((\mathrm{e}^{u(V, sZ)_e})_e\big) = E_i\big(U(\bar{a} + s g Z)\big)$ and identical flag predicates on $X_i$.

Endow fine logarithmic fields on $E(X_i^+)$ with the anchored weighted norm
$$
\|u\|_{o, P} := \sup_{e \in E(X_i^+)} \frac{|u_e|}{\big(1 + d(e, o)\big)^P}.
$$
Let $\alpha$ denote an ordered tuple of normalized coarse left $V$-derivatives based at $o'$. We verify all four fluctuation and response bounds on $\operatorname{supp} \chi_{\mathrm{int}, i}$:
$$
\begin{aligned}
\max_{|\alpha| \le k} \big\|\partial^\alpha\big(u(V, 0) - A_0 b\big)\big\|_{o, P} &\le C_L r^C t^2, \\
\big\|t^{-1} \partial u(V, Z) - t^{-1} A_0 \partial b\big\|_{o, P} &\le C_L r^C t (1 + |Z|)^C, \\
\max_{2 \le |\alpha| \le k} \big\|t^{-1} \partial^\alpha u(V, Z)\big\|_{o, P} &\le C_L r^C t (1 + |Z|)^C, \\
\max_{|\alpha| \le k} \big\|t^{-1} \partial^\alpha \partial_s^j u(V, s Z)\big\|_{o, P} &\le C_L r^C (g/t)^j (1 + |Z|)^C, \qquad j = 1, 2.
\end{aligned} \tag{13.7}
$$

*Proof of (13.7).*
1. **Deterministic error ($Z = 0$).** By the remote mean comparison in the fixed coarse gauge, $\max_{|\alpha| \le k} |\partial^\alpha(\bar{a} - (A_{\mathrm{tr}} - T_{\mathrm{cp}})b)_e| \le C_L r^C t(t + \mathrm{e}^{-c_L r}) \le C_L r^C t^2$ (using $\mathrm{e}^{-c_L r} \le t$ after delay; cutoff tails of $A_0, \psi$ outside the agreement region carry $\mathrm{e}^{-c_L r}$). On every non-tree edge $e$, $U(\bar{a})_e = \mathrm{e}^{\bar{a}_e} \mathrm{e}^{(T_{\mathrm{cp}} b)_e}$, so the linear Baker–Campbell–Hausdorff (BCH) sum in $\log(\mathrm{e}^{\varphi_{e_-}} \mathrm{e}^{\bar{a}_e} \mathrm{e}^{(T_{\mathrm{cp}} b)_e} \mathrm{e}^{-\varphi_{e_+}})$ is
   $$
   \varphi_{e_-} + \bar{a}_e + (T_{\mathrm{cp}} b)_e - \varphi_{e_+} = (A_{\mathrm{tr}} b)_e - (d_0 \varphi(b))_e + \big(\bar{a} - (A_{\mathrm{tr}} - T_{\mathrm{cp}})b\big)_e = (A_0 b)_e + O_L(r^C t^2).
   $$
   On an internal tree edge $e = (x, y)$, $U_e = I$ and $(A_{\mathrm{tr}} b)_e = 0$, so (13.6) reduces to $\log(\mathrm{e}^{\varphi_x} \mathrm{e}^{-\varphi_y}) = \varphi_x - \varphi_y + O(|\varphi|^2) = -(d_0 \varphi(b))_e + O_L(r^C t^2) = (A_0 b)_e + O_L(r^C t^2)$. Every nonlinear BCH commutator has degree $\ge 2$ in $(\varphi, \bar{a}, T_{\mathrm{cp}} b)$, whose values and derivatives through order $k$ are bounded by $C_L r^C t$, hence costs $C_L r^C t^2$.
2. **First sensitivity error.** In the fixed coarse gauge, the linear noise $g Z_e$ on non-tree links has zero $V$-derivative ($\partial(g Z_e) = 0$). Therefore $\partial\big(u(V, Z) - u(V, 0)\big)$ arises purely from BCH commutators pairing at least one factor of $g Z_e$ with at least one $V$-differentiated factor among $(\varphi, \bar{a}, T_{\mathrm{cp}} b)$, giving norm $\le C_L r^C t \cdot g|Z| (1 + |Z|)^C \le C_L r^C t^2 (1 + |Z|)^C$ (since $g = t S_y^{-1} \le C t$). Combining with Line 1 and dividing by $t$ yields Line 2.
3. **Higher sensitivities ($2 \le |\alpha| \le k$).** For $|\alpha| \ge 2$, the linear response $A_0 \partial^\alpha b$ already satisfies $\|A_0 \partial^\alpha b\|_{o, P} \le C_L r^C (t')^2 \le C_L r^C t^2$ from higher derivatives of $b = \log V$, while $\partial^\alpha(u(V, 0) - A_0 b) = O_L(r^C t^2)$ by Line 1 and $\partial^\alpha(u(V, Z) - u(V, 0))$ pairs $g|Z_e| \le \delta_L t$ with $V$-derivatives totaling at least two factors of $t$ (or one $|\alpha| \ge 2$ derivative of size $t^2$). Dividing by $t$ yields Line 3.
4. **Noise $s$-derivatives ($j = 1, 2$).** Differentiating $u(V, s Z)_e = \log(\mathrm{e}^{\varphi_{e_-}} \mathrm{e}^{\bar{a}_e + s g Z_e} \mathrm{e}^{(T_{\mathrm{cp}} b)_e} \mathrm{e}^{-\varphi_{e_+}})$ $j$ times in $s$ brings $j$ factors of $g Z_e$ multiplied by analytic BCH kernel derivatives in $(\varphi, \bar{a} + s g Z, T_{\mathrm{cp}} b)$ whose $V$-derivatives through order $k$ cost $C_L r^C (1 + |Z|)^C$. Thus $\|\partial^\alpha \partial_s^j u(V, sZ)\|_{o, P} \le C_L r^C g^j (1 + |Z|)^C$. Dividing by $t$ gives $t^{-1} g = g/t$ for $j = 1$, and $t^{-1} g^2 = t (g/t)^2 \le (g/t)^2$ for $j = 2$ because $t < 1$. $\square$

### 1.3 Two-stage guarded interpolation, curl check (13.8), and scaled differential bound (13.9)

Define the rescaled logarithmic germ $\widehat{E}(u) := E_i\big((\mathrm{e}^{t u_e})_e\big)$. We verify that two families of paths lie strictly inside the fine good domain $G_{X_i}$ on $X_i^+$:
- **Path I (Noise interpolation at fixed $V$):** $s \mapsto t^{-1} u(V, s Z)$ for $0 \le s \le 1$ and $Z \in \operatorname{supp} \chi_{\mathrm{int}, i}$. Since $|s Z_e| \le |Z_e| \le \frac{1}{2}\delta_L S_y$, the remote small-field criterion places $U(\bar{a} + s g Z)$ strictly inside $G_{X_i}$ ($r(U_p) < \frac{1}{2}\delta_{\mathrm{fine}} t < t$). By (13.6), $(\mathrm{e}^{u(V, sZ)_e})_{e \in E(X_i^+)}$ is a fine gauge transform of $U(\bar{a} + s g Z)|_{E(X_i^+)}$, hence has identical plaquette chords $r < \frac{1}{2}\delta_{\mathrm{fine}} t < t$ on every plaquette tested by $G_{X_i}$.
- **Path II (Two-stage deterministic interpolation at $Z = 0$):**
  $$
  u^{(1)}(\tau) := (1 - \tau)\, u(V, 0) + \tau\, A_0 b \quad (0 \le \tau \le 1), \qquad u^{(2)}(\tau) := \tau\, A_0 b \quad (0 \le \tau \le 1).
  $$
  Along both segments, $\sup_{e \in E(X_i^+)} |u^{(a)}(\tau)_e| \le C_L r^C t \ll 1$, and Line 1 of (13.7) gives $\sup_{e \in E(X_i^+)} |u(V, 0)_e - (A_0 b)_e| \le C_L r^C t^2$ (since $d(e, o) \le C_L r^C$). By Theorem 8.1, $d_1 A_0 = \Psi d_1'$ where $\Psi$ has exponential row sum $\le C_J L^{-2}$ in coarse distance $d_L$ at rate $c_J > 0$. Inside the $3r$ buffer around $X'_i$, every coarse plaquette is good ($r(V_q) \le t'$), so $|(d_1' b)_q| \le C t' + C_L r^C t^2$; outside the buffer, $|d_1' b| \le C_L r^C t$ is damped by $\mathrm{e}^{-c_J c r}$. Hence near every fine plaquette $p$ tested by $G_{X_i}$,
  $$
  |(d_1 A_0 b)_p| = |(\Psi d_1' b)_p| \le C_J L^{-2} t' + C_L r^C \big(t^2 + t \mathrm{e}^{-c_L r}\big). \tag{13.8}
  $$
  By BCH on the four links of $p$, $r\big(\mathrm{e}^{u^{(a)}(\tau)_p}\big) \le |(d_1 u^{(a)}(\tau))_p| + C_L r^C t^2 \le |(d_1 A_0 b)_p| + C_L' r^C t^2 \le C_J L^{-2} t' + C_L'' r^C(t^2 + t \mathrm{e}^{-c_L r})$. Because $t'/t \le 2$, choosing $L$ large first so $2 C_J L^{-2} < \frac{1}{4}$ and then delaying $g \to 0$ so $C_L'' r^C(t + \mathrm{e}^{-c_L r}) < \frac{1}{4}$ gives $r(\mathrm{e}^{u^{(a)}(\tau)_p}) < \frac{1}{2} t < t$, placing both segments of Path II strictly inside $G_{X_i}$ (and extending outside $X_i^+$ to the torus without altering coordinates in $X_i^+$).

**Proof of the scaled differential bound (13.9).** On every point $u$ of Path I or Path II, $\sup_{e \in E(X_i^+)} |t u_e| \le C_L r^C t \ll 1$ and $(\mathrm{e}^{t u_e})_e \in G_{X_i}$. We prove that for $0 \le j \le k$,
$$
\sup_{\|v^r\|_{o, P} \le 1, \, 1 \le r \le j} \big|\partial^j \widehat{E}(u)[v^1, \dots, v^j]\big| \le C_J \|E_i\|_{\mathrm{old}}. \tag{13.9}
$$
Indeed, for each edge $e \in E(X_i^+)$, write $\exp\big(t u_e + t \sum_{r=1}^j s_r v_e^r\big) = \exp\big(\Phi_e(s_1, \dots, s_j)\big) \exp(t u_e)$ via $\Phi_e(s) = \log\big(\exp(t u_e + t \sum_{r=1}^j s_r v_e^r)\exp(-t u_e)\big)$. For any nonempty subset $\{r_1, \dots, r_m\} \subseteq \{1, \dots, j\}$ ($1 \le m \le j$), analyticity of the right-trivialized exponential map near $|t u_e| \le C_L r^C t \ll 1$ bounds the mixed partial derivative at $s = 0$ by
$$
\big|\partial_{s_{r_1}} \cdots \partial_{s_{r_m}} \Phi_e(0)\big| \le C_m \prod_{q=1}^m \big[t(1 + d(e, o))^P\big] = t(1 + d(e, o))^P \cdot C_m \big[t(1 + d(e, o))^P\big]^{m-1}.
$$
On $E(X_i^+)$ with $d_{M_{\mathrm{f}}}(X_i) < L^{1/3}$, $t(1 + d(e, o))^P \le C_L r^C t \to 0$ as $g \to 0$ at fixed $L$, so $C_m [t(1 + d(e, o))^P]^{m-1} \le 1$ after delay (while for $m = 1$, $\partial_{s_r} \Phi_e(0) = t v_e^r + O(|t u_e| \cdot t|v_e^r|)$ satisfies $|\partial_{s_r}\Phi_e(0)| \le C_J t(1 + d(e, o))^P$). Expressing $\partial_{s_1}\cdots\partial_{s_j}|_{s=0} E_i\big((\mathrm{e}^{\Phi_e(s)}\mathrm{e}^{t u_e})_e\big)$ as a finite linear combination (over set partitions of $\{1, \dots, j\}$, whose count depends only on $j \le k$) of sequential left derivatives $D_{\mathrm{left}}^p E_i\big((\mathrm{e}^{t u_e})_e\big)[w^1, \dots, w^p]$ with $|w_e^q| \le C_J t(1 + d(e, o))^P$ acts on the whole link-direction array simultaneously without introducing $|E(X_i^+)|$, proving (13.9).

Finally, put $y := b / t'$ and $T := (t'/t) A_0$, so $t^{-1} A_0 b = T y$. In the coarse norm $\|y\|_{\mathrm{coarse}, o', P} := \sup_j |y(j)| / (1 + d_L(j, o'))^P$, we have $\|y\|_{\mathrm{coarse}, o', P} \le C$, $\|\partial y\|_{\mathrm{coarse}, o', P} \le C$ ($C$ fixed before $L$), and $\|\partial^\alpha y\|_{\mathrm{coarse}, o', P} \le C_L r^C t$ for $2 \le |\alpha| \le k$. Decompose $f := T y$ on the cover by link direction $\mu \in \{1, 2, 3, 4\}$ as
$$
T y = \operatorname{const}(y) + \operatorname{lin}(y) + \operatorname{rem}(y), \tag{13.10}
$$
where $\operatorname{const}(y)_\mu(x) := f_\mu(o)$, $\operatorname{lin}(y)_\mu(x) := \sum_{\nu=1}^4 (x_\nu - o_\nu) (\nabla_{f, \nu}^+ f_\mu)(o)$ with $(\nabla_{f, \nu}^+ f_\mu)(z) := f_\mu(z + \hat{\nu}) - f_\mu(z)$ and lifted displacement $x - o \in \mathbb{Z}^4$, and $\operatorname{rem}(y) := T y - \operatorname{const}(y) - \operatorname{lin}(y)$.

---

## 2. Polarization vanishing of lower jets and $L^{-5}$ per-anchor contraction

### 2.1 Proof of the $C_J/L$, $C_J/L^2$, $C_J/L^3$ spatial scaling bounds (13.11)

We prove that as operators from $(\text{coarse fields}, \|\cdot\|_{\mathrm{coarse}, o', P})$ to $(\text{fine fields on } E(X_i^+), \|\cdot\|_{o, P})$,
$$
\|\operatorname{const}\| \le \frac{C_J}{L}, \qquad \|\operatorname{lin}\| \le \frac{C_J}{L^2}, \qquad \|\operatorname{rem}\| \le \frac{C_J}{L^3}, \tag{13.11}
$$
with constants $C_J$ independent of $L$.

*Proof of (13.11).* Let $\|y\|_{\mathrm{coarse}, o', P} \le 1$ and $f = T y = (t'/t) A_0 y$ ($1/2 \le t'/t \le 2$). By Theorem 8.1, for $v \in \{0, 1, 2\}$ fine forward differences, $\sup_z \sum_j \mathrm{e}^{c_J |z/L - j|_1} \|(\nabla_f^v A_0)(z, j)\| \le C_J L^{-1-v}$. Since $|o/L - o'|_\infty \le 1/2$, $(1 + d_L(j, o'))^P \le C_P (1 + d(z, o)/L)^P (1 + |z/L - j|_1)^P$; absorbing the polynomial moment into $\mathrm{e}^{c_J |z/L - j|_1}$ gives
$$
\big|(\nabla_f^v f)_\mu(z)\big| \le C_J L^{-1-v} \big(1 + d(z, o)/L\big)^P, \qquad v \in \{0, 1, 2\}.
$$
At $z = o$, $|f_\mu(o)| \le C_J L^{-1}$ and $|(\nabla_{f, \nu}^+ f_\mu)(o)| \le C_J L^{-2}$, which immediately gives $\|\operatorname{const}(y)\|_{o, P} \le C_J L^{-1}$ and, because $P \ge 2 \ge 1$,
$$
\frac{|\operatorname{lin}(y)_\mu(x)|}{(1 + d(x, o))^P} \le \frac{4 C_J L^{-2} d(x, o)}{(1 + d(x, o))^P} \le 4 C_J L^{-2}.
$$
For $\operatorname{rem}(y)_\mu(x)$, split into two distance regimes (noting that $X_i^+$ is nonwrapping, so torus and cover distances coincide on $X_i^+$; even after periodization, torus distance only decreases $(1 + d)^P$ against periodized exponential decay):
1. **$d(x, o) \le L$:** Join $o = z^{(0)}, z^{(1)}, \dots, z^{(m)} = x$ by a coordinate path of $m = |x - o|_1 \le 4 d(x, o) \le 4 L$ signed steps $z^{(q)} - z^{(q-1)} = \epsilon_q \hat{\nu}_q$ ($\epsilon_q \in \{\pm 1\}$). Setting $w^{(q)} := z^{(q-1)}$ when $\epsilon_q = +1$ and $w^{(q)} := z^{(q)}$ when $\epsilon_q = -1$, we have $f_\mu(z^{(q)}) - f_\mu(z^{(q-1)}) = \epsilon_q (\nabla_{f, \nu_q}^+ f_\mu)(w^{(q)})$ and $\sum_{q : \nu_q = \nu} \epsilon_q = x_\nu - o_\nu$, so
   $$
   \operatorname{rem}(y)_\mu(x) = \sum_{q=1}^m \epsilon_q \Big((\nabla_{f, \nu_q}^+ f_\mu)(w^{(q)}) - (\nabla_{f, \nu_q}^+ f_\mu)(o)\Big).
   $$
   Telescoping each summand once more from $o$ to $w^{(q)}$ along at most $|w^{(q)} - o|_1 \le 4 d(x, o) + 1$ signed unit steps expresses $\operatorname{rem}(y)_\mu(x)$ as a sum of at most $20\, d(x, o)^2$ second forward differences $(\nabla_{f, \rho}^+ \nabla_{f, \nu_q}^+ f_\mu)(\tilde{z})$ evaluated at sites $\tilde{z}$ with $d(\tilde{z}, o) \le L + 1$, where $(1 + d(\tilde{z}, o)/L)^P \le 3^P$ and $|(\nabla_f^2 f)_\mu(\tilde{z})| \le C_J' L^{-3}$. Since $P \ge 2$,
   $$
   \frac{|\operatorname{rem}(y)_\mu(x)|}{(1 + d(x, o))^P} \le \frac{20 C_J' L^{-3} d(x, o)^2}{(1 + d(x, o))^2} \le 20 C_J' L^{-3}.
   $$
2. **$d(x, o) > L$:** Triangle inequality and $P \ge 2$ give $(1 + d(x, o)/L)^P / (1 + d(x, o))^P \le 2^P L^{-P} \le 2^P L^{-2}$, $(1 + d(x, o))^{-P} \le L^{-2}$, and $d(x, o)/(1 + d(x, o))^P \le (1 + d(x, o))^{1-P} \le L^{-1}$, so
   $$
   \frac{|\operatorname{rem}(y)_\mu(x)|}{(1 + d(x, o))^P} \le \frac{|f_\mu(x)| + |\operatorname{const}(y)_\mu(x)| + |\operatorname{lin}(y)_\mu(x)|}{(1 + d(x, o))^P} \le C_J(2^P + 1 + 4) L^{-3}. \quad \square
   $$

### 2.2 Gauge-variation proof of lower-jet vanishing (13.12)

At $u = 0$, $\widehat{E}(0) = E_i(1) = 0$. Global constant color-gauge invariance $E_i(g U g^{-1}) = E_i(U)$ ($g \in G$) gives $\widehat{E}(\operatorname{Ad}(g) u) = \widehat{E}(u)$, so for each edge $e$ the linear form $X \mapsto \partial_{u_e} \widehat{E}(0)[X]$ on $\mathfrak{g}$ is $\operatorname{Ad}(G_0)$-invariant; because $\mathfrak{g}$ is simple, $Z(\mathfrak{g}) = \{0\}$ forces $\partial_{u_e} \widehat{E}(0) = 0$ and hence $\partial \widehat{E}(0) \equiv 0$. Furthermore:
- **Affine-pair Hessian vanishing:** By the incoming regular hypothesis on the nonwrapping lift $X_i$, $\partial^2 \widehat{E}(0)[u_1, u_2] = 0$ for every pair of affine link fields $u_1, u_2$ (in particular on $(\operatorname{const}, \operatorname{const})$, $(\operatorname{const}, \operatorname{lin})$, and $(\operatorname{lin}, \operatorname{lin})$).
- **Constant-against-arbitrary Hessian vanishing ($\partial^2 \widehat{E}(0)[c, u] = 0$ for all $u$):** Let $c$ be any constant link field ($c_{(x, x+\hat{\mu})} = c_\mu \in \mathfrak{g}$) and $u$ an **arbitrary** fine link field. Choose a periodic site function $\alpha_{\mathrm{per}} : \Lambda_{\mathrm{f}} \to \mathfrak{g}$ satisfying $\alpha_{\mathrm{per}}(x) = \sum_{\nu=1}^4 (x_\nu - o_\nu) c_\nu$ on all vertices of the nonwrapping set $X_i^+$. On $e \in E(X_i^+)$, $\alpha_{\mathrm{per}}(e_+) - \alpha_{\mathrm{per}}(e_-) = c_e$. By fine gauge invariance on $G_{X_i}$ for small $s_1, s_2$,
  $$
  \widehat{E}(s_2 u) = E_i\!\Big(\big(\mathrm{e}^{-t s_1 \alpha_{\mathrm{per}}(e_-)} \mathrm{e}^{t s_2 u_e} \mathrm{e}^{t s_1 \alpha_{\mathrm{per}}(e_+)}\big)_e\Big) = \widehat{E}\!\big(s_1 c + s_2 u + s_1 s_2 B_{1,1}(\alpha, u) + O(s_1^2 + s_2^3)\big),
  $$
  since $\widehat{E}$ only reads links in $E(X_i) \subset E(X_i^+)$. Taking $\partial_{s_1}\partial_{s_2}|_{s_1 = s_2 = 0}$ and using $\partial \widehat{E}(0) \equiv 0$ yields $0 = \partial^2 \widehat{E}(0)[c, u] + \partial \widehat{E}(0)[B_{1,1}(\alpha, u)] = \partial^2 \widehat{E}(0)[c, u]$.

We now prove that for every constant link field $c$ and every affine link field $d$ on the lift,
$$
\partial^3 \widehat{E}(0)[c, c, c] = 0, \qquad \partial^3 \widehat{E}(0)[c, c, d] = 0, \qquad \partial^4 \widehat{E}(0)[c, c, c, c] = 0, \tag{13.12}
$$
and hence by multilinear polarization $\partial^3 \widehat{E}(0)[c^{(1)}, c^{(2)}, c^{(3)}] = \partial^3 \widehat{E}(0)[c^{(1)}, c^{(2)}, d] = \partial^4 \widehat{E}(0)[c^{(1)}, c^{(2)}, c^{(3)}, c^{(4)}] = 0$ for arbitrary constant fields $c^{(1)}, \dots, c^{(4)}$ and affine $d$.

*Proof of (13.12).* Extend $s c + s^2 d$ outside $E(X_i^+)$ by zero and set $\alpha(x) := \sum_{\nu=1}^4 (x_\nu - o_\nu) c_\nu$ on the vertices of $X_i^+$, extended periodically to $\alpha_{\mathrm{per}}$ on $\Lambda_{\mathrm{f}}$. Note that $[c_\mu, c_\nu]$ need **not** vanish when $\mu \neq \nu$. Apply the periodic site gauge $g_x(s) := \exp(t s \, \alpha_{\mathrm{per}}(x))$ to the links $U_e(s) := \exp\big(t(s c_e + s^2 d_e)\big)$. For $|s|$ small, $U(s) \in G_{X_i}$, so fine gauge invariance gives $\widehat{E}(s c + s^2 d) = E_i(g(s) \cdot U(s))$. On every required edge $e = (x, x + \hat{\mu}) \in E(X_i^+)$, $\alpha(x + \hat{\mu}) = \alpha(x) + c_\mu$. Applying BCH to $(g(s) \cdot U(s))_e = \mathrm{e}^{t s \alpha(x)} \mathrm{e}^{t s c_\mu + t s^2 d_\mu(x)} \mathrm{e}^{-t s(\alpha(x) + c_\mu)}$:
1. First product: $\log\big(\mathrm{e}^{t s \alpha(x)} \mathrm{e}^{t s c_\mu + t s^2 d_\mu(x)}\big) = t s(\alpha(x) + c_\mu) + s^2\big(t d_\mu(x) + \frac{1}{2} t^2 [\alpha(x), c_\mu]\big) + O(s^3) =: -C + s^2 t w_\mu(x) + O(s^3)$, where $C := -t s(\alpha(x) + c_\mu)$.
2. Second product: in $\log\big(\mathrm{e}^{-C + s^2 t w_\mu(x) + O(s^3)} \mathrm{e}^C\big)$, the $O(s)$ linear term $(-C) + C = 0$ cancels identically, and the leading commutator $\frac{1}{2}[-C + O(s^2), C] = \frac{1}{2}[O(s^2), O(s)] = O(s^3)$ because $[-C, C] = 0$! Dividing by $t$, the gauged scaled logarithm on $E(X_i^+)$ is
   $$
   \tilde{u}_\mu(x; s) := \frac{1}{t}\log\big((g(s)\cdot U(s))_{(x, x+\hat{\mu})}\big) = s^2 w_\mu(x) + s^3 r_{3,\mu}(x) + s^4 r_{4,\mu}(x) + O(s^5),
   $$
   where
   $$
   w_\mu(x) = d_\mu(x) + \frac{t}{2}\big[\alpha(x), c_\mu\big] = d_\mu(x) + \frac{t}{2} \sum_{\nu=1}^4 (x_\nu - o_\nu) [c_\nu, c_\mu]
   $$
   is **affine in $x$** on the lift (equivalently, $[\alpha(x), \alpha(x + \hat{\mu})] = [\alpha(x), \alpha(x)] + [\alpha(x), c_\mu] = [\alpha(x), c_\mu]$ has degree at most $1$ in $x - o$ because the bracket of the site-linear form $\alpha(x)$ with itself vanishes identically).

Now expand $\widehat{E}(s c + s^2 d) = \widehat{E}(\tilde{u}(s))$ in powers of $s$ at $s = 0$ using $\widehat{E}(0) = 0$ and $\partial \widehat{E}(0) \equiv 0$:
$$
\widehat{E}\big(s^2 w + s^3 r_3 + s^4 r_4 + O(s^5)\big) = s^4 \left(\underbrace{\partial \widehat{E}(0)[r_4]}_{=0} + \frac{1}{2} \partial^2 \widehat{E}(0)[w, w]\right) + O(s^5) = O_{X_i}(s^5),
$$
because $w$ is affine on the lift and $\partial^2 \widehat{E}(0)$ annihilates every affine pair! Conversely, expanding $\widehat{E}(s c + s^2 d)$ directly and using $\partial^2 \widehat{E}(0)[c, c] = \partial^2 \widehat{E}(0)[c, d] = \partial^2 \widehat{E}(0)[d, d] = 0$ (both $c$ and $d$ are affine) gives
$$
\widehat{E}(s c + s^2 d) = \frac{s^3}{6} \partial^3 \widehat{E}(0)[c, c, c] + s^4 \left(\frac{1}{2} \partial^3 \widehat{E}(0)[c, c, d] + \frac{1}{24} \partial^4 \widehat{E}(0)[c, c, c, c]\right) + O(s^5).
$$
Equating coefficients of $s^3$ and $s^4$ with $O(s^5)$ gives $\partial^3 \widehat{E}(0)[c, c, c] = 0$, then (setting $d = 0$) $\partial^4 \widehat{E}(0)[c, c, c, c] = 0$, and then (for arbitrary affine $d$) $\partial^3 \widehat{E}(0)[c, c, d] = 0$. Replacing $c$ by $\sum_q \lambda_q c^{(q)}$ and extracting multilinear coefficients in $\lambda$ polarizes all three identities to distinct constant arguments. $\square$

### 2.3 Noise-evenness cancellation, order-by-order power counting, and proof of (13.13)

We now prove that for $d_{M_{\mathrm{f}}}(X_i) < L^{1/3}$,
$$
\|\operatorname{Lin}_i\|_{k, t', P; o'} \le \Big(C_J L^{-5} + C_L r^C \big(t + S^{-2}\big)\Big) \|E_i\|_{\mathrm{old}}. \tag{13.13}
$$

*Proof of (13.13) and completion of Lemma 13.1.* Fix a derivative order $j \in \{0, 1, \dots, k\}$ in normalized coarse directions $h^1, \dots, h^j$ based at $o'$.
- **High derivative orders ($5 \le j \le k$):** Differentiate $\widehat{E}(t^{-1} u(V, Z))$ inside (13.4) at fixed $Z$. By (13.7) Lines 2–3 and the Gaussian score bound, every term involving a density derivative, a higher sensitivity ($|\alpha| \ge 2$), or the difference $t^{-1}\partial_{h^q} u(V, Z) - T \partial_{h^q} y$ carries an explicit factor of $t$ and integrates to $C_L r^C t \|E_i\|_{\mathrm{old}}$. The single remaining term $\partial^j \widehat{E}(t^{-1} u(V, Z))[T \partial_{h^1} y, \dots, T \partial_{h^j} y]$ has $j \ge 5$ arguments of $\|\cdot\|_{o, P}$-norm $\le C_J / L$ by (13.11), so (13.9) on Path I bounds it by $C_J (C_J/L)^j \|E_i\|_{\mathrm{old}} \le C_J' L^{-5} \|E_i\|_{\mathrm{old}}$.
- **Low derivative orders ($0 \le j \le 4$):**
  1. *Noise Taylor expansion and odd-$Z$ cancellation:* Expand $s \mapsto \widehat{E}(t^{-1} u(V, s Z))$ to first order at $s = 0$ with integral remainder:
     $$
     \widehat{E}\big(t^{-1} u(V, Z)\big) = \widehat{E}\big(t^{-1} u(V, 0)\big) + \partial \widehat{E}\big(t^{-1} u(V, 0)\big)\big[t^{-1}\partial_s u(V, 0; Z)\big] + \int_0^1 (1 - s)\, \partial_s^2 \Big(\widehat{E}\big(t^{-1} u(V, sZ)\big)\Big) \mathrm{d}s.
     $$
     Because $u(V, (-s)Z) = u(V, s(-Z))$, $t^{-1}\partial_s|_{s=0} u(V, sZ)$ is linear (odd) in $Z$, whereas $\chi_{\mathrm{int}, i}(Z)$ is even in $Z$ and the centered Gaussian density $p_V(Z)$ of $\mathcal{N}(0, C[I_i, I_i](V))$ (together with every $V$-derivative $\partial_V^\alpha p_V(Z)$ at fixed $Z$, since $p_V(-Z) = p_V(Z)$ for all $V$) is even in $Z$. Hence **the linear $s^1$ term integrates to zero identically through all $V$-derivatives** (this holds equally for the complex centered Gaussian $\mathcal{N}(0, y C[I_i, I_i]/\beta)$). In the $s^2$ integral remainder, differentiating up to $j \le 4$ times in $V$ invokes $\partial^m \widehat{E}$ on Path I only up to order $m \le j + 2 \le 6 \le k$; by (13.9), Line 4 of (13.7) ($j_{\mathrm{noise}} = 1, 2$), and Gaussian score moments in dimension $|I_i| \le C_L r^C$, the $s^2$ remainder is bounded by $C_L r^C (g/t)^2 \|E_i\|_{\mathrm{old}} = C_L r^C S_y^{-2} \|E_i\|_{\mathrm{old}} \le C_L' r^C S^{-2} \|E_i\|_{\mathrm{old}}$ (since $S_y = t/g \asymp S$).
  2. *Guard expectation and passage to $\widehat{E}(T y)$:* In the $Z$-independent deterministic term $\mathbb{E}_Z[\chi_{\mathrm{int}, i}(Z)]\, \widehat{E}(t^{-1} u(V, 0))$, the complement $\{ \chi_{\mathrm{int}, i}(Z) \neq 1 \}$ forces $|Z_e| \ge \frac{1}{8}\delta_L S_y$ for at least one of $|I_i| \le C_L r^C$ coordinates, so union bound and covariance-score moments give $\mathbb{E}_Z[\chi_{\mathrm{int}, i}(Z)] = 1 + O_k(C_L r^C \mathrm{e}^{-c_L S_y^2})$. Along Stage 1 of Path II ($u^{(1)}(\tau)$), replacing $\widehat{E}(t^{-1} u(V, 0))$ by $\widehat{E}(T y)$ uses (13.9) up to order $j + 1 \le 5 \le k$ and Line 1 of (13.7) ($\|\partial^\alpha(t^{-1} u(V, 0) - T y)\|_{o, P} \le C_L r^C t$), costing $C_L r^C t \|E_i\|_{\mathrm{old}}$. In $\partial_V^j(\widehat{E}(T y))$, any term with $|\alpha| \ge 2$ derivatives hitting $y$ satisfies $\|\partial^\alpha y\|_{\mathrm{coarse}, o', P} \le C_L r^C t$ and likewise costs $C_L r^C t \|E_i\|_{\mathrm{old}}$.
  3. *Deterministic Taylor power counting along $\tau T y$:* It remains to bound $\partial^j \widehat{E}(T y)[T v_1, \dots, T v_j]$ where $v_q = \partial_{h^q} y$ ($\|y\|_{\mathrm{coarse}}, \|v_q\|_{\mathrm{coarse}} \le C$). Expand $\tau \mapsto \partial^j \widehat{E}(\tau T y)[T v_1, \dots, T v_j]$ at $\tau = 0$ to order $4 - j$ with integral remainder
     $$
     \int_0^1 \frac{(1 - \tau)^{4 - j}}{(4 - j)!}\, \partial^5 \widehat{E}(\tau T y)\big[\underbrace{T y, \dots, T y}_{5 - j}, T v_1, \dots, T v_j\big]\, \mathrm{d}\tau.
     $$
     By (13.9) on Stage 2 of Path II ($u^{(2)}(\tau) = \tau T y$) and $\|T w\|_{o, P} \le C_J/L$ for each of the five arguments, this degree-$5$ remainder is bounded by $C_J(C_J/L)^5 \|E_i\|_{\mathrm{old}} = C_J' L^{-5} \|E_i\|_{\mathrm{old}}$. For the Taylor jets $\partial^m \widehat{E}(0)[T w_1, \dots, T w_m]$ of total degree $0 \le m \le 4$ ($w_q \in \{y, v_1, \dots, v_j\}$), $m = 0, 1$ vanish, and substituting $T w_q = c_q + \ell_q + r_q$ ($c_q = \operatorname{const}(w_q) = O(L^{-1})$, $\ell_q = \operatorname{lin}(w_q) = O(L^{-2})$, $r_q = \operatorname{rem}(w_q) = O(L^{-3})$) gives:

     | Total degree $m$ | Vanishing triples/pairs/quadruples | Least-suppressed surviving types | Power of $L^{-1}$ |
     | --- | --- | --- | --- |
     | $2$ | $(c, \text{any})$ by gauge inv. + $\partial\widehat{E}(0)=0$; $(\ell, \ell)$ by affine Hessian | $(\ell, r)$ or $(r, r)$ | $\ge 2 + 3 = 5$ |
     | $3$ | $(c, c, c)$ and $(c, c, \ell)$ by polarized (13.12) | $(c, c, r)$ or $(c, \ell, \ell)$ (and higher) | $\ge \min(1+1+3, 1+2+2) = 5$ |
     | $4$ | $(c, c, c, c)$ by polarized (13.12) | $(c, c, c, \ell)$ (at least one $\ell$ or $r$) | $\ge 1 + 1 + 1 + 2 = 5$ |
     | $5+$ remainder | — | Five factors of $T$ along $\tau T y$ | $\ge 1 + 1 + 1 + 1 + 1 = 5$ |

     Applying (13.9) at $u = 0$ and (13.11) bounds every surviving jet by $C_J L^{-5} \|E_i\|_{\mathrm{old}}$, proving (13.13).

Summing (13.13) over the $L^4$ fine preimage anchors $o \in \pi^{-1}(o')$ (using $\mathrm{e}^{a_{\mathrm{out}} d_r(X'_i)} \le \mathrm{e}^{C a_{\mathrm{out}}} \mathrm{e}^{a_{\mathrm{in}} d_{M_{\mathrm{f}}}(X_i)}$ with $\mathrm{e}^{C a_{\mathrm{out}}}$ fixed before $L$) yields $\big(C_J/L + L^4 C_L r^C(t + S^{-2})\big)\delta$; combining with the large-support contraction from (13.5) and the non-singleton bound (13.2) proves (13.1) (and in `inherited.md` notation, $(C_A/L + o_{L,h}(1))\eta$). $\square$

---

## 3. First two cumulants of the no-seed bulk logarithm

### 3.1 Auxiliary $\zeta$-grading (14.1)–(14.3), profile removal, and $\beta^r$ factorization from $C/\beta$

Set incoming $E = 0$. A Taylor term of homogeneous field degree $n$ multiplying $\beta^r = g^{-2r}$ has **deficit** $n - 2r$. Inside each short analytic Mayer exponent (one label $\gamma$ per cut classical row, residual square, paired local window log determinant, regular Haar ratio, or short $C_n r_n$), multiply the grade-$i$ Taylor piece ($i \in \{1, 2, 3\}$) by $\zeta^i$ while retaining the common outer profile $\chi_{\mathrm{out}}$:
- Classical ($\beta^1$): degree $3 \mapsto$ grade $1$; degree $4 \mapsto$ grade $2$; degree $\ge 5 \mapsto$ grade $3$; exponentially small quadratic cut mismatch ($O_L(r^C \mathrm{e}^{-c_L r}) \beta b^2$) $\mapsto$ grade $3$.
- Unscaled ($\beta^0$: $C_2 r_2$, paired local $\log\det$ minus flat, regular Haar ratio): degree $2 \mapsto$ grade $2$; degree $\ge 3 \mapsto$ grade $3$.
Multiply any regular integrated component containing an exceptional factor (a required seed product, large-$Z$ tail group, long $C_n$ or base tail, determinant chain with $\ge 1$ factors of $E$ or $E_u$, or Gaussian ratio factor) once by $\zeta^3$, leaving its exceptional exponential unscaled. On the complex disk
$$
|\zeta| \le R_g := \frac{c \, g^{-1}}{\big[C_L(1 + r + S + \Upsilon)\big]^{M_{\mathrm{rad}}}} \tag{14.1}
$$
($M_{\mathrm{rad}}$ large, $c > 0$ small, $R_g > 2$ after delay), every grade-$i$ hit $p g^i |\zeta|^i$ and rescaled exceptional hit stays below the tree thresholds, so each logarithm cluster label is holomorphic in $\zeta$ on a slightly larger disk $|\zeta| \le \widetilde{R}_g$. Cauchy's estimate at $\zeta = 1$ bounds the sum of all $\zeta$-orders $\ge 3$ (retaining each label's exact support and hard indicator $\mathbf{1}_{G_X}$) by
$$
p \, g^3. \tag{14.2}
$$

Only short analytic labels $\gamma$ in no-seed, no-exception components survive at orders $\zeta^1$ and $\zeta^2$. With $T_{1,\gamma}, T_{2,\gamma}$ denoting the grade-$1$ and grade-$2$ parts carrying the negative-logarithm (positive-action) sign, expanding $1 + h_\gamma(\zeta) = \mathrm{e}^{-\zeta T_{1,\gamma} - \zeta^2 T_{2,\gamma} + O(\zeta^3)} = 1 - \zeta T_{1,\gamma} + \zeta^2(-T_{2,\gamma} + \frac{1}{2} T_{1,\gamma}^2) + O(\zeta^3)$ and taking $-\log$ via the two-level cluster expansion gives at $\zeta = 1$:
$$
\sum_\gamma \mathbf{1}_{G'_{X_\gamma}} \mathbb{E}[T_{1,\gamma}] + \sum_\gamma \mathbf{1}_{G'_{X_\gamma}} \mathbb{E}[T_{2,\gamma}] - \frac{1}{2} \sum_{\gamma, \eta} \mathbf{1}_{G'_{X_\gamma \cup X_\eta}} \operatorname{Cov}(T_{1,\gamma}, T_{1,\eta}), \tag{14.3}
$$
where $\mathbb{E}$ integrates the no-hole Gaussian marginal and shared tree-tag probability law, and $\operatorname{Cov}(F, G) := \mathbb{E}[F G] - (\mathbb{E} F)(\mathbb{E} G)$ is the **bilinear** covariance (vanishing identically when $X_\gamma \cap X_\eta = \emptyset$).

**Outer profile removal and complex covariance $C/\beta$ scaling.** On the good sets, $|b| \le C_J r t' < \frac{1}{2} r_{\mathrm{out}}$ and $|\bar{a}| \le C_L r^C t$, so $\chi_{\mathrm{out}} \neq 1$ on any fine argument $a_e = \bar{a}_e + g Z_e$ forces $|Z_e| \ge c_L(t/g) = c_L S_y$; removing $\chi_{\mathrm{out}}$ from the homogeneous polynomials $T_{1,\gamma}, T_{2,\gamma}$ leaves a signed error on the same indicators of anchored $C^k$ norm $\le g^{-C} p \, \mathrm{e}^{-c_L S_y^2 / (1 + r)^C} \ll p g^3$. Once $\chi_{\mathrm{out}}$ is removed, $T_{1,\gamma}$ and $T_{2,\gamma}$ are exact homogeneous real polynomials in $(a, b)$. Under the physical (or complex-band) fluctuation law $a - \bar{a} \sim \mathcal{N}(0, C/\beta)$ (equivalently $a = \bar{a} + g Z$ with $Z \sim \mathcal{N}(0, y C/\beta)$, $g^2 y/\beta = \beta^{-1}$), each unpaired fine argument evaluates $\bar{a}(V)$ ($\beta$-independent, vanishing at $V = 1$) while each of $j_{\mathrm{pair}}$ Wick pairings contracts two fine slots against $\beta^{-1} C(V)$. Consequently, a term of input power $\beta^{q_0}$ and field degree $\nu_0$ acquires after $j_{\mathrm{pair}}$ pairings the exact factored coupling power $\beta^r$ with $r = q_0 - j_{\mathrm{pair}}$, multiplying a $\beta$-independent real-analytic $V$-coefficient of valuation $\ge \nu_0 - 2 j_{\mathrm{pair}}$ whose deficit $(\nu_0 - 2 j_{\mathrm{pair}}) - 2 r = \nu_0 - 2 q_0 \ge 1$ is unchanged! Aligning overlapping pairs to a common convex lifted box of radius $C_J r$ (indicator-change attachments cost $\le C_L(1 + r + \Upsilon)^C |\beta|^r (t')^{\nu_0 - 2 j_{\mathrm{pair}}} \le p g$) and passing to one common axial gauge preserves the valuation $j_r := \max(2, 2r + 1)$ for $r \in \{0, 1, 2\}$ (since $r = 0$, degree $1$ vanishes by color invariance). Truncating Taylor series in the common axial logarithms above degree $n_r := 2 + 2r$ ($r \in \{-1, 0, 1, 2\}$) leaves remainders of valuation $\ge 3 + 2r$ (deficit $\ge 3$) bounded by $C_L(1 + r + \Upsilon)^C |\beta|^r (C_L r^C t')^{3 + 2r} \le p g^3$. At $r = -1$, $n_{-1} = 0$ retains only degree-$0$ constants of size $C_L(1 + r + \Upsilon)^C g^2$ (with **no $S_y$ factor**, since $V = 1$ carries zero factors of $t' = g S_y$).

### 3.2 Ideal Gaussian identity (14.4)–(14.9), non-double-counting of $a_2$, and tadpole vanishing for $d_{abc} \neq 0$

Subtract from the unprofiled low-order cumulants (14.3) the prescribed output terms
$$
\beta\Big((C_3 r'_3)(V) + (C_4 r'_4)(V)\Big) + (C_2 r'_2)(V) + \alpha \mathcal{A}'_{\mathrm{base}}(V), \tag{14.4}
$$
where $\alpha$ ($= u_{g,s}$) is the period-limit logarithmic kinetic shift of Theorem 9.1, truncating paths in (14.4) at native coarse length $C_L r$ (tails cost $C_L(1 + r + \Upsilon)^C g^{-C} \mathrm{e}^{-c_L r} \ll p g^3$) and Taylor degrees at $n_r = 2 + 2r$.

**Lemma 14.1 (Comparison of summed low-order coefficients).** *Form the short difference between the profile-removed cumulants (14.3) and the short terms of (14.4), omitting the hard indicators $\mathbf{1}_{G'_X}$. For each $r \in \{0, 1, 2\}$ and $2 \le n \le n_r = 2 + 2r$, extract the polarized degree-$n$ jet in ordinary coarse logarithmic links $B = \log V$ without its factor $\beta^r$. On any admitted $R$-torus, sum all translations, placements, and paths (reading relative displacements in the unique injective cover lifts anchored at the $n$-th argument). The resulting translation kernel $\Delta K_{r, n}(x_1, \dots, x_{n-1})$ satisfies*
$$
\sum_{x_1, \dots, x_{n-1}} (1 + |x|_1)^M \|\Delta K_{r, n}(x_1, \dots, x_{n-1})\| \le C_L(1 + r + \Upsilon)^C \mathrm{e}^{-c_L r} \tag{14.5}
$$
*for any fixed moment order $M \ge 0$ (after a fixed rate reduction).*

*Proof — Stage 1: Ideal finite-torus identity at fixed tree tag $\vartheta$ ((14.6)–(14.9)).* Let $\mathcal{S}(a, B) := \mathcal{A}_{\mathrm{block}}(\mathrm{e}^a \overline{V}(\mathrm{e}^B), B)$ be the unmasked, uncut blocking action (including $C_3 r_3, C_4 r_4$ and block-noise penalty) on active non-tree slice coordinates $a$, and define the ideal uncut affine energy
$$
E_{\mathrm{aff}}(a, B) := \frac{1}{2} \big\|L_{\mathrm{id}}(B) a + f_{\mathrm{id}}(B)\big\|^2. \tag{14.6}
$$
At $B = 0$, $A_{\mathrm{id}}(0) := L_{\mathrm{id}}(0)^* L_{\mathrm{id}}(0) = K|_{\text{slice}} + \kappa Q_r^* Q_r|_{\text{slice}} = \partial_a^2 \mathcal{S}(0, 0) \ge c_L I > 0$ uniformly in $\vartheta$ and $R$, while $(f_{\mathrm{id}})_1(B) = -L_{\mathrm{id}}(0) a_{\mathrm{lin}}(B)$ with $a_{\mathrm{lin}}(B) = (A_{\mathrm{tr}} - T_{\mathrm{cp}})B$, and $\mathcal{S}_2(a_{\mathrm{lin}}(B), B) = [\mathcal{A}'_{\mathrm{base}}(\mathrm{e}^B)]_2$ by Theorem 8.1. Thus
$$
\mathcal{S}_2(a, B) - [\mathcal{A}'_{\mathrm{base}}]_2(B) = (E_{\mathrm{aff}})_2(a, B) = \frac{1}{2}\big(a - a_{\mathrm{lin}}(B)\big)^t A_{\mathrm{id}}(0)\big(a - a_{\mathrm{lin}}(B)\big), \tag{14.7}
$$
so $R_{\mathrm{int}} := \mathcal{S} - \mathcal{A}'_{\mathrm{base}} - E_{\mathrm{aff}}$ begins at total degree $3$. Completing the square in $E_{\mathrm{aff}}(a, B)$ defines $C_{\mathrm{id}}(B) := (L_{\mathrm{id}}(B)^* L_{\mathrm{id}}(B))^{-1}$, $\bar{a}_{\mathrm{id}}(B) := -C_{\mathrm{id}}(B) L_{\mathrm{id}}(B)^* f_{\mathrm{id}}(B) = a_{\mathrm{lin}}(B) + \nu_2(B) + O(B^3)$, $E_{\mathrm{res}}(B) := \frac{1}{2}\|L_{\mathrm{id}}(B)\bar{a}_{\mathrm{id}}(B) + f_{\mathrm{id}}(B)\|^2 = (E_{\mathrm{res}})_4(B) + O(B^5)$, and $\Gamma_{\mathrm{id}}(B) := \frac{1}{2}\log\det(C_{\mathrm{id}}(0) C_{\mathrm{id}}(B)^{-1}) = (\Gamma_{\mathrm{id}})_2(B) + O(B^3)$. Let $\mathcal{M}_\ell$ be the unmasked input loop $C_2 r_2$ and $\mathcal{J}_H(a) := \sum_{e \notin \mathrm{tree}} \log(j_H(a_e)/j_H(0))$ the slice Haar chart logarithm. For $c := a_{\mathrm{lin}}(b) + Z$ with $Z \sim \mathcal{N}(0, C_{\mathrm{id}}(0))$, set
$$
\varphi_{1,\vartheta}(Z, b) := (R_{\mathrm{int}})_3(c, b), \qquad \varphi_{2,\vartheta}(Z, b) := (R_{\mathrm{int}})_4(c, b) + \partial_a (R_{\mathrm{int}})_3(c, b)[\nu_2(b)] + (\mathcal{M}_\ell - \mathcal{J}_H)_2(c, b) + (E_{\mathrm{res}})_4(b) + (\Gamma_{\mathrm{id}})_2(b),
$$
$$
m_\vartheta(b) := \mathbb{E}_{C_{\mathrm{id}}(0)}[\varphi_{1,\vartheta}], \qquad d_\vartheta(b) := \mathbb{E}_{C_{\mathrm{id}}(0)}[\varphi_{2,\vartheta}] - \frac{1}{2} \operatorname{Var}_{C_{\mathrm{id}}(0)}(\varphi_{1,\vartheta}) + \left.\partial_\xi\right|_{\xi=0} \mathbb{E}_{C_{\mathrm{id}}(\xi b)}\big[(R_{\mathrm{int}})_3(c, b)\big] \tag{14.8}
$$
(where $\partial_\xi$ varies only the covariance of $Z$ inside $c = a_{\mathrm{lin}}(b) + Z$). Writing $p_i := \mathcal{S}_i - [\mathcal{A}'_{\mathrm{base}}]_i$ ($i \ge 3$), we prove the exact identity
$$
m_\vartheta(b) = p_3\big(a_{\mathrm{lin}}(b), b\big), \qquad d_\vartheta(b) = \mathbb{E}_{C_{\mathrm{id}}(0)}\!\Big[p_4(c, b) + (\mathcal{M}_\ell - \mathcal{J}_H)_2(c, b)\Big] - \frac{1}{2} \operatorname{Var}_{C_{\mathrm{id}}(0)}\!\big(p_3(c, b)\big). \tag{14.9}
$$
Indeed, introduce formal parameter $s$ ($B = s b$, $a = s u$, $\beta = s^{-2}$) and evaluate through order $s^2$ the formal cumulant generating function
$$
\mathcal{F}(s; b) := -\log \mathbb{E}_{u \sim \mathcal{N}(a_{\mathrm{lin}}(b), C_{\mathrm{id}}(0))}\!\left[\exp\!\left(-s^{-2} \sum_{i \ge 3} p_i(s u, s b) - (\mathcal{M}_\ell - \mathcal{J}_H)(s u, s b)\right)\right].
$$
1. *Flat-Gaussian expansion:* Put $u = c = a_{\mathrm{lin}}(b) + Z$. At order $s^1$ we obtain $\mathbb{E}_{C_{\mathrm{id}}(0)}[p_3(c, b)]$; odd $Z$-moments vanish, while the $Z^2$ tadpole contraction $\frac{1}{2}\mathbb{E}_{C_{\mathrm{id}}(0)}[\partial_a^2 p_3(a_{\mathrm{lin}}(b), b)[Z, Z]]$ vanishes identically by simple-algebra invariance proved below, leaving $p_3(a_{\mathrm{lin}}(b), b)$. Order $s^2$ is the right-hand side of $d_\vartheta(b)$ in (14.9).
2. *Field-dependent square completion:* Add and subtract $s^{-2} E_{\mathrm{aff}}(s u, s b) - (E_{\mathrm{aff}})_2(u, b)$ in the exponent. Combining $(E_{\mathrm{aff}})_2(u, b) + [s^{-2} E_{\mathrm{aff}}(su, sb) - (E_{\mathrm{aff}})_2(u, b)] = s^{-2} E_{\mathrm{aff}}(su, sb)$ shifts the Gaussian law (analytically for small complex $s$ by $A_{\mathrm{id}}(0) \ge c_L I$) to $u \sim \mathcal{N}(s^{-1}\bar{a}_{\mathrm{id}}(sb), C_{\mathrm{id}}(sb))$ with negative-log prefactor $s^{-2} E_{\mathrm{res}}(sb) + \Gamma_{\mathrm{id}}(sb) = s^2((E_{\mathrm{res}})_4(b) + (\Gamma_{\mathrm{id}})_2(b)) + O(s^3)$, while turning $\sum_{i \ge 3} p_i$ into $R_{\mathrm{int}}$. Substituting $u = a_{\mathrm{lin}}(b) + s \nu_2(b) + O(s^2) + Z$ ($Z \sim \mathcal{N}(0, C_{\mathrm{id}}(sb))$) produces $s m_\vartheta(b) + s^2 d_\vartheta(b)$ as defined in (14.8), proving (14.9).

**Proof that the tadpole vanishes even when $d_{abc} \neq 0$ (e.g. $\mathfrak{su}(3)$).** At any fixed tree tag $\vartheta$, the flat Gram matrix $A_{\mathrm{id}}(0)$ and its inverse $C_0 := C_{\mathrm{id}}(0) = C_0^{\mathrm{geom}} \otimes I_{\mathfrak{g}}$ act diagonally as $\delta_{ab}$ on an $\langle \cdot, \cdot \rangle$-orthonormal basis $\{e_a\}_{a=1}^{\dim\mathfrak{g}}$ of $\mathfrak{g}$, summing over **all $\dim\mathfrak{g}$ color fluctuation directions** at each active link. For fixed $\vartheta$, $\mathbb{E}_{Z \sim \mathcal{N}(0, C_0)}[\partial_a^2 p_3(a_{\mathrm{lin}}(b), b)[Z, Z]]$ (and similarly, in the mixed cumulant of `cumulants.md`, the purely fluctuating vector $\ell_e(X) := \mathbb{E}_{Z \sim \mathcal{N}(0, C_0)}[\partial_{a_e} (R_{\mathrm{int}})_3(Z, 0)[X]]$ on $\mathfrak{g}$) is an $\operatorname{Ad}(G_0)$-invariant linear form on $\mathfrak{g}$ (or $\mathfrak{g}^{|E'|}$), which vanishes because $\mathfrak{g}$ is simple ($Z(\mathfrak{g}) = \{0\}$). Explicitly, even when $(\mathfrak{g}^{\otimes 3})^G$ contains a nonzero symmetric cubic tensor $d_{abc} := \frac{\mathrm{i}}{2 d_{\mathrm{rep}}} \operatorname{tr}(\{e_a, e_b\} e_c)$ (as in $\mathfrak{su}(3)$) and even if $\rho = \bigoplus_s \rho_s$ is reducible on $\mathbb{C}^{d_{\mathrm{rep}}} = \bigoplus_s V_s$, contracting two color legs with $\delta^{bc}$ gives
$$
\sum_{b=1}^{\dim\mathfrak{g}} d_{abb} = \frac{\mathrm{i}}{d_{\mathrm{rep}}} \sum_s \operatorname{tr}_{V_s}\!\left(\rho_s(e_a) \sum_{b=1}^{\dim\mathfrak{g}} \rho_s(e_b)^2\right) = -\frac{\mathrm{i}}{d_{\mathrm{rep}}} \sum_s c_s \operatorname{tr}_{V_s}\!\big(\rho_s(e_a)\big) = 0,
$$
because on each $\mathfrak{g}$-irreducible summand $V_s$ Schur's lemma gives $\sum_{b=1}^{\dim\mathfrak{g}} \rho_s(e_b)^2 = -c_s I_{V_s}$, while simplicity $[\mathfrak{g}, \mathfrak{g}] = \mathfrak{g}$ forces every $e_a \in [\mathfrak{g}, \mathfrak{g}]$ to be a sum of commutators and hence traceless on every $V_s$ individually.

**Exact match with stationary quartic, loop row, and non-double-counting of $a_2$.** Write $p_3(a_{\mathrm{lin}}(b) + Z, b) = p_3(a_{\mathrm{lin}}, b) + \lambda(b)^t Z + \frac{1}{2} T_2(b) : Z Z + \frac{1}{6} T_3 : Z Z Z$, where $\lambda(b) = \partial_a \mathcal{S}_3(a_{\mathrm{lin}}(b), b)$, $T_2(b)$, $T_3$ have $b$-degrees $2, 1, 0$. The true second-order stationary fine shift solving $\partial_a \mathcal{S}(a_{\mathrm{lin}}(B) + a_2(B) + O(B^3), B) = 0$ is $a_2(B) = -C_0 \partial_a \mathcal{S}_3(a_{\mathrm{lin}}(B), B) = -C_0 \lambda(B)$, whereas the affine-square center $\bar{a}_{\mathrm{id}} = a_{\mathrm{lin}} + \nu_2 + \cdots$ has $\nu_2(B) = -C_0 \partial_a (E_{\mathrm{aff}})_3(a_{\mathrm{lin}}(B), B) =: -C_0 \lambda_{\mathrm{aff}}(B)$.
- *No double-counting of $a_2$:* Writing $\lambda_{\mathrm{int}} := \partial_a(R_{\mathrm{int}})_3(a_{\mathrm{lin}}, b) = \lambda - \lambda_{\mathrm{aff}}$, in (14.8) the $b$-degree-$4$ terms $(E_{\mathrm{res}})_4 = (E_{\mathrm{aff}})_4 - \frac{1}{2}\lambda_{\mathrm{aff}}^t C_0 \lambda_{\mathrm{aff}}$, $(R_{\mathrm{int}})_4 = p_4 - (E_{\mathrm{aff}})_4$, $\partial_a(R_{\mathrm{int}})_3[\nu_2] = -\lambda_{\mathrm{int}}^t C_0 \lambda_{\mathrm{aff}}$, and $-\frac{1}{2}\operatorname{Var}(\lambda_{\mathrm{int}}^t Z) = -\frac{1}{2}\lambda_{\mathrm{int}}^t C_0 \lambda_{\mathrm{int}}$ sum to $p_4(a_{\mathrm{lin}}(b), b) - \frac{1}{2}\lambda(b)^t C_0 \lambda(b) = [(\mathcal{S} - \mathcal{A}'_{\mathrm{base}})(a_{\mathrm{stat}}(b), b)]_4$. Likewise, for an external linear-plus-quadratic functional $W = W_1 + W_2$ (`cumulants.md` §2), Gaussian integration by parts and tadpole vanishing give $-\operatorname{Cov}(W_1(c, b), (R_{\mathrm{int}})_3(c, b)) = -(\partial_a W_1) C_0 \partial_a(R_{\mathrm{int}})_3(a_{\mathrm{lin}}(b), b) = (\partial_a W_1)(a_2(b) - \nu_2(b))$, which adds to $(\partial_a W_1)\nu_2(b)$ from $\mathbb{E}[W_1(\bar{a}_{\mathrm{id}}, b)]$ to produce $(\partial_a W_1)a_2(b)$ **once**.
- *One-loop $b$-degree-$2$ match and tree-tag independence:* In (14.9), the $b$-degree-$2$ part of $d_\vartheta(b)$ is
  $$
  (\mathcal{M}_\ell - \mathcal{J}_H)_2(a_{\mathrm{lin}}, b) + \frac{1}{2}\operatorname{Tr}\!\big(C_0 \partial_a^2 p_4(a_{\mathrm{lin}}, b)\big) - \frac{1}{4}\operatorname{Tr}\!\big[C_0 T_2(b) C_0 T_2(b)\big] - \frac{1}{2}\sum_{i,j,k,l} \lambda_i (C_0)_{ij} (T_3)_{jkl} (C_0)_{kl}
  $$
  ($2$ cross-pairings in $\operatorname{Var}(\frac{1}{2} T_2 : ZZ)$ give $-\frac{1}{2}\cdot\frac{1}{4}\cdot 2 = -\frac{1}{4}$; $2$ factor orders times $3$ leg choices in $\operatorname{Cov}(\lambda^t Z, \frac{1}{6} T_3 : ZZZ)$ give $-\frac{1}{2}\cdot 2 \cdot \frac{3}{6} = -\frac{1}{2}$). Because the stationary slice Hessian through $O(b^2)$ is $C_0^{-1} + T_2(b) + \partial_a^2 p_4(a_{\mathrm{lin}}, b) - \sum_k (T_3)_{\cdot\cdot k} (C_0 \lambda)_k$, expanding $\frac{1}{2}\operatorname{Tr}\log\partial_a^2 \mathcal{S}(a_{\mathrm{stat}}(b), b) - \frac{1}{2}\operatorname{Tr}\log C_0^{-1}$ reproduces those exact three trace terms! By Theorem 9.1 and Haar-measure invariance across tree slices (Hessian congruence under a root-fixed slice change cancels the change in $\mathcal{J}_H$), both $m_\vartheta(b)$ and all nonconstant $b$-terms of $d_\vartheta(b)$ are **strictly independent of $\vartheta$** on every admitted torus; in particular $\operatorname{Var}_\vartheta(m_\vartheta(b)) = 0$.

### 3.3 Coefficient and one-tag norms (14.10)–(14.16), window comparison, and Fourier mesh recovery

*Proof — Stage 2: Windowed vs global coefficients and single-tag variation ((14.10)–(14.14)).* Embed active tree-slice tensors by zero on tree coordinates (using identity completion $I - P$ for Gram matrices and inverses). Assign each index to its projected coarse initial site, let $\operatorname{span}(\mathbf{i})$ be the minimal nearest-neighbor tree length on $\Lambda_{\mathrm{c}}$ connecting $\mathbf{i} = (i_1, \dots, i_s)$, and let $\delta_v \mathcal{T}$ be the difference of $\mathcal{T}$ under changing the block tree tag at coarse site $v$. Define
$$
\|\mathcal{T}\|_{\mathrm{coef}, c} := \max_{1 \le j \le s} \sup_{i_j} \sum_{\mathbf{i} : i_j\text{ fixed}} \mathrm{e}^{c \operatorname{span}(\mathbf{i})} |\mathcal{T}(\mathbf{i})|, \qquad \|\mathcal{T}\|_{\mathrm{tag}, c} := \sup_v \sum_{\mathbf{i}} \mathrm{e}^{c \operatorname{span}(\mathbf{i}, v)} |\delta_v \mathcal{T}(\mathbf{i})| \tag{14.10}
$$
(for a scalar $s = 0$, $\|\mathcal{T}\|_{\mathrm{coef}, c} := |\mathcal{T}|/n_{\mathrm{c}}$ per output cell, whereas $\|\mathcal{T}\|_{\mathrm{tag}, c} := \sup_v |\delta_v \mathcal{T}|$ **without** $1/n_{\mathrm{c}}$). Put
$$
P_{\mathrm{loc}} := C_L(1 + r + \Upsilon)^C, \qquad \varepsilon_{\mathrm{loc}} := C_L(1 + r + \Upsilon)^C \mathrm{e}^{-c_L r}, \tag{14.11}
$$
and write $\mathcal{T} = O_{\mathrm{loc}}(x)$ when both norms in (14.10) are $\le x$ at a common rate $c = c_L > 0$. Summing from leaves inward along a spanning tree of shared indices shows that any fixed connected contraction of $O_{\mathrm{loc}}(P_{\mathrm{loc}})$ tensors (evaluated on $\|b\|_\infty \le 1$) lies in $O_{\mathrm{loc}}(P_{\mathrm{loc}})$, and lies in $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$ whenever at least one factor lies in $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$ (for $\delta_v$, telescope the product and root at the varied factor so decay to $v$ avoids any $n_{\mathrm{c}}$ volume factor).

Cutting paths at length $\ge c_L r$ gives $A_{\mathrm{id}}(B) - A_{\mathrm{cut}}(B) = O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$. On any principal set $O$ (including $\Lambda_{\mathrm{c}}$ and the midpoint windows $O_i$ of radius $r/20$), uniform spectral gap $\ge c_L > 0$ gives $\|(A(0)|_O + u I)^{-1}_{i i'}\| \le C_L(1 + u)^{-1} \mathrm{e}^{-c_L d_L(i, i')}$ ($u \ge 0$), and differentiating the resolvent gives for positive $B$-Taylor orders (and order-$0$ tag differences via $R^{(1)} - R^{(2)} = R^{(1)}(A^{(2)} - A^{(1)})R^{(2)}$)
$$
O_{\mathrm{loc}}\!\big(P_{\mathrm{loc}} (1 + u)^{-2}\big), \tag{14.12}
$$
with $(A_{\mathrm{id}}(B) + u I)^{-1} - R_{\mathrm{full}}(u) = O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}}(1 + u)^{-2})$ for $R_{\mathrm{full}}(u) = (A_{\mathrm{cut}}(B) + u I)^{-1}$. For the principal-window inverse $(\widetilde{R}_u)_{j i} = \mathbf{1}_{j \in O_i}[(A_{\mathrm{cut}}|_{O_i} + u I)^{-1}]_{j i}$, the residual $E_u = (A_{\mathrm{cut}} + u I)\widetilde{R}_u - I$ vanishes for $j \in O_i$, while every nonzero entry $(E_u)_{j i} = \sum_{i' \in O_i} (A_{\mathrm{cut}})_{j i'} (\widetilde{R}_u)_{i' i}$ ($j \notin O_i$) spans $d_L(j, i) \ge r/25$; reserving half of $\mathrm{e}^{-c_L \operatorname{span}}$ extracts $\mathrm{e}^{-c_L' r}$, yielding $E_u = O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}}(1 + u)^{-1})$ and $\widetilde{R}_u - R_{\mathrm{full}}(u) = R_{\mathrm{full}}(u) E_u = O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}}(1 + u)^{-2})$. Setting $u = 0$ shows that the localized window covariance $C(B) = \frac{1}{2}(\widetilde{R}_0 + \widetilde{R}_0^*)$ and window mean $\bar{a}(B) = -\widetilde{R}_0^* j_{\mathrm{cut}}(B)$ differ from $C_{\mathrm{id}}(B), \bar{a}_{\mathrm{id}}(B)$ by $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$, and integrating $u \in [0, \infty)$ against $(1 + u)^{-2}$ shows that the paired local window log determinants differ from $\Gamma_{\mathrm{id}}(B)$ by $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$ at all positive $B$-orders, while the cut residual square differs from $E_{\mathrm{res}}(B)$ by $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$. Finally, for each short gauge-invariant germ $F(x) = F(G_{\mathrm{ax}}(x))$ ($x = (a, B)$), the chain rule gives $F_3(G_{\mathrm{ax}, 1}(x)) = F_3(x)$ and $F_4(G_{\mathrm{ax}, 1}(x)) + \partial F_3(G_{\mathrm{ax}, 1}(x))[G_{\mathrm{ax}, 2}(x)] = F_4(x)$, while any omitted grade-$3$ quadratic cut mismatch $F_2 = O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$ remains $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$ after composition with $G_{\mathrm{ax}}$ (paths of length $\le C_L'' r$ cost $\mathrm{e}^{c C_L'' r} \le \mathrm{e}^{c_L r / 2}$ for $c$ chosen small).

*Proof — Stage 3: Actual jet extraction, martingale tag variance, and discrete Fourier inversion ((14.13)–(14.16)).* Omit $\mathbf{1}_{G'_X}$ in the unprofiled sum (14.3) and substitute
$$
V = \mathrm{e}^{s b}, \qquad a = \bar{a}(s b) + s Z, \qquad \beta = s^{-2}, \qquad Z \sim \mathcal{N}\big(0, C(s b)\big). \tag{14.13}
$$
At degree $2$, the unscaled $T_2$ kernels match
$$
(\mathcal{M}_\ell - \mathcal{J}_H)_2 + (\Gamma_{\mathrm{id}})_2 \tag{14.14}
$$
up to $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$, while the classical short rows and cut residual square match $R_{\mathrm{int}} + E_{\mathrm{res}}$ through degree $4$ up to $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$ (including the quartic $\partial F_3(G_{\mathrm{ax}, 1})[G_{\mathrm{ax}, 2}]$ induced at $O(s^2)$ from $T_{1,\gamma}$). In the conditional variance at fixed $\vartheta$, disconnected Wick pairings cancel, so every surviving pairing is a connected contraction through $C(0)$ differing from its ideal counterpart in (14.8) by at least one $O_{\mathrm{loc}}(\varepsilon_{\mathrm{loc}})$ replacement. Thus the first two conditional $s$-coefficients $\widetilde{m}_\vartheta(b), \widetilde{d}_\vartheta(b)$ of (14.3) satisfy, for $\|b\|_\infty \le 1$,
$$
n_{\mathrm{c}}^{-1}\Big(|\widetilde{m}_\vartheta(b) - m_\vartheta(b)| + |\widetilde{d}_\vartheta(b) - d_\vartheta(b)|\Big) \le \varepsilon_{\mathrm{loc}}, \qquad \sup_v \big|\delta_v\big(\widetilde{m}_\vartheta(b) - m_\vartheta(b)\big)\big| \le \varepsilon_{\mathrm{loc}}. \tag{14.15}
$$
Averaging over the $n_{\mathrm{c}}$ independent block tree tags $\vartheta = (\vartheta_1, \dots, \vartheta_{n_{\mathrm{c}}})$ gives first $s$-coefficient $\mathbb{E}_\vartheta[\widetilde{m}_\vartheta(b)]$ and second $s$-coefficient
$$
\mathbb{E}_\vartheta[\widetilde{d}_\vartheta(b)] - \frac{1}{2} \operatorname{Var}_\vartheta\big(\widetilde{m}_\vartheta(b)\big). \tag{14.16}
$$
Because $m_\vartheta(b) = m(b)$ is tag-independent ($\delta_v m_\vartheta = 0$), exposing $\vartheta_1, \dots, \vartheta_{n_{\mathrm{c}}}$ sequentially defines a Doob martingale $M_j = \mathbb{E}_\vartheta[\widetilde{m}_\vartheta(b) \mid \vartheta_1, \dots, \vartheta_j]$ whose increments $\Delta_j = M_j - M_{j-1}$ satisfy $|\Delta_j| \le \sup_{v_j} |\delta_{v_j} \widetilde{m}_\vartheta(b)| \le \varepsilon_{\mathrm{loc}}$ pointwise by (14.15) Line 2. Pairwise $L^2$-orthogonality of martingale increments yields (also for complex $b$)
$$
\big|\operatorname{Var}_\vartheta\big(\widetilde{m}_\vartheta(b)\big)\big| \le \mathbb{E}_\vartheta\!\Big[\big|\widetilde{m}_\vartheta(b) - \mathbb{E}_\vartheta \widetilde{m}_\vartheta(b)\big|^2\Big] = \sum_{j=1}^{n_{\mathrm{c}}} \mathbb{E}_\vartheta\big[|\Delta_j|^2\big] \le n_{\mathrm{c}} \, \varepsilon_{\mathrm{loc}}^2,
$$
or $\varepsilon_{\mathrm{loc}}^2 \ll \varepsilon_{\mathrm{loc}}$ **per output cell**! Since $s$-order $n - 2r$ together with homogeneous $b$-degree $n$ uniquely determines $(r, n)$, testing per output cell against polarized coarse-mesh plane waves ($\sum_{q=1}^n p_q \equiv 0 \pmod{2\pi}$, $p_q \in \frac{2\pi}{R}\mathbb{Z}^4$) bounds every discrete Fourier multiplier by $\big|\widehat{\Delta K}_{r, n}(p_1, \dots, p_{n-1})\big| \le C_n(\varepsilon_{\mathrm{loc}} + C_L \Upsilon \mathrm{e}^{-c_L R})$. Exact discrete Fourier inversion
$$
\Delta K_{r, n}(x) = R^{-4(n-1)} \sum_{p \in (\frac{2\pi}{R}\mathbb{Z}/2\pi\mathbb{Z})^{4(n-1)}} \mathrm{e}^{\mathrm{i} \sum_{j=1}^{n-1} p_j \cdot x_j} \widehat{\Delta K}_{r, n}(p)
$$
averages $R^{4(n-1)}$ bounded summands without volume loss. Because $|x_j|_\infty \le R_{\mathrm{rel}} \le C_L r$ and $R > 2 R_{\mathrm{rel}}$ (with $R \ge C_{J,L,k} r$ absorbing $C_L \Upsilon \mathrm{e}^{-c_L R}$ into $\varepsilon_{\mathrm{loc}}$), cover and torus displacements coincide injectively, and summing over the $\le C_L(1 + r)^C$ relative placements proves (14.5). $\square$

---

## 4. Axial-gauge and Bianchi conversion to local curvature terms

### 4.1 Path sorting, path-swap chord bound $\|I - \operatorname{Ad} U\| \le 2\sqrt{d_{\mathrm{rep}}}\, r(U)$, and curvature analyticity (15.1)–(15.2)

We convert the short analytic difference terms $F_\gamma$ of Lemma 14.1 (at each $r \in \{0, 1, 2\}$, keeping their indicators $\mathbf{1}_{G'_{X_\gamma}}$; the $r = -1$ degree-$0$ constants of size $C_L(1 + r + \Upsilon)^C g^2$ — i.e., $C_L g^2(1 + b)^j$ with **no $S_y$ factor** — are moved directly to the scalar $v'$ with flag attachment $(1 - \mathbf{1}_{G'_X}) c_0$ of hit $C_L(1 + r + \Upsilon)^C g^2 = o(1)$) into local curvature remainders of size $\le p g^3$ plus forced flag attachments of hit $\le p g$. Each $F_\gamma$ is an analytic function of the axially gauged coarse logarithms $b_e = \log V^{\mathrm{ax}}_e$ on an injective lifted hull of radius $C_L r$, with valuation $\ge j_r := \max(2, 2r + 1)$ and Taylor cutoff $n_r = 2 + 2r$.

**Adjoint path-swap chord bound.** For any $U \in G \subset \mathrm{U}(d_{\mathrm{rep}})$ and $X \in \mathfrak{g}$, $|X| = d_{\mathrm{rep}}^{-1/2}\|X\|_{\mathrm{HS}}$ implies $\|X\|_{\mathrm{op}} \le \|X\|_{\mathrm{HS}} = \sqrt{d_{\mathrm{rep}}}\,|X|$. Writing $(I - \operatorname{Ad}(U))X = X - U X U^\dagger = (I - U)X + U X (I - U^\dagger)$ and using $\|A B\|_{\mathrm{HS}} \le \|A\|_{\mathrm{HS}}\|B\|_{\mathrm{op}}$ with $\|U\|_{\mathrm{op}} = 1$ and $\|I - U^\dagger\|_{\mathrm{HS}} = \|I - U\|_{\mathrm{HS}} = \sqrt{d_{\mathrm{rep}}}\, r(U)$ gives
$$
\big|(I - \operatorname{Ad}(U))X\big| = d_{\mathrm{rep}}^{-1/2}\big\|(I - U)X + U X (I - U^\dagger)\big\|_{\mathrm{HS}} \le 2\, r(U) \|X\|_{\mathrm{op}} \le 2\sqrt{d_{\mathrm{rep}}}\, r(U) |X|,
$$
and therefore
$$
\big\|I - \operatorname{Ad}(U)\big\|_{\mathrm{op}(\mathfrak{g})} \le 2\sqrt{d_{\mathrm{rep}}}\, r(U).
$$

**Circulation sorting and analytic curvature coordinates.** Any two lifted coarse paths $\pi_1, \pi_2$ of length $\le \ell \le C_L r$ sharing the same initial vertex $o_{\mathrm{ax}}$ and terminal vertex $z$ sort to the same canonical axis-ordered reduced path via $N \le C \ell^2 \le C_L r^2$ adjacent transpositions and opposite-step erasures within a $C\ell$-box. Each adjacent transposition inserts one elementary plaquette holonomy transported back along the common prefix (shifted by $\le 2$ plaquette edges to the minimal corner of a canonical positive plaquette $p = (w; \mu < \nu)$, where $V_{\mu\nu}(w) := V_\mu(w) V_\nu(w + e_\mu) V_\mu(w + e_\nu)^{-1} V_\nu(w)^{-1}$), expressing $W(\pi_1) W(\pi_2)^{-1}$ — and in particular every axial link $V^{\mathrm{ax}}_{(z, z + e_\mu)} = W(\gamma_{o_{\mathrm{ax}}, z} \cdot (z, z + e_\mu)) W(\gamma_{o_{\mathrm{ax}}, z + e_\mu})^{-1}$ — as an exact product of $N \le C_L r^2$ factors $W(\delta_p) V_p^{\pm 1} W(\delta_p)^{-1}$ (so on good hulls, $r(W(\pi_1)W(\pi_2)^{-1}) \le C \ell^2 t'$ and $\|\operatorname{Ad}(W(\pi_1)) - \operatorname{Ad}(W(\pi_2))\|_{\mathrm{op}(\mathfrak{g})} \le 2\sqrt{d_{\mathrm{rep}}}\, C \ell^2 t'$). For a positive plaquette $p$ and path $\delta_p$ from color base $o_{\mathrm{ax}}$ to the initial corner of $p$, define
$$
\mathcal{K}(p, \delta_p) := \operatorname{Ad}\!\big(W(\delta_p)\big) k(V_p) \in \mathfrak{g}. \tag{15.1}
$$
Since $X \mapsto k(\mathrm{e}^X) = X + O(|X|^3)$ has differential $I_{\mathfrak{g}}$ at $0$, it possesses on a fixed group-dependent ball $|Y| < \rho_G$ an analytic inverse $x_{\mathrm{inv}}(Y) = Y + O(|Y|^3)$, defining $k^{-1}(Y) := \exp(x_{\mathrm{inv}}(Y)) \in G$ with $k^{-1}(\operatorname{Ad}(g) Y) = g k^{-1}(Y) g^{-1}$ and $k^{-1}(-Y) = k^{-1}(Y)^{-1}$. Thus $W(\delta_p) V_p^{\pm 1} W(\delta_p)^{-1} = k^{-1}\big(\pm \mathcal{K}(p, \delta_p)\big)$ exactly on the good set! Treating $\{\mathcal{K}(p, \delta_p)\}$ as formal variables on $|\mathcal{K}| \le c_L(1 + r)^{-C}$ keeps the product of $\le C_L r^2$ factors inside the analytic link-log domain (11.8); Cauchy's estimate bounds the Taylor coefficients by $C_L(1 + r + \Upsilon)^C$, and substituting the actual curvatures (which satisfy $|\partial^\alpha \mathcal{K}(p, \delta_p)| \le C_L(1 + r)^C t'$ on the good box) bounds every curvature-Taylor remainder above degree $n_r = 2 + 2r$ (e.g. degree $\ge 5$ at $r = 1$) by
$$
C_L(1 + r + \Upsilon)^C |\beta|^r \big(C_L(1 + r)^C t'\big)^{n_r + 1} \le p \, g^3, \tag{15.2}
$$
with raw link-log valuation $\ge n_r + 1$.

### 4.2 Inductive degree elimination: Laurent exterior lift (15.3) and non-abelian Bianchi cube identity (15.4)–(15.5)

Proceed inductively in curvature degree $n = j_r, \dots, n_r$.
1. **Polarize first, then re-root at the last plaquette and canonicalize paths:** At each monomial's current color base $o$ under its current indicator, symmetrize its $n$ transported curvature slots with weight $1/n!$ (polarization **must** precede re-rooting, because permuting arguments after rooting at the $n$-th plaquette would shift the root and indicator). Next, translate the root to the site $x$ of the $n$-th plaquette, transporting all $n$ factors simultaneously from $o$ to $x$ by global color invariance. On an enlarged good hull, replace each path $\tilde{\delta}_i$ from $x$ to $p_i$ by the canonical shortest path $\delta^{\mathrm{can}}_{x, p_i}$; because $W(\tilde{\delta}_i) W(\delta^{\mathrm{can}}_{x, p_i})^{-1} = \prod_{m=1}^{N_i} k^{-1}(\pm \mathcal{K}(q_m, \eta_m)) = I + O(\mathcal{K})$, the change $\big(\operatorname{Ad}(W(\tilde{\delta}_i) W(\delta^{\mathrm{can}}_{x, p_i})^{-1}) - I\big)\mathcal{K}(p_i, \delta^{\mathrm{can}}_{x, p_i})$ has curvature degree $\ge 2$, pushing the monomial discrepancy exclusively to curvature degrees $\ge n + 1$ (truncating degrees $> n_r$ into (15.2)). Align all degree-$n$ indicators rooted at $x$ to a single box $\mathbf{1}_{G'_{\square_x}}$ of radius $C_L r$, attaching $(\mathbf{1}_{G'_{\mathrm{old}}} - \mathbf{1}_{G'_{\square_x}}) F$ to flags at hit cost $\le C_L(1 + r + \Upsilon)^C |\beta|^r (t')^n \le p g$.
2. **Finite Laurent tensor and exterior lift:** Summing all degree-$n$ canonical curvature coefficients under $\mathbf{1}_{G'_{\square_x}}$ defines the $S_n$-symmetric, $G$- and $H$-invariant Laurent polynomial on $n$ dual two-form arguments
   $$
   \mathcal{T}(z_1, \dots, z_n) = \sum_{a = (a_1, \dots, a_{n-1}, 0)} \mathcal{T}_a \prod_{i=1}^{n-1} z_i^{a_i}, \qquad z_n := \prod_{i=1}^{n-1} z_i^{-1}. \tag{15.3}
   $$
   Let $i_j$ contract the $j$-th dual exterior argument with $q_j = z_j - 1$ ($1 \le j \le n$, transpose of $d'_1$). Since $\mathcal{K}(p, \delta^{\mathrm{can}})(\mathrm{e}^B) = (d'_1 B)_p + O(B^2)$ and all higher remainders have raw $B$-valuation $> n$ (or $> n_r$), $(\prod_{j=1}^n i_j)\mathcal{T}$ is the remaining raw degree-$n$ potential translation kernel, bounded in $\ell^1$ Laurent norm by $C_L(1 + r)^C \varepsilon_{\mathrm{loc}}$ by Lemma 14.1 (after subtracting raw degree-$n$ jets of $\mathcal{T}_0^{(m)}$ separated at $m < n$). Closure $i_j\big((\prod_m i_m)\mathcal{T}\big) = 0$ holds by $i_j^2 = 0$; at $n = 2$ ($r = 0$), $(i_1 i_2 \mathcal{T})(p) = O(|p|^2)$ vanishes to order $2$ at $z_1 = 1$. The polynomial-range simultaneous Laurent lift (§8.5.1) constructs a symmetric, $G$- and $H$-invariant two-form Laurent polynomial $\mathcal{T}_0$ of range $O_L(r)$ with $\|\mathcal{T}_0\|_{\mathrm{coef}} \le C_L(1 + r)^C \varepsilon_{\mathrm{loc}}$ and $(\prod_{j=1}^n i_j)(\mathcal{T} - \mathcal{T}_0) = 0$ (whose realization under $\mathbf{1}_{G'_{\square_x}}$ has regular norm $\le C_L(1 + r)^C |\beta|^r (t')^n \varepsilon_{\mathrm{loc}} \ll p g^3$), together with a finite-range null decomposition on the cover
   $$
   \mathcal{T} - \mathcal{T}_0 = \sum_{j=1}^n i_j \mathcal{T}_j,
   $$
   where $\mathcal{T}_j$ has range $O_L(r)$, $\|\mathcal{T}_j\|_{\mathrm{coef}} \le C_L(1 + r + \Upsilon)^C$, exterior degree $3$ in slot $j$, and exterior degree $2$ in slots $\neq j$. (At $n = 2$, the constant null obstruction $(\mathcal{T} - \mathcal{T}_0)(1)_{ij, kl}$ satisfies $\sum_{i, k} v_i v_k B(1)_{ij, kl} = 0$, making it totally antisymmetric $\propto \varepsilon_{ijkl}\delta_{ab}$; invariance under an $H$-reflection of determinant $-1$ forces $(\mathcal{T} - \mathcal{T}_0)(1) = 0$.)
3. **Bianchi degree increase (including the $j = n$ root shift) and exact cube identity:** In $i_j \mathcal{T}_j$, a factor $z_{j, \nu} - 1$ for $j < n$ takes the difference of slot $j$ at $x + a_j + e_\nu$ and $x + a_j$ at fixed root $x$; routing the shifted transport through $x + a_j$ followed by edge $(x + a_j, x + a_j + e_\nu)$ (up to curvature degree $\ge n + 1$) produces $\operatorname{Ad}(V_\nu(z)) k_{\rho\sigma}(z + e_\nu) - k_{\rho\sigma}(z)$ at $z = x + a_j$. For $j = n$, $z_{n, \nu} = \prod_{i < n} z_{i, \nu}^{-1}$ places slots $i < n$ at $x + a_i - e_\nu$ and slot $n$ at $x$ under $\mathbf{1}_{G'_{\square_x}}$; re-indexing the root to $y := x - e_\nu$ puts slots $i < n$ at $y + a_i$ (matching the $-1$ term at $y$!) and slot $n$ at $y + e_\nu$ under $\mathbf{1}_{G'_{\square_{y + e_\nu}}}$. Aligning $\mathbf{1}_{G'_{\square_{y + e_\nu}}}$ and $\mathbf{1}_{G'_{\square_y}}$ to an enlarged box $\mathbf{1}_{G'_{\square^+_y}}$ (attachment hit $\le p g$) and transporting all factors of the shifted term from $y + e_\nu$ to $y$ reduces $j = n$ to the same local covariant forward difference at $z = y$. Aligning the three shifts $\nu \in \{1, 2, 3\}$ of a $3$-form slot (say in directions $1, 2, 3$; axis permutations and wedge signs give all $\binom{4}{3} = 4$ triples) yields in slot $j$ at local base $z$ the alternating covariant divergence
   $$
   \mathcal{D}_{123}(z) := \Big(\operatorname{Ad}(V_1(z)) k_{23}(z + e_1) - k_{23}(z)\Big) - \Big(\operatorname{Ad}(V_2(z)) k_{13}(z + e_2) - k_{13}(z)\Big) + \Big(\operatorname{Ad}(V_3(z)) k_{12}(z + e_3) - k_{12}(z)\Big). \tag{15.4}
   $$
   To prove $\mathcal{D}_{123}(z)$ has curvature degree $\ge 2$, let $P_{abc} := V_a(z) V_b(z + e_a) V_c(z + e_a + e_b)$ be transport from $z$ to $z + e_1 + e_2 + e_3$ in axis order $(a b c)$. Factoring $P_{123} P_{321}^{-1}$ along the two Coxeter paths $(123) \to (213) \to (231) \to (321)$ and $(123) \to (132) \to (312) \to (321)$ yields the **exact non-abelian 3-cube identity**
   $$
   V_{12}(z) \Big(\operatorname{Ad}(V_2(z)) V_{13}(z + e_2)\Big) V_{23}(z) = \Big(\operatorname{Ad}(V_1(z)) V_{23}(z + e_1)\Big) V_{13}(z) \Big(\operatorname{Ad}(V_3(z)) V_{12}(z + e_3)\Big). \tag{15.5}
   $$
   Rewriting all six conjugated plaquettes via $W V_p W^{-1} = k^{-1}(\operatorname{Ad}(W) k_p) = \exp(\operatorname{Ad}(W) k_p + O(|k_p|^3))$ on the good box and taking $\log(\mathrm{RHS} \cdot \mathrm{LHS}^{-1}) = 0$ gives $0 = \mathcal{D}_{123}(z) + R_{\ge 2}(\{K_\alpha\}_{\alpha=1}^6)$, where $R_{\ge 2}$ is analytic on $|K_\alpha| < \rho'_G$ and begins at **degree $\ge 2$** in the six curvatures. Hence $\mathcal{D}_{123}(z) = -R_{\ge 2}$ raises slot $j$ to curvature degree $\ge 2$ and the whole monomial to curvature degree $\ge n + 1$. After $n = n_r$, every surviving regular remainder satisfies (15.2) ($\le p g^3$) or the profile/tail bounds, gathering into $E_{\mathrm{rem}}$ with
   $$
   \|E_{\mathrm{rem}}\|_{a_{\mathrm{out}}, r; k, t', P} \le \varepsilon_{\mathrm{step}} := \big(C_J/L + \epsilon_L(g)\big)\delta + C_L(1 + r + S + \Upsilon)^C \Big[g^3 + g^{-C}\big(\mathrm{e}^{-c_L r} + \mathrm{e}^{-c_L S^2/(1 + r)^C}\big)\Big]. \tag{15.6}
   $$

### 4.3 Constant extraction, clover affine-Hessian subtraction, and clipped base failed-test attachment bounds (15.7)–(15.10)

1. **Constant extraction:** Writing $-\mathbf{1}_{G'_{X_i}} F_i(V) = -\mathbf{1}_{G'_{X_i}}(F_i(V) - F_i(1)) - F_i(1) + (1 - \mathbf{1}_{G'_{X_i}})F_i(1)$ shifts $v \mapsto v - n_{\mathrm{c}}^{-1}\sum_i F_i(1)$, attaches $(1 - \mathbf{1}_{G'_{X_i}})F_i(1)$ (hit $\le C_L(1 + r)^C \varepsilon_{\mathrm{step}} = o(1)$) to failed output flags, and leaves $\widetilde{F}_i(1) = 0$ and $\partial \widetilde{F}_i(1) = 0$ (by color invariance).
2. **Clover removal of the affine-pair Hessian:** On a nonwrapping lift, an affine coarse log-link field $u_\mu(x) = c_\mu + \sum_{\nu=1}^4 h_{\mu\nu}(x_\nu - o_{i,\nu})$ has constant additive curl $(d'_1 u)_{\mu\nu} = h_{\nu\mu} - h_{\mu\nu}$. If $d'_1 u = 0$, then $h_{\mu\nu} = h_{\nu\mu}$ is symmetric, and on the discrete lattice $\mathbb{Z}^4$ the quadratic site potential
   $$
   \phi(x) := \sum_{\alpha=1}^4 \left(c_\alpha - \frac{1}{2} h_{\alpha\alpha}\right)(x_\alpha - o_{i,\alpha}) + \frac{1}{2} \sum_{\alpha, \beta=1}^4 h_{\alpha\beta}(x_\alpha - o_{i,\alpha})(x_\beta - o_{i,\beta})
   $$
   satisfies $\phi(x + e_\mu) - \phi(x) = u_\mu(x)$ **identically** (the $-\frac{1}{2} h_{\alpha\alpha}$ term cancels $(y_\mu + 1)^2 - y_\mu^2 - 2 y_\mu = 1$). Extending $\phi$ periodically outside $X_i$ and differentiating gauge invariance with $\partial\widetilde{F}_i(1) = 0$ shows $\partial^2 \widetilde{F}_i(1)[d'_0 \phi, v] = 0$, so the affine Hessian factors through constant curls as
   $$
   \partial^2 \widetilde{F}_i(1)[u_1, u_2] = \mathcal{B}_i(d'_1 u_1, d'_1 u_2), \qquad \sup_x \sum_{i : o_i = x} \mathrm{e}^{a_{\mathrm{out}} d_r(X_i)} |\mathcal{B}_i| \le C_J (t')^{-2} \varepsilon_{\mathrm{step}} \tag{15.7}
   $$
   (realizing any constant curl $F$ by $u_\nu^F(x) = \frac{1}{2}\sum_\mu F_{\mu\nu}(x_\mu - o_{i,\mu})$). Using the Mandula–Zweig–Govaerts four-plaquette clover $\mathcal{C}_{\mu\nu}(o) := \frac{1}{4}\sum_{\epsilon, \epsilon' \in \{\pm 1\}} \epsilon \epsilon' k(V_{\epsilon\mu, \epsilon'\nu}(o))$ (whose flat differential on every affine $u$ averages the four quadrant curls to $d'_1 u$, and whose $24$ incident plaquettes already satisfy $r(V_q) \le t'$ whenever $o_i \in X_i$ is unflagged), subtract
   $$
   \frac{1}{2} \mathcal{B}_i\big(\mathcal{C}(o_i), \mathcal{C}(o_i)\big) \tag{15.8}
   $$
   from each nonwrapping $\widetilde{F}_i$ (enlarging $X_i$ by the clover perimeter at $O(1)$ cover cost), annihilating its affine Hessian at regular-norm cost $\le C_J \varepsilon_{\mathrm{step}}$. Summing $\sum_{i : o_i = o} \mathcal{B}_i$ gives a symmetric $\operatorname{Ad}(G)$- and $H$-invariant bilinear form on $\Lambda^2 \mathbb{R}^4 \otimes \mathfrak{g}$: Schur's lemma on simple $\mathfrak{g}$ makes each plane block proportional to $\langle \cdot, \cdot \rangle$, axis reflections kill off-diagonal plane pairs $\{\mu, \nu\} \neq \{\rho, \sigma\}$ (including $\varepsilon_{\mu\nu\rho\sigma}$), and $S_4$ equates the six diagonal planes to a single scalar $\varepsilon_{\mathrm{kin}}$, aligning the subtracted clovers to
   $$
   \frac{1}{2} \varepsilon_{\mathrm{kin}} \sum_o \mathbf{1}_{G'_{X_o^{\mathrm{cl}}}} |\mathcal{C}(o)|^2, \qquad |\varepsilon_{\mathrm{kin}}| \le C_J (t')^{-2} \varepsilon_{\mathrm{step}}. \tag{15.9}
   $$
   Since $c'_d I + \ell'(0)^*\ell'(0) = I$ at zero momentum, the atom-by-atom clover responses of $\mathcal{A}'_{\mathrm{base}}$ sum at each root $o$ to $\frac{1}{2}|\mathcal{C}(o)|^2$, replacing (15.9) by $\varepsilon_{\mathrm{kin}} \mathcal{A}'_{\mathrm{base}}$ on atom indicators up to a normalized regular difference of norm $\le C'_J \varepsilon_{\mathrm{step}}$ and attachments of hit $\le C_L(1 + r)^C \varepsilon_{\mathrm{step}}$.
3. **Clipped base reset (15.10) and failed-test attachment bounds:** Set
   $$
   \beta' := \beta + \alpha + \varepsilon_{\mathrm{kin}}, \qquad |\alpha + \varepsilon_{\mathrm{kin}}| \le C_L + 1. \tag{15.10}
   $$
   Converting $(\alpha + \varepsilon_{\mathrm{kin}})\mathcal{A}'_{\mathrm{base}}|_{\text{atom good ind.}}$ into $(\alpha + \varepsilon_{\mathrm{kin}})\mathcal{A}'^{\, b_{\mathrm{c}}}_{\mathrm{base}, t'}$ produces two failed-test discrepancies, each vanishing unless an actual output flag in $\operatorname{Bad}(V)$ is met:
   - *Direct plaquette atom $q$ ($X_q =$ four vertices of $q$):* $\mathbf{1}_{G'_{X_q}} c'_d s(V_q) - s'_d(r(V_q)) = -(1 - \mathbf{1}_{G'_{X_q}}) s'_d(r(V_q))$. Below threshold ($r(V_q) \le t'$), $s'_d(r(V_q)) = \frac{1}{2} c'_d r(V_q)^2 \le \frac{1}{2} c'_d (t')^2$; above threshold ($r(V_q) > t'$), $s'_d(r(V_q)) = b_{\mathrm{c}} t' r(V_q) \le 2 b_{\mathrm{c}} t'$ by compactness $r(V_q) \le 2$. Thus the direct reset attachment per plaquette is bounded on **all** $V \in G^{|E'|}$ by $|\alpha + \varepsilon_{\mathrm{kin}}|(C_J t' + (t')^2) \le C_L t'$.
   - *Transported row-pair atom $\gamma$ at row $p$:* Enlarge $X_\gamma$ by one $r$-halo to include every plaquette tested by $m'_p(V) = \mathbf{1}\{r(V_q) \le t' \exp(d(p, q)/r_{\mathrm{sel}})\ \forall q\}$ (radius $O_J(1 + \log(2/t')) \ll r$). Then $\mathbf{1}_{G'_{X_\gamma}} \le m'_p(V)$, so the clipping discrepancy has factor $m'_p(V) - \mathbf{1}_{G'_{X_\gamma}} \ge 0$, evaluated only where $G'_{X_\gamma}$ fails **and** $m'_p(V) = 1$ holds. Because $r_{\mathrm{sel}}^{-1}$ is chosen before $L$ small relative to the native exponential decay rate of $\ell'$, the remaining path decay absorbs $\exp((d(p, q_1) + d(p, q_2))/r_{\mathrm{sel}})$ along arbitrarily long or winding paths, giving total hit weight $\le |\alpha + \varepsilon_{\mathrm{kin}}| C_J(1 + r)^C (t')^2 \le C_L(1 + r)^C (t')^2$.
   Both failed-test discrepancies have hit $\le C_L(1 + r)^C t' = o(1)$ and merge into the forced gas $K'$ (keeping $\|K'\|^{\mathrm{hit}}_{a_{\mathrm{in}}, r} \le \mathrm{e}^{-c_L S_y^2} < w'$). Finally, replacing $\beta$ by $\beta'$ on the output $C_3 r'_3, C_4 r'_4$ good-path terms leaves a normalized regular difference (valuation $\ge 3$, hence zero value and zero affine Hessian at $V = 1$) of norm $|\alpha + \varepsilon_{\mathrm{kin}}| C_J (t')^3 \le C_L(t')^3 < (\widehat{g}')^{11/5}$.

---

## 5. General compact simple group audit and cross-checks with $\mathrm{SU}(2)$/$\mathrm{SU}(3)$ consumers

### 5.1 Self-contained real-form Schur proofs for compact simple $\mathfrak{g}$ (no complexification or $d_{abc}=0$ assumption)

1. **Zero invariant linear forms:** Any $\operatorname{Ad}(G_0)$-invariant real linear functional $\ell : \mathfrak{g} \to \mathbb{R}$ equals $\langle v, \cdot \rangle$ for a unique $v \in \mathfrak{g}$ satisfying $\operatorname{Ad}(g) v = v$ for all $g \in G_0$, hence $[X, v] = 0$ for all $X \in \mathfrak{g}$; since $\mathfrak{g}$ is simple, $Z(\mathfrak{g}) = \{0\} \implies v = 0$.
2. **Scalar invariant bilinear forms (used in §14 loop trace and §15.1 kinetic shift $\varepsilon_{\mathrm{kin}}$):** Write any $\operatorname{Ad}(G_0)$-invariant real bilinear form on $\mathfrak{g}$ as $B(X, Y) = \langle j X, Y \rangle$ ($j \in \operatorname{End}_{\mathbb{R}}(\mathfrak{g})$). Orthogonality of $\operatorname{Ad}(g)$ gives $[j, \operatorname{ad}(Y)] = 0$, and skew-adjointness $\operatorname{ad}(Y)^* = -\operatorname{ad}(Y)$ gives $[j^*, \operatorname{ad}(Y)] = 0$, so both $j_+ = \frac{1}{2}(j + j^*)$ and $j_- = \frac{1}{2}(j - j^*)$ commute with $\operatorname{ad}(\mathfrak{g})$. Every eigenspace of the self-adjoint operator $j_+$ is an ideal of $\mathfrak{g}$, so simplicity forces $j_+ = \lambda I_{\mathfrak{g}}$ ($\lambda \in \mathbb{R}$). For the skew-adjoint part $j_-$, $[j_-, \operatorname{ad}(Y)] = 0$ for all $Y$ implies $\operatorname{ad}(j_- X)(Y) = -\operatorname{ad}(Y)(j_- X) = -j_-([Y, X]) = (j_- \operatorname{ad}(X))(Y)$, i.e. $\operatorname{ad}(j_- X) = j_- \operatorname{ad}(X)$. Because $j_-$ and $\operatorname{ad}(X)$ are **commuting skew-adjoint** operators, $(j_- \operatorname{ad}(X))^* = (-\operatorname{ad}(X))(-j_-) = j_- \operatorname{ad}(X)$ is self-adjoint, whereas $\operatorname{ad}(j_- X)$ is skew-adjoint; hence $\operatorname{ad}(j_- X) = 0 \implies j_- X \in Z(\mathfrak{g}) = \{0\}$, so $j_- = 0$ and $B(X, Y) = \lambda \langle X, Y \rangle$.
3. **Full retention of $d_{abc}$ and higher Casimirs:** All trilinear and quadrilinear $G$-invariant tensors in $(\mathfrak{g}^{\otimes 3})^G$ and $(\mathfrak{g}^{\otimes 4})^G$ — including both $f_{abc}$ and $d_{abc}$ in $\mathfrak{su}(3)$ (giving e.g. $\dim V_3 = 6$ and $76$ trilinear curvature invariants in `jets.md` §1) — are carried intact through $C_3 r_3, C_4 r_4$, the Laurent exterior lift (§8.5.1, where color indices are passive), and the non-abelian cube identity (15.5).
4. **Parameter continuity at fixed depth (§15.2):** Holding hard thresholds, sector/tree/fallback arrays, and compact held-$U$ protectors $\chi_{\mathrm{hold}, e}$ fixed across a closed positive coupling band at fixed finite period $R$, positive spectral gaps of $A, C_\Gamma$ and uniform guard slack on $\operatorname{supp} \chi_{\mathrm{int}, i}$ give dominated convergence in the $C^k$ regular and supremum forced output norms whenever inputs converge in their $a_{\mathrm{in}}$-norms.

### 5.2 Exact cross-check table against repository consumers (`n1/su3/proofs/` and `overlap_adjoint_20261205`)

| Repository consumer | Invoked results from §§13–15 | Adaptation / Additional verification in consumer |
| --- | --- | --- |
| `n1/su3/proofs/inherited.md` (§§1–3) & `overlap_occupied_inherited_dec24.md` | (13.4)–(13.13): (13.5) for $n^3 \ge L$ via $L^4 \mathrm{e}^{-c n} \le 15!/(c^{15} L)$; two-stage path (13.6)–(13.9), (13.10)–(13.12), and per-anchor bound (13.13) $C L^{-5} + C_L(1 + b)^C(t + S_y^{-2})$ for $d = 0$ scalars on $n^3 < L$. | Extends to $d$-slot fermion decorations (each open end costs $C L^{-3/2}$, contracted pair $b_L/h^2 \le L^{-5}$). For $d = 2$ open particle-hole slots on $n^3 < L$ (mod-6 neutrality rules out 4-creation/removal at $d=2$), transporting both color slots to $o$ makes $F'(0)[c] = 0$ (site gauge $(x-o)\cdot c$ vanishes at $o$), yielding $F(T y) - F(0) = O(L^{-2})$ and $L^4 \cdot L^{-3} \cdot L^{-2} = L^{-1}$; constant $F(0)$ contracts by $C\eta/L$ via $J(0) = \partial_\mu J(0) = 0$ and double-difference telescoping of $T_z - 1 - \sum_\mu z_\mu \nabla_\mu$. |
| `n1/su3/proofs/jets.md` (§§2–3) | Tree-to-centered gauge bridge (13.6) restoring $A_0 = A_{\mathrm{tr}} - d_0 \varphi$; fluctuation/nonlinear error bounds (13.7)–(13.10) giving $C'_j(1 + b_{s+1})^{C'_j}(t_{s+1} + S_{y_{s+1}}^{-1}(1 + |Z|)^{C'_j}) \le L^{-j-2}$ after delay; higher fine-difference row bounds $\|\nabla_f^i A_0\|_{\mathrm{row}} \le C_j L^{-1-i}$ ($i \le P = D - 2$); Mandula–Zweig–Govaerts clover right-inverses (§2). | Generalizes §2 Taylor cancellation to arbitrary weight-$w$ ordered covariant bosonic/gluino jets ($D = J_s$, $R = D + 1$), splitting polynomial lattice 1-forms of degree $i$ at identity into exact site gradients (annihilated up to $O(t_{s+1})$ delay errors by differentiating gauge invariance) plus radial curvature parts, proving $\|T_s G\| + |v_s(G)| \le C_j L^{-w}\|G\|$ and $\|P_w T_s G - L^{-w} H_w P_w G\| \le C_j L^{-w-1}\|G\|$. |
| `n1/su3/proofs/cumulants.md` (§§1–3) & `overlap_occupied_{mixed,generated}_dec24.md` | Pure-gauge match via (14.4), Lemma 14.1, and conversion (15.1)–(15.6) at $E = 0, z = 0$ with complex covariance $C/\beta$ factoring $\beta^r$; ordinary norm (14.10)–(14.12) with $\epsilon_b = C_L(1 + b)^C \mathrm{e}^{-c_L b}$; $r = -1$ degree-$0$ bound $C_L g^2(1 + b)^j$ **with no $S_y$ factor**; clipped base failed-test hit $C_L(1 + b)^j t'$ and cubic/quartic reset $C_L(t')^3$. | Adds occupied-fermion exponent $W = W_1 + W_2$: proves $\mathbb{E}(W_1 + W_2) - \beta\operatorname{Cov}(W_1, R_3) + \frac{1}{2}\operatorname{Cov}(W_1, W_1)$ produces $W_2(a_{\mathrm{lin}}, b_0) + (\partial_a W_1)a_2$ without double-counting $a_2 = -C_0 \partial_a S_3(a_{\mathrm{lin}}, B)$, verifies $\mathfrak{su}(3)$ octet tadpole vanishing via $\sum_{b=1}^8 d^{abb} = 0$, performs rootwise cancellation at each occupied root (at most $C_L(1 + b)^4$ overlapping tag windows for tree-tag covariance), and retains exterior-slot $r = -1$ degree-$0$ terms in $E'$ where $C_{L,h} g^2(1 + b)^j = o(w(x)/L)$ holds precisely because no $S_y$ power multiplies $g^2$. |
