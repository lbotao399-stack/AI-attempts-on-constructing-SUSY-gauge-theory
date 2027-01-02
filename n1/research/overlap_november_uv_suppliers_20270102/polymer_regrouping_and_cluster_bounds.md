# Exact polymer regrouping and tree-graph cluster bounds

Self-contained proofs of the exact polymer regrouping of one blocking step and its uniform connected cluster and exclusion-restoration bounds (Sections 11–12 of the November 2026 manuscript, cross-checked with `components.md` and `inherited.md`), using the group, tree-slice, window-covariance, and schedule conventions established in [`local_energy_and_window_gram.md`](local_energy_and_window_gram.md).

---

## 1. Exact partition regrouping, 500b-halo joining, and the four compulsory lists

### Exact flag-coverage decomposition (11.1), seed incidence, and $H_1$ likelihoods

In the incoming density on the fine torus $\Lambda_f$, the forced sum $\sum_{b_{\mathrm{adm}}} \prod_{\alpha \in b_{\mathrm{adm}}} K_\alpha$ runs over finite label lists $b_{\mathrm{adm}}$ whose **original** fine supports $X_\alpha \subseteq \Lambda_f$ are pairwise disjoint and whose recorded nonempty flag sets $D_\alpha \subseteq X_\alpha$ partition $\operatorname{Bad}(U) = \{x \in \Lambda_f : \exists p \ni x \text{ with } r(U_p) > t\}$.

### Lemma 1.1 (Local equivalence of incoming flag coverage)

For any finite family $b_K$ of forced labels $\alpha$ with pairwise disjoint original supports $\{X_\alpha\}_{\alpha \in b_K}$ and nonempty sets $D_\alpha \subseteq X_\alpha$, define
$$
q_x(U) := \mathbf{1}\{x \notin \operatorname{Bad}(U)\} = \mathbf{1}\bigl\{r(U_p) \le t \text{ for every fine plaquette } p \ni x\bigr\}. \tag{11.1}
$$
Then
$$
\bigsqcup_{\alpha \in b_K} D_\alpha = \operatorname{Bad}(U) \quad \Longleftrightarrow \quad \Bigl(\forall \alpha \in b_K,\ D_\alpha = \operatorname{Bad}(U) \cap X_\alpha\Bigr) \ \wedge \ \prod_{x \in \Lambda_f \setminus \bigcup_{\alpha \in b_K} X_\alpha} q_x(U) = 1.
$$

#### Proof

If $\bigsqcup_{\alpha \in b_K} D_\alpha = \operatorname{Bad}(U)$, then every $x \notin \bigcup_{\alpha \in b_K} X_\alpha$ lies outside $\bigcup_{\alpha \in b_K} D_\alpha = \operatorname{Bad}(U)$, giving $q_x(U) = 1$; for $\alpha \in b_K$, $D_\alpha \subseteq \operatorname{Bad}(U) \cap X_\alpha$, while any $x \in \operatorname{Bad}(U) \cap X_\alpha$ belongs to $D_{\alpha'} \subseteq X_{\alpha'}$ for some $\alpha' \in b_K$, and pairwise disjointness $X_\alpha \cap X_{\alpha'} = \emptyset$ ($\alpha \ne \alpha'$) forces $\alpha' = \alpha$, so $D_\alpha = \operatorname{Bad}(U) \cap X_\alpha$. Conversely, if $D_\alpha = \operatorname{Bad}(U) \cap X_\alpha$ for all $\alpha \in b_K$ and $q_x(U) = 1$ outside $\bigcup_{\alpha \in b_K} X_\alpha$, then $\operatorname{Bad}(U) \subseteq \bigcup_{\alpha \in b_K} X_\alpha$, and pairwise disjointness gives $\operatorname{Bad}(U) = \bigsqcup_{\alpha \in b_K} (\operatorname{Bad}(U) \cap X_\alpha) = \bigsqcup_{\alpha \in b_K} D_\alpha$. $\square$

Absorb the hard predicate $\mathbf{1}\{D_\alpha = \operatorname{Bad}(U) \cap X_\alpha\}$ permanently into $K_\alpha$. Insert the smooth partitions of unity (10.10) at every physical fine plaquette $p$ and physical coarse bond $b_{\mathrm{bond}}$,
$$
1 = \chi\!\left(\frac{r_p^2}{(\delta_{\mathrm{fine}} t)^2}\right) + \left[1 - \chi\!\left(\frac{r_p^2}{(\delta_{\mathrm{fine}} t)^2}\right)\right], \qquad 1 = \chi\!\left(\frac{n_{b_{\mathrm{bond}}}^2}{(W_0 t)^2}\right) + \left[1 - \chi\!\left(\frac{n_{b_{\mathrm{bond}}}^2}{(W_0 t)^2}\right)\right],
$$
with $0 < \delta_{\mathrm{fine}} < 1/2$ fixed before $L$ and $W_0$ fixed after $L$. Expanding these two partitions defines sectors indexed by the selected large-factor sets $(S_f, S_n)$, forming the typed seed set $\Sigma := S_f \sqcup S_n \sqcup \operatorname{Bad}(V)$.

Two exact simplifications hold on every intact sector before expanding any default factors:
1. **Compulsory $K$-to-$S_f$ incidence**: Every $K_\alpha$ has $D_\alpha \ne \emptyset$. At each $x \in D_\alpha \subseteq \operatorname{Bad}(U)$, some incident fine plaquette $p \ni x$ has $r(U_p) > t > 2 \delta_{\mathrm{fine}} t$, where the default profile $\chi(r_p^2 / (\delta_{\mathrm{fine}} t)^2)$ vanishes. Thus any surviving sector must satisfy $S_f \cap \{p : p \ni x\} \ne \emptyset$ for every $x \in D_\alpha$ and $\alpha \in b_K$; retaining this incidence condition ensures every $K_\alpha$ meets a seed component even after exterior defaults are expanded.
2. **Confinement of nonunit predictor likelihoods to $H_1(\Sigma)$**: Represent the independent cell trees and uniform pre-eligibility fallback frame/connector choices by a fixed product reference probability measure $\mathrm{d}\vartheta$, multiplying by the $U$-dependent predictor likelihood density ($\le C_L$ per coarse site or bond, with a fixed evaluation rule at zero likelihood). Outside $H_1(\Sigma)$, every fine plaquette in the fixed-$L$ frame and connector comparison patches carries the default profile ($r_p \le 2 \delta_{\mathrm{fine}} t$), which after the post-$L$ delay places every patch strictly on its unique minimizing branch where the likelihood density is identically $1$. Setting likelihoods outside $H_1(\Sigma)$ to $1$ on the intact sector is therefore exact.

---

### $500 b$-halo joining, the four compulsory lists, and the $312 b + 30 b$ dependency buffer

Join two typed seeds in $\Sigma$ whenever their $500 b$ coarse maximum-norm halos overlap. Each connected component $\mathcal{C} \subseteq \Sigma$ is a **seed component** with support $H_{500}(\mathcal{C}) = \bigcup_{\sigma \in \mathcal{C}} H_{500}(\{\sigma\})$. Distinct seed components are separated by $> 1000 b$, and each $H_{500}(\mathcal{C})$ contains in full every intersecting $20 b$ energy component $A$ of Lemma 10.3 together with its $H_5(A)$ prerequisite halo and $10 b$ frozen shell $\mathcal{F}_{\mathcal{C}}$.

For each seed component $\mathcal{C}$, assemble **one** compulsory product $B_{\mathcal{C}}$, including each physical label **at most once** (even across inner boundaries of the halo union), from the **four compulsory lists**:
1. **$H_{200}(\mathcal{C})$ action differences, mean squares, and paired local window determinants**:
   - $\exp(-\beta \times \text{row})$ for every channel-weighted row of (10.9) anchored in $H_{200}(\mathcal{C})$ after subtracting its selected affine square (10.15);
   - $\exp(-\frac{1}{2}\beta \|(L_{\mathrm{aff}} \bar{a} + f)_r\|^2)$ for every selected affine reference row anchored in $H_{200}(\mathcal{C})$;
   - $\exp(-\frac{1}{2}\operatorname{tr}_{\mathfrak{g}}([\log(A_0|_{O_x})]_{x x} - [\log(A^\flat|_{O_x})]_{x x}))$ for every fine-link block $x$ meeting $H_{200}(\mathcal{C})$.
2. **Frozen deficits and $H_1(\mathcal{C})$ likelihoods**:
   - $s_\beta^{-1}$ for every frozen fine link $e \in \mathcal{F}_{\mathcal{C}}$;
   - every predictor likelihood density in $H_1(\mathcal{C})$, retaining its complete patch and shared tag.
3. **$H_{300}(\mathcal{C})$ partition profiles and eligible no-flag tests**:
   - every fine-plaquette and block-noise partition factor (selected nondefaults in $\mathcal{C}$ and defaults in $H_{300}(\mathcal{C})$);
   - every $q_x(U)$ from (11.1) projecting into $H_{300}(\mathcal{C})$ that is eligible ($x \notin \bigcup_{\alpha \in b_K} X_\alpha$), recording also the tested site and its projection whenever a selected $K_\alpha$ suppresses $q_x$.
4. **$H_{304}(\mathcal{C})$ broad charts and active Haar ratios**:
   - every broad chart $\chi_{\mathrm{chart}, e}(a_e)$ on an active link $e$ projecting into $H_{304}(\mathcal{C})$, together with its smoothly extended Haar ratio $j_H(a_e)/j_H(0)$ (setting $B_{\mathcal{C}} := 0$ outside the injective chart, where $\chi_{\mathrm{chart}, e}$ already vanishes).

### Proposition 1.2 (Containment inside $500 b$, repair margin, and no double-charging)

1. **Buffer audit ($304 b + 8 b + 30 b = 342 b < 500 b$)**: Every regular fine link read by any hard factor in Lists (1)–(3) lies within $302 b$ of $\mathcal{C}$ and is therefore chart-protected inside $B_{\mathcal{C}}$ by List (4). All numerical stencils, $b/20$ midpoint windows, $b/100$ precision/source entries, and $b/20$ Gaussian covariance rows/columns read by $B_{\mathcal{C}}$ lie within $304 b + 8 b = 312 b$ of $\mathcal{C}$. All positive and negative seed-location and freezing queries needed to determine $P$, $A_0$, $j_0$, $\bar{a}$, $C$, and $A^\flat$ on those windows add at most $30 b$, placing every dependency of $B_{\mathcal{C}}$ inside $342 b$ of $\mathcal{C}$ and leaving a **$158 b$ margin** inside $H_{500}(\mathcal{C})$ to contain all fixed-radius auxiliary repair stencils and instruction buffers after delay.
2. **Uniqueness and no double-charging (11.5)**: No physical compulsory label can be claimed by two distinct seed components, no exterior default deletion removes any prerequisite of $B_{\mathcal{C}}$, and if $\mathcal{C}$ has $m = |\mathcal{C}|$ typed seeds then
   $$
   |B_{\mathcal{C}}| \le \exp\bigl(-c_L S_y^2 m\bigr) \tag{11.5}
   $$
   pointwise in $(U_{\mathcal{F}}, \vartheta, Z)$, with all incident failed-remoteness short roots and comparison generators charged against this single copy of $B_{\mathcal{C}}$.

#### Proof

Cut rows use $\le b / 50$; a window logarithm, $\bar{a}_i$, or $C_{i j}$ uses one $b / 20$ window, two $b / 100$ kernel ranges, and a $b / 20$ covariance buffer ($\frac{1}{50} + \frac{1}{20} + \frac{2}{100} + \frac{1}{20} = 0.14 < 8$ plus negligible $O_L(1)$ shifts after delay), giving $304 b + 8 b = 312 b$. Deciding whether a link in a $b / 20$ window around $304 b$ is frozen ($10 b$ from $\Sigma$) or whether a potential row meets an active link ($11 b$ from $\Sigma$, total entry dependence $15 b$) stays within $312 b + 30 b = 342 b$ (testing discrete membership in $\Sigma$, not unintegrated $U$ outside $H_{300}$). Any two seeds claiming a common factor in $H_{304}$ have distance $\le 608 b < 1000 b$, so their $500 b$ halos already overlap and they belong to the same $\mathcal{C}$. Since List (3) retains all defaults through $H_{300}(\mathcal{C}) \supset H_{205}(\mathcal{C})$, Lemma 10.3 and Corollary 10.4 (with $D_c = 200$) hold regardless of optional deletions outside $H_{300}(\mathcal{C})$, establishing (11.5). $\square$

---

## 2. Linear smooth-protected split and profiled axial evaluation on common hulls

Outside the compulsory products $B_{\mathcal{C}}$ and incoming $K_\alpha$, every remaining factor is written as $1 + h$. Choose smooth protectors $\chi_{\mathrm{hard}, e}(a_e)$ equal to $1$ on $\operatorname{supp}\chi_{\mathrm{chart}, e}$ and supported inside a fixed larger post-$L$ multiple of $t$ within the injective chart. While all $\chi_{\mathrm{chart}, e}$ are present on the intact sector, multiplying any hard $U$-dependent factor (incoming $K_\alpha$, raw $C_n$ or $E_i$, base tail, or exterior default complement $\chi_{\mathrm{fine}} - 1$, $\chi_{\mathrm{noise}} - 1$, $q_x - 1$) by $\prod_{e \in \mathcal{I}_{\mathrm{reg}}} \chi_{\mathrm{hard}, e}(a_e)$ over its complete regular input list is an **exact identity**.

### Linear smooth-protected split (11.6), short-cover common hull, and ordered rare telescoping

Call an incoming regular potential $E_i$ (fine support $X_i$, fine cover $n := d_{M_f}(X_i)$) **remote** if:
1. Every non-tree input and required stencil link of $E_i$ and its fine good-set indicator $\mathbf{1}_{G_{X_i}}(U)$ (including its one-plaquette flag-read halo and any attached Wick/comparison paths) is active/regular, and the $600 b$ coarse output neighborhood of the projected support and flag-read halo contains **no seed of $\Sigma$ and no freezing decision**.
2. **Common hull for short cover ($d_{M_f}(X_i) \le L^{1/3}$)**: Whenever $n \le L^{1/3}$, require in addition **one lifted rectangular common hull** $\mathcal{H}_i$ of coarse radius $C b (1 + n / L)$ about the projected anchor ($C$ fixed before $L$, fitting injectively in the torus since $C b (1 + L^{-2/3}) \ll n_s / 10$) containing all $E_i$ and indicator stencils together with the coarse axial-gauge and fine anchor/tree paths used in the sharp contraction interpolation (`inherited.md` §2), and require the $600 b$ seed- and freezing-avoidance condition on all of $\mathcal{H}_i$.
3. **Neighborhood unions on long supports and attached paths**: When $n > L^{1/3}$ or when incoming $d$ slots carry attached paths of total coarse length $D$, take the connected union of fixed-radius $b$-ball neighborhoods along the doubled spanning tree of the projected fine cover centers and along the attached paths, yielding output $b$-ball cover
   $$
   d_b(X'_i) \le C\left(1 + \frac{n}{L}\right) + C d + C \frac{D}{b} \tag{11.7}
   $$
   with $C$ fixed before $L$. If remoteness fails, the retained query halo intersects the deciding seed's $500 b$ halo and $E_i$ is kept in raw protected form.

For a remote $E_i$, let $\mathcal{I}_i$ be the complete list of active non-tree coordinates in $E_i$, its indicator flag-read halo, and any attached stencils, and define $\chi_{\mathrm{int}, i}(Z) := \prod_{e \in \mathcal{I}_i} \chi_0(|Z_e|^2 / (\delta_L S_y / 8)^2)$, equal to $1$ when all $|Z_e| \le \delta_L S_y / 8$ and vanishing outside all $|Z_e| \le \delta_L S_y / 2$. Split into exclusive alternatives at label $i$:
$$
h_{\mathrm{raw}, i} = h_{\mathrm{pr}, i} + h_{\mathrm{comp}, i}, \qquad h_{\mathrm{pr}, i} := \exp\!\left(-\chi_{\mathrm{int}, i}(Z) E_i(U) \prod_{e \in \mathcal{I}_i} \chi_{\mathrm{hard}, e}(a_e)\right) - 1, \quad h_{\mathrm{comp}, i} := h_{\mathrm{raw}, i} - h_{\mathrm{pr}, i} \tag{11.6}
$$
(or, when expanding $\mathrm{e}^R = \sum_{m \ge 0} R^m / m!$ termwise before forming Mayer factors as in `components.md` §3, the direct linear occurrence split $\mathbf{1}_{G_{X_i}}(U) E_i(U) \prod \chi_{\mathrm{hard}, e} = \chi_{\mathrm{int}, i}(Z) E_i(U) \prod \chi_{\mathrm{hard}, e} + \mathcal{E}^{\mathrm{comp}}_i$). By Lemma 10.8, on $\operatorname{supp}\chi_{\mathrm{int}, i}$ every plaquette in $X_i$ and its flag-read halo satisfies $r(U_p) < \frac{1}{2}\delta_{\mathrm{fine}} t < t$ ($\mathbf{1}_{G_{X_i}}(U) = 1$) and every $\chi_{\mathrm{hard}, e}(a_e) = 1$, so the principal term evaluates the smooth good-domain germ of $E_i$, while on the inner plateau $\max_{e \in \mathcal{I}_i} |Z_e| \le \delta_L S_y / 16$ both the companion and its $V$-derivatives through order $k$ vanish identically.

For any companion or exterior default complement $h$ vanishing (with its $k$ derivatives) when all coordinates in its ordered guard list $I_h = (i_1, \dots, i_N)$ satisfy $|Z_{i_r}| \le 2 c_{\mathrm{rare}, L} S_y$, choose even profiles $\chi_{\mathrm{rare}, e}(Z_e)$ equal to $1$ on $|Z_e| \le c_{\mathrm{rare}, L} S_y$ and supported in $|Z_e| \le 2 c_{\mathrm{rare}, L} S_y$. Then $h \prod_{r=1}^N \chi_{\mathrm{rare}, i_r}(Z_{i_r}) \equiv 0$, giving the exact factorial-free telescoping identity
$$
h = h \left(1 - \prod_{r=1}^N \chi_{\mathrm{rare}, i_r}(Z_{i_r})\right) = \sum_{j=1}^N h\, \bigl(1 - \chi_{\mathrm{rare}, i_j}(Z_{i_j})\bigr) \prod_{r=1}^{j - 1} \chi_{\mathrm{rare}, i_r}(Z_{i_r}),
$$
whose $j$-th summand is supported on the large-field event $\{|Z_{i_j}| \ge c_{\mathrm{rare}, L} S_y\}$ at the first responsible physical coordinate $i_j$.

---

### Profiled axial evaluation on numerical hulls and Cauchy jet bound (11.8)

For (i) every remaining (10.9) row (after affine subtraction), (11.2) mean-residual row, paired local window logarithm outside $H_{200}(\Sigma)$, and active Haar ratio $\log(j_H(a_e)/j_H(0))$ outside $H_{304}(\Sigma)$ (lifted rectangular numerical hull $\mathcal{H}_{\mathrm{num}}$ of coarse radius $\le 20 b$), and (ii) every short incoming $\beta C_3, \beta C_4, C_2$ (or cut extra kernel) term of fine path length $\le R_d$ whose rectangular numerical hull $\mathcal{H}_{\mathrm{num}}$ of coarse radius $C_J b$ passes the $600 b$ remoteness test:

1. **Axial coordinates and outer profile**: On $\mathcal{H}_{\mathrm{num}}$, $\operatorname{Bad}(V) = \emptyset$ gives $r(V_q) \le t'$. Fix a coordinate-ordered coarse axial gauge from the anchor of $\mathcal{H}_{\mathrm{num}}$, expressing gauged coarse links as $\mathrm{e}^b$ ($|b_{e_c}| \le C_J b t'$, normalized derivatives $|\partial^j b_{e_c}| \le C_L b^C t'$ through order $k$) and rotating fine increments $a_e$ by the cell-constant extension of that gauge. Replace hard branches on $\mathcal{H}_{\mathrm{num}}$ by their exact intact-sector analytic germs ($s_d = \frac{1}{2} c_d r^2$, $m_p = m'_q = 1$, $v'_0 = e'_{0, q}$, minimizing $Q(U)$, $\mathbf{1}_{G_X} = 1$), and multiply the exponent (and each Taylor grade below) by $\prod \chi_{\mathrm{out}}(\cdot / r_{\mathrm{out}})$ at radius $r_{\mathrm{out}} := C_L (1 + b)^d t$ ($d, C_L$ large enough that $r_{\mathrm{out}}$ contains $C_J b t'$ and $\operatorname{supp}\chi_{\mathrm{hard}, e}$).
2. **Holomorphic Cauchy bound (11.8) and Taylor grading**: Let $F(z)$ ($z = (b, a_{\mathrm{rot}})$) be one scalar analytic germ after dividing out any $\beta$ factor. On the complex polydisk $U_{\mathrm{an}} := \{z : \|z\|_\infty < c_L (1 + b)^{-C_0}\}$ ($C_0$ large), path products of fine length $\le C_L b$ stay bounded by $\mathrm{e}^{C_G C_L b \cdot c_L (1 + b)^{-C_0}} \le C$, and on remote windows $O_x$ ($\le C_L (1 + b)^4$ blocks, no deleted positions) the perturbation $\|A_0(z)|_{O_x} - A^\flat|_{O_x}\|_{\mathrm{op}}$ is at most $\frac{1}{4} c_L$ (less than half the flat spectral gap $c_L$), so a fixed contour integral around $[c_L / 2, 2 C_L]$ bounds $[\log(A_0(z)|_{O_x})]_{x x}$ holomorphically by $C_L$. Cauchy's integral estimates on $\frac{1}{2} U_{\mathrm{an}}$ yield, for every required multi-index $\nu$,
   $$
   \sup_{z \in \frac{1}{2} U_{\mathrm{an}}} \bigl|\partial_z^\nu F(z)\bigr| \le C_L \bigl(1 + b + \Upsilon\bigr)^C, \tag{11.8}
   $$
   where $\Upsilon$ is the incoming loop-coefficient bound.
3. **Vanishing of low Taylor jets and chain-rule preservation (12.3)**: At $z = 0$, constant and linear terms vanish identically on all short exponents (for paired local window logarithms, $A_0|_{O_x} = A^\flat|_{O_x}$ at $z = 0$ cancels the constant, and global $\operatorname{Ad}(G)$-invariance forces the linear functional on the simple Lie algebra $\mathfrak{g} = [\mathfrak{g}, \mathfrak{g}]$ to vanish). On classical $\beta F$ rows, quadratic terms cancel identically between (10.9) and (10.15) and on $\|L_{\mathrm{aff}} \bar{a} + f\|^2$ by (10.13), $N J' d'_1 = 0$, $I - M^* M - N^* N = 0$, and (10.28), leaving only an $O_L((1 + b)^C \beta r_{\mathrm{out}}^2 \mathrm{e}^{-c_L b})$ cut-kernel quadratic mismatch (assigned grade $3$). Expanding classical $\beta F$ into Taylor degrees $3, 4, 5+$ (grades $1, 2, 3$, value bound $C_L(1 + b + \Upsilon)^C \beta r_{\mathrm{out}}^v$) and unscaled $F$ into degrees $2, 3+$ (grades $2, 3$, value bound $C_L(1 + b + \Upsilon)^C r_{\mathrm{out}}^v$), each $V$-derivative removes one power of $r_{\mathrm{out}}$ (from Taylor remainder or $\chi_{\mathrm{out}}$) and multiplies by $|\partial b_{e_c}| + |\partial a_e| \le C_L b^C t$, so grade $i \in \{1, 2, 3\}$ has hit norm bounded by $p g^i$ through $k$ derivatives.

---

## 3. Connected component factorization and polymer gas assembly

Every factor $\tau$ carries its complete **integration and selection support** $X_{\mathrm{int}}(\tau) \subseteq \Lambda_c$, containing all numerical evaluations, midpoint windows $O_i$ ($b / 20$), covariance read buffers ($b / 20$), and every positive and negative seed, freezing, suppression, and remoteness query ($H_{500}(\mathcal{C})$ for $B_{\mathcal{C}}$; projected $X_\alpha$ plus flag-read halo for $K_\alpha$; $20 b$ halo per vertex for length-$n$ chains; $600 b$ / $620 b$ classification halos for remote $E_i$ and short analytic terms). Only the final fixed-$V$ output predicate ($\mathbf{1}_{G_{X_\Gamma}}(V)$ or $\mathbf{1}\{\operatorname{Bad}(V) \cap X_\Gamma = D_\Gamma\}$) may inspect the external one-plaquette coarse link neighborhood of $X_\Gamma$ outside the current step's overlap relation.

### Lemma 11.1 (Exact first integrated polymer gas)

Assuming the uniform absolute summability bounds proved in Section 4 below, the blocked unnormalized density on the coarse torus $\Lambda_c$ relative to product probability Haar measure $\mathrm{d}V$ equals
$$
\mathrm{e}^{v |\Lambda_f|} Z_{\beta \kappa}^{-4 n_s^4} s_\beta^{(3 L^4 + 1) n_s^4} (\det A^\flat)^{-1/2}\, \mathrm{e}^{-\beta A_{\mathrm{base}, t'}^{b_c}(V)} \sum_{\substack{\{\Gamma\} : X_\Gamma \text{ pairwise disjoint} \\ \bigsqcup_{\Gamma : D_\Gamma \ne \emptyset} D_\Gamma = \operatorname{Bad}(V)}} \left(\prod_{\Gamma : D_\Gamma = \emptyset} u_\Gamma(V)\right) \left(\prod_{\Gamma : D_\Gamma \ne \emptyset} d_\Gamma(V)\right), \tag{11.9}
$$
where each component label $\Gamma$ specifies a connected overlap collection of selected local factors with coarse support $X_\Gamma \subseteq \Lambda_c$ and recorded output flag set $D_\Gamma \subseteq X_\Gamma$, $u_\Gamma(V) = \mathbf{1}_{G_{X_\Gamma}}(V)\, \widehat{u}_\Gamma(V)$ for regular components ($D_\Gamma = \emptyset$), and $d_\Gamma(V)$ carries the predicate $\mathbf{1}\{\operatorname{Bad}(V) \cap X_\Gamma = D_\Gamma\}$ for flagged components ($D_\Gamma \ne \emptyset$).

#### Proof

**Step 1 (Single integration of shared variables within $\Gamma$ and exact conditional independence across disjoint $X_\Gamma$).** Fix a finite truncation of the optional label lists and expand $\prod_\tau (1 + h_\tau)$ on each sector $(b_K, S_f, S_n)$, retaining each $K_\alpha$ ($\alpha \in b_K$) and each complete seed product $B_{\mathcal{C}}$ once, and replacing unselected optional factors (and their predicates) by $1$. Form the intersection graph of the complete supports $X_{\mathrm{int}}(\tau)$ of all present factors, with connected components $\Gamma_1, \dots, \Gamma_s$ and pairwise disjoint supports $X_{\Gamma_1}, \dots, X_{\Gamma_s} \subseteq \Lambda_c$.

Within each single component $\Gamma_r$, let $I(\Gamma_r)$, $\mathcal{F}(\Gamma_r)$, and $\mathcal{T}(\Gamma_r)$ be the physical sets of active Gaussian coordinates, frozen fine links, and reference tags read by at least one factor in $\Gamma_r$; any coordinate or tag shared by overlapping factors in $\Gamma_r$ appears **once** in $I(\Gamma_r)$, $\mathcal{F}(\Gamma_r)$, or $\mathcal{T}(\Gamma_r)$. Across distinct components $r \ne r'$, $X_{\Gamma_r} \cap X_{\Gamma_{r'}} = \emptyset$ implies:
1. $\mathcal{F}(\Gamma_r) \cap \mathcal{F}(\Gamma_{r'}) = \emptyset$ and $\mathcal{T}(\Gamma_r) \cap \mathcal{T}(\Gamma_{r'}) = \emptyset$ (and, when auxiliary repair instructions of finite dependence range $\ll b$ are present, their buffer windows are disjoint), so product Haar measure on $U_{\mathcal{F}}$ and product reference measure $\mathrm{d}\vartheta$ factor into $\prod_{r=1}^s (\mathrm{d}U_{\mathcal{F}(\Gamma_r)}\,\mathrm{d}\vartheta_{\mathcal{T}(\Gamma_r)})$.
2. Every $i \in I(\Gamma_r)$ carries a $\ge 20 b$ support buffer inside $X_{\Gamma_r}$, so for any $j \in I(\Gamma_{r'})$ ($r \ne r'$), $\frac{1}{L}|\operatorname{mid}(i) - \operatorname{mid}(j)|_{\infty, \mathrm{tor}} > 20 b > \frac{b}{20}$, whence $C_{i j} = 0$ identically by (10.18)–(10.19). Thus the joint active Gaussian marginal covariance $(y / \beta) C[\bigsqcup_{r=1}^s I(\Gamma_r), \bigsqcup_{r=1}^s I(\Gamma_r)]$ is block-diagonal $\bigoplus_{r=1}^s (y / \beta) C[I(\Gamma_r), I(\Gamma_r)]$, and the complex Gaussian integral factors exactly across $r = 1, \dots, s$.
3. Every matrix entry of $C[I(\Gamma_r), I(\Gamma_r)]$ and $\bar{a}|_{I(\Gamma_r)}$ and every eligibility, $q_x$-suppression, or remoteness decision in $\Gamma_r$ depends only on queries recorded inside $X_{\Gamma_r}$; any seed or $K_\alpha$ that could alter such a query would intersect $X_{\Gamma_r}$ and thus cannot belong to a disjoint $\Gamma_{r'}$. Evaluating $u_{\Gamma_r}(V)$ or $d_{\Gamma_r}(V)$ by completing off-$X_{\Gamma_r}$ data with actual $\operatorname{Bad}(V)$ and no external fine/noise seeds or $K$'s therefore defines purely local coefficients independent of $\Gamma_{r'}$ ($r' \ne r$).

**Step 2 (Bijection between full expanded terms and compatible disjoint component families).** Every actual output flag $y_{\mathrm{flag}} \in \operatorname{Bad}(V)$ is a seed in $\Sigma$ belonging to a unique $B_{\mathcal{C}}$ and hence to a unique component $\Gamma_r$ ($y_{\mathrm{flag}} \in D_{\Gamma_r}$); conversely, any $X_{\Gamma_r}$ containing $y_{\mathrm{flag}} \in \operatorname{Bad}(V)$ meets $H_{500}(\{y_{\mathrm{flag}}\})$ and therefore contains $y_{\mathrm{flag}}$'s seed component, giving $\bigsqcup_{\Gamma_r : D_{\Gamma_r} \ne \emptyset} D_{\Gamma_r} = \operatorname{Bad}(V)$, $\operatorname{Bad}(V) \cap X_{\Gamma_r} = \emptyset$ when $D_{\Gamma_r} = \emptyset$, and $\operatorname{Bad}(V) \cap X_{\Gamma_r} = D_{\Gamma_r}$ when $D_{\Gamma_r} \ne \emptyset$.

Conversely, given any pairwise-disjoint family $\{\Gamma_1, \dots, \Gamma_s\}$ in (11.9) with $\bigsqcup_{D_{\Gamma_r} \ne \emptyset} D_{\Gamma_r} = \operatorname{Bad}(V)$ and nonzero local integrals, taking the union of their fine/noise seeds, $K$-lists, and optional labels reconstructs a unique valid full expanded term: overlapping original $K$-supports $X_\alpha \cap X_{\alpha'} \ne \emptyset$, duplicate optional labels, unjoined $500 b$-overlapping seed components, or cross-component suppression/remoteness changes would share a projected site in $\Lambda_c$, contradicting $X_{\Gamma_r} \cap X_{\Gamma_{r'}} = \emptyset$. Passing from finite label truncations to the full countable label lists by dominated convergence using Section 4 establishes (11.9) (including with values in the commutative even output exterior algebra after Wick pairing). $\square$

---

## 4. Brydges-Battle-Federbush tree-graph inequality and exclusion logarithm

### Shared physical-coordinate tail bounds, held-$U$ derivatives, and single-component bound (12.4)–(12.10)

Group all selected companions and exterior default complements in a component $\Gamma$ by their responsible physical active coordinate $i \in \mathcal{Z}$ (at most $C_L$ background complements use a single $i$, while multiple $E$-companions sharing $i$ retain their individual $E$-weights and share the single tail event at $i$). Under the real comparison marginal $Z_{I_\Gamma} \sim N(0, \widetilde{C}_\Gamma)$ ($\widetilde{C}_\Gamma := \frac{y}{\operatorname{Re}\beta} C[I_\Gamma, I_\Gamma] \le 2 C_L I_{I_\Gamma}$), setting $t_L := (8 C_L)^{-1}$ gives $2 t_L \widetilde{C}[\mathcal{Z}, \mathcal{Z}] \le \frac{1}{2} I_{\mathcal{Z}}$ on $d_{\mathfrak{g}} |\mathcal{Z}|$ real coordinates, so exponential Markov yields
$$
\mathbb{P}_{N(0, \widetilde{C}_\Gamma)}\Bigl(|Z_i| \ge c_L S_y\ \forall i \in \mathcal{Z}\Bigr) \le \mathrm{e}^{-t_L c_L^2 S_y^2 |\mathcal{Z}|} \det\bigl(I - 2 t_L \widetilde{C}[\mathcal{Z}, \mathcal{Z}]\bigr)^{-1/2} \le (2^{d_{\mathfrak{g}}/2})^{|\mathcal{Z}|} \mathrm{e}^{-c'_L S_y^2 |\mathcal{Z}|}. \tag{12.4}
$$
Separating pointwise bounded factors $F_{\mathrm{bd}}$ (containing all $B_{\mathcal{C}}$ and $K_\alpha$), ratio factors $F_{\mathrm{rat}}$, derivative/polynomial factors $F_{\mathrm{der}}$, and the joint tail event $\mathcal{E} = \{|Z_i| \ge c_L S_y\ \forall i \in \mathcal{Z}\}$, Hölder's inequality with exponents $(\infty, 4, 4, 2)$ gives
$$
\mathbb{E}_{N(0, \widetilde{C}_\Gamma)}\bigl[|F_{\mathrm{bd}} F_{\mathrm{rat}} F_{\mathrm{der}}|\, \mathbf{1}_{\mathcal{E}}\bigr] \le \|F_{\mathrm{bd}}\|_\infty \bigl(\mathbb{E}|F_{\mathrm{rat}}|^4\bigr)^{1/4} \mathbb{P}(\mathcal{E})^{1/4} \bigl(\mathbb{E}|F_{\mathrm{der}}|^2\bigr)^{1/2}. \tag{12.5}
$$

To differentiate a regular component $\widehat{u}_\Gamma(V)$ ($D_\Gamma = \emptyset$, $V \in G_{X_\Gamma}$) through order $k$, let $J_\Gamma \subseteq I_\Gamma$ collect every active coordinate used as a hard $U$ input anywhere in $\Gamma$. Insert one wider injective-chart cutoff $\chi_{\mathrm{hold}, e}(a_e) \equiv 1$ on a neighborhood of $\operatorname{supp}\chi_{\mathrm{hard}, e}$ for $e \in J_\Gamma$, and change variables $z_e \mapsto U_e = \mathrm{e}^{\bar{a}_e + g z_e} \overline{V}_e$ ($\mathrm{d}\mu_G(U_e) = g^{d_{\mathfrak{g}}} j_H(a_e)\,\mathrm{d}z_e$) on $J_\Gamma$, so the joint complex Gaussian density $p_{V, \beta}(z)$ transforms to
$$
\frac{g^{-d_{\mathfrak{g}} |J_\Gamma|}}{\prod_{e \in J_\Gamma} j_H(a_e)}\, p_{V, \beta}(z), \qquad a_e = \log\bigl(U_e \overline{V}_e^{-1}\bigr), \quad z_e = \frac{a_e - \bar{a}_e(V)}{g} \quad (e \in J_\Gamma). \tag{12.6}
$$
With $\operatorname{size}(\Gamma) := 1 + \sum_i d_b(X_i) + C \sum_{\mathcal{C} \subset \Gamma} m_{\mathcal{C}}$, we have $|I_\Gamma| \le C_L (1 + b)^4 \operatorname{size}(\Gamma)$ and $\operatorname{diam}_c(X_\Gamma) \le C b \operatorname{size}(\Gamma)$. By (10.20) and $c_L I \le C_\Gamma \le C_L I$, held velocities obey $|\partial^j z_e| \le C_L S_y (1 + b + \operatorname{size}(\Gamma))^C$ and $\|\partial^j(C_\Gamma^{-1})\|_{\mathrm{op}} \le C_L (1 + b + \operatorname{size}(\Gamma))^C t$, so the kernel score (derivative of (12.6) divided by (12.6)) through order $k$ satisfies
$$
\bigl|\text{score}^{(j)}(z)\bigr| \le C_L \bigl(1 + b + S_y + \operatorname{size}(\Gamma)\bigr)^C \bigl(1 + |z|_{I_\Gamma}\bigr)^{2 k}. \tag{12.7}
$$
Differentiating at fixed $(U_{J_\Gamma}, z_{I_\Gamma \setminus J_\Gamma})$ (which never differentiates across any hard indicator boundary and costs at most $C_L g^{-C}(1 + b + S_y + \operatorname{size}(\Gamma))^C (1 + |z|_{I_\Gamma})^{2 k}$ on $B_{\mathcal{C}}$ (12.8)), returning to $Z_{I_\Gamma}$ at the evaluation point (cancelling $g^{-d_{\mathfrak{g}} |J_\Gamma|} \prod j_H(a_e)^{-1}$), multiplying by the complex-to-real marginal factor $\mathrm{e}^{9 d_{I_\Gamma} / (1 + \log y)^{60}}$, and applying (12.5) with (11.5), (10.27), and (12.4) yields
$$
\|\widehat{u}_\Gamma\|_{k, t', P; o_\Gamma} \le C_L \bigl(1 + b + S_y + \Upsilon + \operatorname{size}(\Gamma)\bigr)^C \mathrm{e}^{-c_L S_y^2 \sum_{\mathcal{C}} m_{\mathcal{C}}} \left(\prod_{\gamma \text{ ord}} \omega_\gamma\right) \left(\prod_{\gamma \text{ rat}} C_L \sqrt{b_\gamma}\right) \left(\prod_{i \in \mathcal{Z}} \omega_{\mathrm{tail}}\right), \tag{12.9}
$$
with $\omega_{\mathrm{tail}} = C_L \mathrm{e}^{-c'_L S_y^2}$ (and the same value bound for $|d_\Gamma(V)|$ when $D_\Gamma \ne \emptyset$). Traversing a doubled spanning tree of $500 b$-joined seeds shows that at most $C_L (1 + b)^4 [C_L (1 + b)^4]^{2 m}$ seed-component labels of size $m$ hit a given site $y_{\mathrm{site}} \in \Lambda_c$ (12.10), absorbed into $\mathrm{e}^{-(c_L / 2) S_y^2 m}$.

---

### Pinned rooted/hit cover-norm criterion and tree-graph cluster identity (Lemma 12.1, (12.11)–(12.14))

### Lemma 12.1 (Pinned rooted/hit cover-norm tree convergence criterion)

Let countable labels $i$ with nonempty coarse supports $X_i \subseteq \Lambda_c$ ($|X_i| \le C_0 (1 + b)^4 d_b(X_i)$, $C_0 = 81$) and nonnegative weights $\omega_i \ge 0$ satisfy, for $a_{\mathrm{out}} > 0$,
$$
C_0 (1 + b)^4 \sup_{x \in \Lambda_c} \sum_{i : x \in X_i} \omega_i \mathrm{e}^{(a_{\mathrm{out}} + 1) d_b(X_i)} \le \frac{1}{2}. \tag{12.11}
$$
Define $T_0(X) := 1$ and recursively
$$
T_{m + 1}(X) := \exp\!\left(\sum_{i : X_i \cap X \ne \emptyset} \omega_i \mathrm{e}^{a_{\mathrm{out}} d_b(X_i)} T_m(X_i)\right). \tag{12.12}
$$
Then $T_m(X) \le T_\infty(X) := \lim_{m \to \infty} T_m(X) \le \mathrm{e}^{d_b(X)/2} \le \mathrm{e}^{d_b(X)}$ for every finite $X \subseteq \Lambda_c$, and for every $x \in \Lambda_c$ the pinned tree-weighted hit sum satisfies
$$
\sum_{n=1}^\infty \frac{1}{(n - 1)!} \sum_{\substack{i_1 : x \in X_{i_1} \\ i_2, \dots, i_n}} \sum_{T \in \mathcal{T}([n])} \left(\prod_{\{r, s\} \in T} \mathbf{1}_{X_{i_r} \cap X_{i_s} \ne \emptyset}\right) \prod_{r=1}^n \Bigl(\omega_{i_r} \mathrm{e}^{a_{\mathrm{out}} d_b(X_{i_r})}\Bigr) \le \sum_{i_1 : x \in X_{i_1}} \omega_{i_1} \mathrm{e}^{(a_{\mathrm{out}} + 1) d_b(X_{i_1})},
$$
bounding both connected sets of distinct labels (and their spanning trees) and numbered repeated occurrences normalized by $1 / (n - 1)!$.

#### Proof

Inductively, $T_0(X) = 1 \le \mathrm{e}^{d_b(X)/2}$; assuming $T_m(X_i) \le \mathrm{e}^{d_b(X_i)}$, summing over $x \in X$ and applying (12.11) gives
$$
\sum_{i : X_i \cap X \ne \emptyset} \omega_i \mathrm{e}^{a_{\mathrm{out}} d_b(X_i)} T_m(X_i) \le \sum_{x \in X} \sum_{i : x \in X_i} \omega_i \mathrm{e}^{(a_{\mathrm{out}} + 1) d_b(X_i)} \le \frac{|X|}{2 C_0 (1 + b)^4} \le \frac{1}{2} d_b(X),
$$
so $T_{m + 1}(X) \le \mathrm{e}^{d_b(X)/2} \le \mathrm{e}^{d_b(X)}$, and monotonicity yields $T_\infty(X) \le \mathrm{e}^{d_b(X)}$.

Write $\tilde{\omega}_i := \omega_i \mathrm{e}^{a_{\mathrm{out}} d_b(X_i)}$ and let $W_{\le m}(i_1)$ be the sum over $n \ge 1$, $(i_2, \dots, i_n)$, and spanning trees $T \in \mathcal{T}([n])$ of depth $\le m$ rooted at $1$ of $\frac{1}{(n - 1)!} \prod_{\{r, s\} \in T} \mathbf{1}_{X_{i_r} \cap X_{i_s} \ne \emptyset} \prod_{r=2}^n \tilde{\omega}_{i_r}$. Deleting root $1$ splits $T$ into $k \ge 0$ unordered child subtrees of depth $\le m - 1$; ordering them introduces $\frac{1}{k!}$, partitioning $\{2, \dots, n\}$ into ordered blocks $(B_1, \dots, B_k)$ of sizes $n_1 + \dots + n_k = n - 1$ gives $\frac{(n - 1)!}{n_1! \cdots n_k!}$ choices, and choosing the child root $v_j \in B_j$ adjacent to $1$ ($X_{i_{v_j}} \cap X_{i_1} \ne \emptyset$) gives $n_j$ choices. Since
$$
\frac{1}{(n - 1)!} \cdot \frac{1}{k!} \cdot \frac{(n - 1)!}{n_1! \cdots n_k!} \cdot \prod_{j=1}^k n_j = \frac{1}{k!} \prod_{j=1}^k \frac{1}{(n_j - 1)!},
$$
we have the exact recursion $W_{\le m}(i_1) = \sum_{k=0}^\infty \frac{1}{k!} (\sum_{i' : X_{i'} \cap X_{i_1} \ne \emptyset} \tilde{\omega}_{i'} W_{\le m - 1}(i'))^k = T_m(X_{i_1}) \le \mathrm{e}^{d_b(X_{i_1})}$. Letting $m \to \infty$ gives the claimed bound (restricting to distinct labels only drops nonnegative terms). $\square$

Applying Lemma 12.1 to the counting factors of (12.9) (absorbing $\operatorname{size}(\Gamma)^C$ into a reserved cover increase $\mathrm{e}^{c \sum d_b(X_i) + c \sum m_{\mathcal{C}}}$ under $C a_{\mathrm{out}} / L < a_{\mathrm{in}} / 2$) yields the regular component hit bound
$$
\sup_{y_{\mathrm{site}} \in \Lambda_c} \sum_{\substack{\Gamma : y_{\mathrm{site}} \in X_\Gamma \\ D_\Gamma = \emptyset}} \mathrm{e}^{a_{\mathrm{out}} d_b(X_\Gamma)} \|\widehat{u}_\Gamma\|_{k, t', P; o_\Gamma} \le p g = O\bigl(g^{1 - o(1)}\bigr), \tag{12.13}
$$
and, since every flagged component ($D_\Gamma \ne \emptyset$) contains a seed product $B_{\mathcal{C}}$ ($m \ge 1$), extracting $\mathrm{e}^{-c_L S_y^2}$ once yields the flagged value hit bound $C_L \mathrm{e}^{-c_L S_y^2}$.

### Theorem 4.1 (Tree-graph cluster identity, unrestricted polymer logarithm (12.14), and exclusion restoration)

1. **Hard-core tree-graph cluster identity and inequality**: For any tuple $(\Gamma_1, \dots, \Gamma_n)$ ($n \ge 1$) with overlap graph $\mathbb{G}$ on $[n] = \{1, \dots, n\}$ having edges $E(\mathbb{G}) := \{\{i, j\} : 1 \le i < j \le n,\ X_{\Gamma_i} \cap X_{\Gamma_j} \ne \emptyset\}$, define the Ursell coefficient
   $$
   \phi^T(\Gamma_1, \dots, \Gamma_n) := \sum_{G \in \mathcal{G}_{\mathrm{conn}}(\mathbb{G})} \prod_{\{i, j\} \in G} \bigl(-\mathbf{1}_{X_{\Gamma_i} \cap X_{\Gamma_j} \ne \emptyset}\bigr) = \sum_{G \in \mathcal{G}_{\mathrm{conn}}(\mathbb{G})} (-1)^{|G|}.
   $$
   For each spanning tree $T \in \mathcal{T}(\mathbb{G})$ with root-$1$ graph distance $d_T(1, v)$ and parent $p_T(v)$ ($v \ge 2$), let $R(T) \subseteq E(\mathbb{G})$ consist of $T$ together with all edges $\{u, v\} \in E(\mathbb{G}) \setminus T$ satisfying either $d_T(1, u) = d_T(1, v)$ or ($d_T(1, u) = d_T(1, v) - 1$ and $u > p_T(v)$). Then
   $$
   \phi^T(\Gamma_1, \dots, \Gamma_n) = (-1)^{n - 1} \sum_{T \in \mathcal{T}(\mathbb{G})} \mathbf{1}\bigl\{R(T) = T\bigr\}, \qquad \bigl|\phi^T(\Gamma_1, \dots, \Gamma_n)\bigr| \le \#\mathcal{T}(\mathbb{G}) = \sum_{T \in \mathcal{T}([n])} \prod_{\{i, j\} \in T} \mathbf{1}_{X_{\Gamma_i} \cap X_{\Gamma_j} \ne \emptyset}.
   $$
   (Equivalently, this is the $V_{i j} \to +\infty$ hard-core polymer specialization of the Brydges-Battle-Federbush tree-graph inequality $|\phi^T_V([n])| \le \sum_{T \in \mathcal{T}([n])} \prod_{e \in T} (1 - \mathrm{e}^{-V_e})$.)
2. **Unrestricted regular gas logarithm (12.14)**: Under (12.13) with reserved cover exponent $a_{\mathrm{out}} + 2$, the cluster series
   $$
   \mathcal{L}_{\mathrm{reg}}(V) := \sum_{n=1}^\infty \frac{1}{n!} \sum_{\substack{\Gamma_1, \dots, \Gamma_n \\ D_{\Gamma_r} = \emptyset\ \forall r}} \phi^T(\Gamma_1, \dots, \Gamma_n) \prod_{r=1}^n u_{\Gamma_r}(V), \qquad \prod_{r=1}^n \mathbf{1}_{G_{X_{\Gamma_r}}}(V) = \mathbf{1}_{G_{\bigcup_{r=1}^n X_{\Gamma_r}}}(V), \tag{12.14}
   $$
   converges absolutely in the $k$-derivative regular hit norm with bound $\le p g$, and $\sum_{\{\Gamma\} \text{ disjoint},\, D_\Gamma = \emptyset} \prod_\Gamma u_\Gamma(V) = \exp(\mathcal{L}_{\mathrm{reg}}(V))$.
3. **Exclusion restoration around flagged components**: Substituting (12.14) into (11.9) and restoring hard-core exclusions against each disjoint flagged family $\mathcal{D} = \{\Gamma^*_1, \dots, \Gamma^*_q\}$ yields the exact regrouped representation
   $$
   \sum_{\substack{\{\Gamma\} : X_\Gamma \text{ pairwise disjoint} \\ \bigsqcup_{D_\Gamma \ne \emptyset} D_\Gamma = \operatorname{Bad}(V)}} \left(\prod_{D_\Gamma = \emptyset} u_\Gamma(V)\right) \left(\prod_{D_\Gamma \ne \emptyset} d_\Gamma(V)\right) = \exp\bigl(\mathcal{L}_{\mathrm{reg}}(V)\bigr) \sum_{\substack{\{\widetilde{\Gamma}\} : X_{\widetilde{\Gamma}} \text{ pairwise disjoint} \\ \bigsqcup_{\widetilde{\Gamma}} D_{\widetilde{\Gamma}} = \operatorname{Bad}(V)}} \prod_{\widetilde{\Gamma}} K^{\mathrm{new}}_{\widetilde{\Gamma}}(V),
   $$
   where the merged forced family $K^{\mathrm{new}}$ satisfies $D_{\widetilde{\Gamma}} = \operatorname{Bad}(V) \cap X_{\widetilde{\Gamma}}$ and $\|K^{\mathrm{new}}\|_{\mathrm{hit}, a_{\mathrm{out}}, b} \le C'_L \mathrm{e}^{-c'_L S_y^2}$.

#### Proof

**Part 1 (Tree-graph partition identity).** Map each connected spanning subgraph $G \in \mathcal{G}_{\mathrm{conn}}(\mathbb{G})$ to a spanning tree $\tau(G) \in \mathcal{T}(\mathbb{G})$ by root-$1$ breadth-first search: let $d_G(1, v)$ be shortest-path distance in $G$, set $p_G(v) := \min\{u \in [n] : \{u, v\} \in G,\ d_G(1, u) = d_G(1, v) - 1\}$ for $v \ge 2$, and set $\tau(G) := \{\{p_G(v), v\} : 2 \le v \le n\}$. We verify $\tau(G) = T \iff T \subseteq G \subseteq R(T)$:
- If $\tau(G) = T$, then $T \subseteq G$, and telescoping along $T$ gives $d_T(1, w) = d_G(1, w)$ and $p_T(w) = p_G(w)$ for all $w$. Every $\{u, v\} \in G \setminus T$ with $d_T(1, u) \le d_T(1, v)$ obeys $d_T(1, v) \le d_T(1, u) + 1$; if $d_T(1, u) = d_T(1, v) - 1$, minimality of $p_G(v) = p_T(v)$ and $\{u, v\} \notin T$ force $u > p_T(v)$, so $G \subseteq R(T)$.
- Conversely, if $T \subseteq G \subseteq R(T)$, then $d_G(1, w) \le d_T(1, w)$ (as $T \subseteq G$) and every edge of $R(T)$ changes $d_T(1, \cdot)$ by at most $1$, so $d_G(1, w) = d_T(1, w)$ for all $w$. For $v \ge 2$, every neighbor $u$ of $v$ in $G$ with $d_G(1, u) = d_G(1, v) - 1$ other than $p_T(v)$ lies in $R(T) \setminus T$ and hence satisfies $u > p_T(v)$, giving $p_G(v) = p_T(v)$ and $\tau(G) = T$.

Partitioning $\mathcal{G}_{\mathrm{conn}}(\mathbb{G}) = \bigsqcup_{T \in \mathcal{T}(\mathbb{G})} \{G : T \subseteq G \subseteq R(T)\}$ gives
$$
\phi^T(\Gamma_1, \dots, \Gamma_n) = \sum_{T \in \mathcal{T}(\mathbb{G})} (-1)^{n - 1} \sum_{S \subseteq R(T) \setminus T} (-1)^{|S|} = (-1)^{n - 1} \sum_{T \in \mathcal{T}(\mathbb{G})} \mathbf{1}\bigl\{R(T) = T\bigr\},
$$
whose modulus is at most $\#\mathcal{T}(\mathbb{G})$.

**Part 2 (Convergence and exponentiation of (12.14)).** On any finite label subset $\mathcal{A}$ and complex parameter $|z| \le 2$, because every $X_\Gamma \ne \emptyset$ (so $1 - \mathbf{1}_{X_{\Gamma_i} \cap X_{\Gamma_j} \ne \emptyset} = 0$ whenever $\Gamma_i = \Gamma_j$ for $i \ne j$),
$$
\begin{aligned}
\sum_{\substack{S \subseteq \mathcal{A} \\ X_\Gamma \text{ pairwise disjoint}}} z^{|S|} \prod_{\Gamma \in S} u_\Gamma
&= \sum_{N=0}^\infty \frac{z^N}{N!} \sum_{(\Gamma_1, \dots, \Gamma_N) \in \mathcal{A}^N} \left(\sum_{G \text{ on } [N]} \prod_{\{i, j\} \in G} (-\mathbf{1}_{X_{\Gamma_i} \cap X_{\Gamma_j} \ne \emptyset})\right) \prod_{i=1}^N u_{\Gamma_i} \\
&= \sum_{m=0}^\infty \frac{1}{m!} \left(\sum_{n=1}^\infty \frac{z^n}{n!} \sum_{(\Gamma_1, \dots, \Gamma_n) \in \mathcal{A}^n} \phi^T(\Gamma_1, \dots, \Gamma_n) \prod_{r=1}^n u_{\Gamma_r}\right)^m,
\end{aligned}
$$
by decomposing each graph $G$ on $[N]$ into its $m$ unordered connected components of sizes $n_1 + \dots + n_m = N$ ($\frac{1}{N!} \cdot \frac{1}{m!} \frac{N!}{n_1! \cdots n_m!} = \frac{1}{m!} \prod_{s=1}^m \frac{1}{n_s!}$). To bound the hit norm of (12.14) at $y_{\mathrm{site}} \in \bigcup_{r=1}^n X_{\Gamma_r}$, bound $\mathbf{1}\{y_{\mathrm{site}} \in \bigcup_{r=1}^n X_{\Gamma_r}\} \le \sum_{r_*=1}^n \mathbf{1}\{y_{\mathrm{site}} \in X_{\Gamma_{r_*}}\}$, permute $r_* \leftrightarrow 1$ (converting $n / n! = 1 / (n - 1)!$), use $d_b(\bigcup_{r=1}^n X_{\Gamma_r}) \le \sum_{r=1}^n d_b(X_{\Gamma_r})$ and Leibniz direction-transfer bounds $(1 + b + \sum d_b(X_{\Gamma_r}))^C \le C' \mathrm{e}^{\sum d_b(X_{\Gamma_r})}$, and apply Lemma 12.1 with $2 \|\widehat{u}_\Gamma\|$ (which satisfies (12.11) since $(1 + b)^4 p g \to 0$). Thus the series converges uniformly on $|z| \le 2$ with hit norm $\le p g$, passes to countable $\mathcal{A}$ by dominated convergence, and equates both holomorphic functions at $z = 1$.

**Part 3 (Exclusion restoration and flagged bound).** For fixed pairwise-disjoint flagged components $\mathcal{D} = \{\Gamma^*_1, \dots, \Gamma^*_q\}$ with $X_{\mathcal{D}} := \bigsqcup_{r=1}^q X_{\Gamma^*_r}$, write each cluster summand of $\mathcal{L}_{\mathrm{reg}}(V)$ as $\mathcal{C}(\vec{\Gamma}; V)$ with support $X_{\vec{\Gamma}} = \bigcup_{r=1}^n X_{\Gamma_r}$. Since $\prod_{r=1}^n \mathbf{1}_{X_{\Gamma_r} \cap X_{\mathcal{D}} = \emptyset} = 1 - \mathbf{1}_{X_{\vec{\Gamma}} \cap X_{\mathcal{D}} \ne \emptyset}$, Part 2 applied to $\mathbf{1}_{X_\Gamma \cap X_{\mathcal{D}} = \emptyset}\, u_\Gamma(V)$ gives
$$
\sum_{\substack{\{\Gamma\} \text{ disjoint, } D_\Gamma = \emptyset \\ X_\Gamma \cap X_{\mathcal{D}} = \emptyset}} \prod_\Gamma u_\Gamma(V) = \exp\bigl(\mathcal{L}_{\mathrm{reg}}(V)\bigr)\, \exp\!\left(-\sum_{\vec{\Gamma} : X_{\vec{\Gamma}} \cap X_{\mathcal{D}} \ne \emptyset} \mathcal{C}(\vec{\Gamma}; V)\right).
$$
Factor $\exp(\mathcal{L}_{\mathrm{reg}}(V))$ out of (11.9), expand the second exponential as $\sum_{m=0}^\infty \frac{(-1)^m}{m!} \sum_{\vec{\Gamma}^{(1)}, \dots, \vec{\Gamma}^{(m)}} \prod_{s=1}^m \mathcal{C}(\vec{\Gamma}^{(s)}; V)$, and partition $\{\Gamma^*_1, \dots, \Gamma^*_q\} \sqcup \{\vec{\Gamma}^{(1)}, \dots, \vec{\Gamma}^{(m)}\}$ into connected overlap components $\widetilde{\Gamma}_1, \dots, \widetilde{\Gamma}_{q'}$. Every $\vec{\Gamma}^{(s)}$ meets $X_{\mathcal{D}}$, so every $\widetilde{\Gamma}_a$ contains at least one $\Gamma^*_r$ ($D_{\widetilde{\Gamma}_a} := \bigsqcup_{\Gamma^*_r \in \widetilde{\Gamma}_a} D_{\Gamma^*_r} \ne \emptyset$); identical copies of a correction cluster $\vec{\Gamma}$ share nonempty $X_{\vec{\Gamma}}$, hence lie in the same $\widetilde{\Gamma}_a$ and split $\frac{1}{m!}$ into $\prod_{a=1}^{q'} \frac{1}{m_a!}$; and disjointness $X_{\widetilde{\Gamma}_a} \cap X_{\widetilde{\Gamma}_{a'}} = \emptyset$ makes the assembly a bijection preserving $\bigsqcup_{a=1}^{q'} D_{\widetilde{\Gamma}_a} = \operatorname{Bad}(V)$ and $D_{\widetilde{\Gamma}_a} = \operatorname{Bad}(V) \cap X_{\widetilde{\Gamma}_a}$.

Finally, multiply every original flagged majorant $|d_{\Gamma^*}|$ (hit norm $\le C_L \mathrm{e}^{-c_L S_y^2}$) by $\mathrm{e}^{+\frac{1}{2} c_L S_y^2} \ge 1$. The rescaled flagged hit norm $C_L \mathrm{e}^{-\frac{1}{2} c_L S_y^2}$ together with the correction-cluster hit norm $\le p g$ still satisfies (12.11). Applying Lemma 12.1 and dividing once by $\mathrm{e}^{+\frac{1}{2} c_L S_y^2}$ (valid since every $\widetilde{\Gamma}_a$ contains at least one $\Gamma^*_r$) yields $\|K^{\mathrm{new}}\|_{\mathrm{hit}, a_{\mathrm{out}}, b} \le C'_L \mathrm{e}^{-\frac{1}{2} c_L S_y^2}$. (The identical expansion and rescaling applies to any finite sequence of nested good-set mask enlargements $\mathrm{e}^{-\mathbf{1}_{G_X} F} = \mathrm{e}^{-\mathbf{1}_{G_Y} F} \mathrm{e}^{-(\mathbf{1}_{G_X} - \mathbf{1}_{G_Y}) F}$, $X \subset Y$, since $\mathbf{1}_{G_X} - \mathbf{1}_{G_Y} \ne 0$ evaluates $F$ on $G_X$ and detects an actual flag in $Y \setminus X$, hence meets an existing flagged component.) $\square$
