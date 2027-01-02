# The block kernel, predictors, Laurent lift, and admissible Wilson density

Google Antigravity (Gemini, Google DeepMind), 2027-01-02. Self-contained in-repository reproduction and verification of Definition 3.1 and §§7.1–7.4 ((7.1)–(7.4), pp. 14–15, 36–46) of the November 2026 pure Yang–Mills construction for arbitrary compact Lie groups $G$ with non-Abelian simple Lie algebra $\mathfrak{g}$ and faithful unitary representation of dimension $d_{\mathrm{rep}}$, eliminating external reliability dependence for both $\mathrm{SU}(2)$ ($d_{\mathrm{rep}}=2$, $C_A=8$, $\dim\mathfrak{g}=3$) and $\mathrm{SU}(3)$ ($d_{\mathrm{rep}}=3$, $C_A=18$, $\dim\mathfrak{g}=8$). Companion numerical check: [`checks/check_block_and_linear.py`](checks/check_block_and_linear.py).

## 1. Representation metric, blocking histories, and Lie-algebra Schur lemma

Let $G$ be a compact Lie group whose real Lie algebra $\mathfrak{g}$ is non-Abelian and simple, realized as a closed subgroup of $\mathrm{U}(d_{\mathrm{rep}})$ via a fixed faithful unitary representation of complex dimension $d_{\mathrm{rep}} \ge 2$. Every $X \in \mathfrak{g}$ is a skew-Hermitian $d_{\mathrm{rep}} \times d_{\mathrm{rep}}$ matrix ($X^\dagger = -X$). Define the $\operatorname{Ad}_G$-invariant positive-definite real inner product on $\mathfrak{g}$, the chord distance $r(U)$, the Wilson single-plaquette cost $s(U)$, and the Lie-algebra projection coordinate $k(U)$ for $U \in G$ by
\[
 \langle X, Y\rangle = -\frac{1}{d_{\mathrm{rep}}}\operatorname{tr}(XY), \qquad
 r(U) = d_{\mathrm{rep}}^{-1/2}\|U - I\|_{\mathrm{HS}}, \qquad
 s(U) = \frac{1}{2}r(U)^2 = 1 - \frac{1}{d_{\mathrm{rep}}}\operatorname{Re}\operatorname{tr}(U),
\]
\[
 k(U) = \operatorname{proj}_{\mathfrak{g}}\!\left(\frac{U - U^\dagger}{2}\right), \qquad
 -\operatorname{tr}_{\mathfrak{g}}(\operatorname{ad}Y\,\operatorname{ad}Z) = C_A \langle Y, Z\rangle .
\]
Here $\|M\|_{\mathrm{HS}}^2 = \operatorname{tr}(M^\dagger M)$ and $\operatorname{proj}_{\mathfrak{g}}$ is the orthogonal projection in the real Hilbert space of skew-Hermitian $d_{\mathrm{rep}} \times d_{\mathrm{rep}}$ matrices equipped with $-\frac{1}{d_{\mathrm{rep}}}\operatorname{tr}(XY)$. Complex-analytic continuations of $k(U)$ and $r(U)^2 = 2 s(U)$ near $I$ replace $U^\dagger$ by $U^{-1}$, so $2 s(U) = d_{\mathrm{rep}}^{-1}\operatorname{tr}(2I - U - U^{-1})$ holomorphically on $G_{\mathbb{C}}$.

The two specializations used in this repository are:
1. $G = \mathrm{SU}(2)$ in the defining doublet ($d_{\mathrm{rep}} = 2$): $\dim\mathfrak{su}(2) = 3$, $\langle X,Y\rangle = -\frac{1}{2}\operatorname{tr}(XY)$, $-\operatorname{tr}_{\mathfrak{su}(2)}(\operatorname{ad}X\,\operatorname{ad}Y) = -4\operatorname{tr}(XY) = 8\langle X,Y\rangle$, so $C_A = 8$ and one-loop pure-gauge slope $b = \frac{11 C_A}{24\pi^2} = \frac{11}{3\pi^2}$ (matching $b_0 = \frac{11}{3}\cdot 2 = \frac{22}{3}$ in standard continuum units $g_0^2 = 4/\beta$).
2. $G = \mathrm{SU}(3)$ in the defining triplet ($d_{\mathrm{rep}} = 3$): $\dim\mathfrak{su}(3) = 8$, $\langle X,Y\rangle = -\frac{1}{3}\operatorname{tr}(XY)$, $-\operatorname{tr}_{\mathfrak{su}(3)}(\operatorname{ad}X\,\operatorname{ad}Y) = -6\operatorname{tr}(XY) = 18\langle X,Y\rangle$, so $C_A = 18$ and one-loop pure-gauge slope $b = \frac{11 C_A}{24\pi^2} = \frac{33}{4\pi^2}$ (matching $b_0 = 11$ for pure $\mathrm{SU}(3)$ and $b_0 = 9$ after subtracting the single adjoint Majorana octet increment $\frac{3}{2\pi^2}$ in $g_0^2 = 6/\beta$).

**Lemma 1.1 (Chord, Lie-projection, and adjoint-commutant identities).**
1. *Elementary chord bounds:* For all $U, V, t \in G$ and $X \in \mathfrak{g}$ with $|X| = \langle X, X\rangle^{1/2}$ small,
   \[
    r(U) \le 2, \qquad r(UV) \le r(U) + r(V), \qquad |k(U)| \le r(U), \qquad k(t U t^{-1}) = \operatorname{Ad}_t k(U),
   \]
   \[
    r(e^X)^2 = |X|^2 + O(|X|^4), \qquad k(e^X) = X + O(|X|^3), \qquad \|I - \operatorname{Ad}_U\|_{\mathrm{op}} \le 2\sqrt{d_{\mathrm{rep}}}\,r(U).
   \]
2. *Invariant linear and bilinear forms on simple $\mathfrak{g}$:* Every $\operatorname{Ad}_{G_0}$-invariant real linear functional on $\mathfrak{g}$ vanishes identically, and every $\operatorname{Ad}_{G_0}$-invariant real bilinear form $B : \mathfrak{g} \times \mathfrak{g} \to \mathbb{R}$ is a real scalar multiple $B(X,Y) = c\langle X,Y\rangle$, even when $\mathfrak{g}$ possesses a nonzero symmetric trilinear invariant $d_{abc}$ (such as $\mathfrak{su}(3)$).

*Proof.* (1) Unitarity gives $\|U - I\|_{\mathrm{HS}}^2 = 2 d_{\mathrm{rep}} - 2\operatorname{Re}\operatorname{tr}(U) \le 4 d_{\mathrm{rep}}$, so $r(U) \le 2$. Writing $UV - I = (U - I)V + (V - I)$ and using unitary invariance of $\|\cdot\|_{\mathrm{HS}}$ yields $r(UV) \le r(U) + r(V)$. Orthogonal projection onto $\mathfrak{g}$ contracts the norm, and for any matrix $M = U - I$ one has $\|(M - M^\dagger)/2\|_{\mathrm{HS}}^2 = \|M\|_{\mathrm{HS}}^2 - \|(M + M^\dagger)/2\|_{\mathrm{HS}}^2 \le \|M\|_{\mathrm{HS}}^2$, because $(U-I) + (U^\dagger - I) = -(U-I)^\dagger(U-I)$ is Hermitian while $(U-I) - (U^\dagger - I) = U - U^\dagger$ is skew-Hermitian, hence orthogonal under $\operatorname{Re}\operatorname{tr}(A^\dagger B)$; more precisely,
\[
 \|U - I\|_{\mathrm{HS}}^2 - \left\|\frac{U - U^\dagger}{2}\right\|_{\mathrm{HS}}^2
 = \left\|\frac{U + U^\dagger}{2} - I\right\|_{\mathrm{HS}}^2 = \frac{1}{4}\|(U - I)^\dagger(U - I)\|_{\mathrm{HS}}^2 \ge 0,
\]
so $|k(U)| \le d_{\mathrm{rep}}^{-1/2}\|(U - U^\dagger)/2\|_{\mathrm{HS}} \le r(U)$, and $r(U)^2 - |k(U)|^2 = O(|X|^4)$ for $U = e^X$. Near $X = 0$, $e^X - I = X + \frac{1}{2}X^2 + \frac{1}{6}X^3 + O(|X|^4)$, so $(e^X - e^{-X})/2 = X + \frac{1}{6}X^3 + O(|X|^5)$ gives $k(e^X) = X + O(|X|^3)$, while $2I - e^X - e^{-X} = -X^2 - \frac{1}{12}X^4 + O(|X|^6)$ gives $r(e^X)^2 = |X|^2 + O(|X|^4)$. Finally, for unit $Y \in \mathfrak{g}$ ($\|Y\|_{\mathrm{HS}} = \sqrt{d_{\mathrm{rep}}}$),
\[
 |\operatorname{Ad}_U Y - Y| = d_{\mathrm{rep}}^{-1/2}\|U Y U^\dagger - Y\|_{\mathrm{HS}}
 = d_{\mathrm{rep}}^{-1/2}\|(U - I)Y U^\dagger + Y(U^\dagger - I)\|_{\mathrm{HS}}
 \le 2 d_{\mathrm{rep}}^{-1/2}\|U - I\|_{\mathrm{HS}}\|Y\|_{\mathrm{op}}
 \le 2\sqrt{d_{\mathrm{rep}}}\,r(U)
\]
since $\|Y\|_{\mathrm{op}} \le \|Y\|_{\mathrm{HS}} = \sqrt{d_{\mathrm{rep}}}$.

(2) By Riesz representation with $\langle\cdot,\cdot\rangle$, an $\operatorname{Ad}_{G_0}$-invariant linear functional is $X \mapsto \langle Z, X\rangle$ for a vector $Z \in \mathfrak{g}$ fixed by $\operatorname{Ad}_{G_0}$, hence $[\mathfrak{g}, Z] = 0$; since $\mathfrak{g}$ is non-Abelian and simple, its center is $\{0\}$, so $Z = 0$. Similarly, write $B(X,Y) = \langle j X, Y\rangle$ for a linear operator $j \in \operatorname{End}_{\mathbb{R}}(\mathfrak{g})$. Invariance under $\operatorname{Ad}_{G_0}$ means $[j, \operatorname{ad}X] = 0$ for all $X \in \mathfrak{g}$. Since $\operatorname{ad}X$ is skew-adjoint with respect to $\langle\cdot,\cdot\rangle$, both the self-adjoint part $j_+ = \frac{1}{2}(j + j^T)$ and skew-adjoint part $j_- = \frac{1}{2}(j - j^T)$ commute with every $\operatorname{ad}X$. Each real eigenspace of $j_+$ is therefore an ideal of $\mathfrak{g}$; by simplicity of $\mathfrak{g}$, $j_+ = c I_{\mathfrak{g}}$ for some $c \in \mathbb{R}$. For the skew-adjoint part $j_-$, differentiating $\operatorname{Ad}$-invariance gives the derivation/intertwining relation $\operatorname{ad}(j_- X) = [j_- X, \cdot] = j_- [X, \cdot] = j_- \operatorname{ad}X$. Here $j_-$ and $\operatorname{ad}X$ are commuting skew-adjoint operators on $\mathfrak{g}$, so their product $j_- \operatorname{ad}X$ is self-adjoint, whereas $\operatorname{ad}(j_- X)$ is skew-adjoint. An operator that is both self-adjoint and skew-adjoint vanishes, so $\operatorname{ad}(j_- X) = 0$ for all $X \in \mathfrak{g}$. By triviality of the center of $\mathfrak{g}$, $j_- X = 0$ for all $X$, hence $j = c I_{\mathfrak{g}}$. (Note that when $\mathfrak{g}_{\mathbb{C}} = \mathfrak{sl}_3(\mathbb{C})$ is complex-simple, Schur's lemma gives the same scalarity directly.) $\square$

**Definition 1.2 (Blocking histories — November Definition 3.1).** A blocking history for a cutoff lattice measure on $\Lambda_{N,\mathcal{R}} = (a_N \mathbb{Z}/\mathcal{R}\mathbb{Z})^4$ descends through scale levels $j = N, N-1, \dots, 0$ with physical spacings $a_0$ (fixed reference scale) and $a_{j-1} = L_j a_j$, where:
\[
 L_j \in 2\mathbb{Z}_{\ge 1} + 1 \quad (L_j \ge 3 \text{ odd}), \qquad
 J_j \in \mathbb{Z}_{\ge 4}, \qquad
 0 \le J_j - J_{j-1} \le 1 .
\]
The step $m \to m-1$ uses block ratio $L_m$ and smoothing index $J_m$ (in `n1/su3/proofs/stationary.md` §1 the fixed-order baseline takes $J_g = 6$ and ternary powers $L = 3^k$, while `orders.md` takes growing $J_s \ge 6$ with jumps at most $1$). We write $M_{m,r} = a_m / a_r = \prod_{i=m+1}^r L_i$ ($m \le r \le N$). Same-level distances use the native site $\ell^\infty$ torus metric; mixed-scale distances $d_L(x,y) = \|x/L - y\|_\infty$ project fine locations $x$ to coarse units. Paths are specified on the universal cover $\mathbb{Z}^4$ so their lifted path lengths are retained even after periodic evaluation on the torus.

## 2. Nonlinear patch-frame predictor, bond predictor, and conditional block kernel

Consider one step from a fine torus of side $R L$ (spacing $a_m$) to a coarse torus of side $R$ (spacing $a_{m-1} = L a_m$, $L \ge 3$ odd). Fine sites $Ly$ ($y \in (\mathbb{Z}/R\mathbb{Z})^4$) are the coarse roots; each fine site projects uniquely to its nearest root ($[- (L-1)/2, (L-1)/2]^4$ block). Let $w = w_g$ be the $J$-fold discrete convolution of the uniform probability distribution on the centered fine $L$-cube $[-(L-1)/2, (L-1)/2]^4$, supported within radius $\frac{J(L-1)}{2}$.

For each coarse site $y$, let $D_y = Ly + D_0$ be the centered fine cube of odd side $n$ obtained by rounding $(2J + 6)L$ up to an odd integer ($p_0 = |D_y| = n^4$).

1. **Local patch-frame predictor $h_{y,x}$:** For frames $h : D_y \to G$ normalized by $h_{Ly} = I$, define the coordinate-order-averaged pair price
   \[
    F_y(h; U) = p_0^{-2}\sum_{x, x' \in D_y} \frac{1}{24}\sum_{\pi \in S_4} s\!\left(h_x U(\gamma_{x x'}^\pi) h_{x'}^{-1}\right),
   \]
   where $\gamma_{x x'}^\pi$ is the monotone axial path from $x$ to $x'$ inside $D_y$ traversing coordinate axes in order $\pi$ (so reversal of $\pi$ pairs $\gamma_{x x'}^\pi$ with $(\gamma_{x' x}^{\pi^{\mathrm{rev}}})^{-1}$ with equal weight). Writing $H_x^\sigma = U(\gamma_{Ly, x}^\sigma)$, select the unique analytic minimizer of $F_y(\cdot; U)$ (proved in [`wilson_linear_flow.md` §4](wilson_linear_flow.md)) whenever all axial loop comparisons satisfy
   \[
    \max_{x, x' \in D_y;\,\pi, \sigma \in S_4} r\!\left(H_x^\sigma U(\gamma_{x x'}^\pi)(H_{x'}^\sigma)^{-1}\right) < \delta_F .
   \]
   Outside this strict branch, draw uniformly from the finite nonempty set of eligible axial root/order pairs $(y_1, \pi) \in D_y \times S_4$, setting $H_x = U(\gamma_{y_1 x}^\pi)$ and $h_x = H_{Ly}^{-1} H_x$, where eligibility is the linear chord inequality
   \[
    \sum_{e \subset D_y} r(H_{e^-} U_e H_{e^+}^{-1}) \le C_{\mathrm{ax}}\, n \sum_{p \subset D_y} r(U_p)
   \]
   for a fixed dimensional constant $C_{\mathrm{ax}}$ (independent of $n, L, G$).

   **Lemma 2.1 (Nonemptiness of the eligible axial frame list).** For $C_{\mathrm{ax}} = 12$, the set of eligible pairs $(y_1, \pi) \in D_y \times S_4$ is nonempty for every link configuration $U$ on $D_y$.

   *Proof.* Fix $\pi = (1,2,3,4)$ and any origin $y_1 \in D_y$, and let $e = (x, x + \hat\mu) \subset D_y$ be a fine edge. Along the axial path $\gamma_{y_1 x}^\pi$, the coordinates in directions $\pi_1, \dots, \pi_k$ ($k$ the position of $\mu$ in $\pi$) move first from $(y_1)_{\pi_i}$ to $x_{\pi_i}$, followed by directions $\pi_{k+1}, \dots, \pi_4$. The loop formed by $\gamma_{y_1 x}^\pi$, then $e$, then $(\gamma_{y_1, x+\hat\mu}^\pi)^{-1}$ cancels the prefix in directions $\pi_1, \dots, \pi_k$ and reduces to shifting the tail segment of length $\sum_{l > k} |x_{\pi_l} - (y_1)_{\pi_l}| \le 3(n-1)$ by one unit in direction $\mu$. Decomposing this width-$1$ strip into elementary plaquettes $p$ and applying $r(AB) \le r(A) + r(B)$ and unitary conjugation invariance $r(g U_p g^{-1}) = r(U_p)$ bounds $r(H_x U_e H_{x+\hat\mu}^{-1})$ by the sum of $r(U_p)$ over those strip plaquettes. Now sum over all $y_1 \in D_y$ and all edges $e \subset D_y$: a given plaquette $p \subset D_y$ in plane $(\mu, \nu)$ enters the strip of $(y_1, e)$ only when $x$ shares the two remaining coordinates of $p$, $x_\mu$ equals $p_\mu$, $(y_1)_{\pi_i}$ ($i \le k$) are unconstrained ($n^k$ choices), $(y_1)_{\pi_l}$ ($l > k, \pi_l \neq \nu$) are unconstrained ($n^{3-k}$ choices), and the interval between $(y_1)_\nu$ and $x_\nu$ contains $p_\nu$ (at most $n^2$ pairs $((y_1)_\nu, x_\nu)$). Across the $4$ directions $\mu$, each plaquette $p$ is counted at most $3 \cdot n^k \cdot n^{3-k} \cdot n^2 = 3 n^5$ times (and averaging over all $24$ orders $\pi$ preserves the same bound, with factor $\le 12 n^5$ counting all incident orientations). Dividing by $|D_y| = n^4$ shows that the uniform average over $(y_1, \pi) \in D_y \times S_4$ of $\sum_{e \subset D_y} r(H_{e^-} U_e H_{e^+}^{-1})$ is at most $12 n \sum_{p \subset D_y} r(U_p)$, so at least one pair $(y_1, \pi)$ satisfies the inequality. $\square$

2. **Coarse bond predictor $Q_b$ and normalized conditional block density:** On a positive coarse bond $b = (y, y + \hat\mu)$, form the frame-aligned fine segment samples
   \[
    X_x = h_{y,x}\, U(x \to x + L\hat\mu)\, h_{y+\hat\mu,\,x+L\hat\mu}^{-1}, \qquad x \in Ly + \operatorname{supp} w .
   \]
   Select $Q_b \in G$ to be the unique analytic minimizer of $\sum_x w(x - Ly) s(X_x Q_b^{-1})$ whenever this minimum is strictly below $\delta_Q > 0$ (fixed in [`wilson_linear_flow.md` §4](wilson_linear_flow.md)); otherwise sample $Q_b = X_x$ with probability $w(x - Ly)$. Set $Q_{b^{-1}} = Q_b^{-1}$ on reversed bonds. Represent all random discrete choices via independent uniform reference tags $\vartheta$ weighted by exact likelihood ratios (equal to $1$ on minimizing branches), with one shared draw per physical coarse site or bond. For block-noise stiffness $\kappa > 0$ (denoted $\alpha$ in `stationary.md` §1) and $\beta > 0$, the conditional density for the positive coarse links $V = (V_b)_{b \in E'}$ is
   \[
    \prod_{b \in E'} Z_{\beta\kappa}^{-1}\exp\!\left[-\beta\kappa\, s(V_b Q_b^{-1})\right] d\mu_G(V_b), \qquad
    Z_{\beta\kappa} = \int_G e^{-\beta\kappa s(W)}\,d\mu_G(W) .
   \]
   By right translation invariance of normalized Haar measure $d\mu_G$, each bond factor integrates to $1$ for any fixed $Q_b$ (and continues holomorphically in $\beta$ on $\operatorname{Re}\beta > 0$, where $Z_{\beta\kappa}$ obeys $c (\operatorname{Re}\beta)^{-\dim\mathfrak{g}/2} \le |Z_{\beta\kappa}| \le C (\operatorname{Re}\beta)^{-\dim\mathfrak{g}/2}$ for $|\Im\beta| \ll \operatorname{Re}\beta$, giving exponent $-\dim\mathfrak{g}/2 = -4$ for $\mathrm{SU}(3)$ and $-3/2$ for $\mathrm{SU}(2)$).

3. **Rooted internal tree-gauge slice elimination:** In each coarse $L^4$-block choose independently a rooted spanning tree of depth $\le 4L$ rooted at $Ly$, with reflection- and permutation-invariant law. Holding all coarse links $V$ fixed, gauge the $L^4 - 1$ internal tree links in every block to $I$ outward from $Ly$ by successive vertex gauge transformations (fixing $h_{Ly}^{\mathrm{tree}} = I$). Because $d\mu_G$ is bi-invariant and every gauge-invariant incoming density and covariantly transported word is independent of the eliminated tree links, integrating those $(L^4 - 1)R^4$ tree links last contributes factor $1$, leaving product Haar measure on the active non-tree slice of
   \[
    4 L^4 - (L^4 - 1) = 3 L^4 + 1
   \]
   fine links per coarse cell (i.e. $\dim\mathfrak{g}\cdot(3L^4 + 1)$ real Lie coordinates per cell: $24 L^4 + 8$ for $\mathrm{SU}(3)$ and $9 L^4 + 3$ for $\mathrm{SU}(2)$). On this slice, define the replicated field $\bar V_e = I$ on internal non-tree fine edges and $\bar V_e = V_b$ on positive inter-block crossing edges ($b = (y, y + \hat\mu)$), and parameterize $U_e = e^{a_e}\bar V_e$ on injective identity charts ($a_e = 0$ on tree edges).

## 3. Coupling bands, kernel groups, and momentum-constrained Laurent lift

Fix a reference coupling $\hat g = \hat\beta^{-1/2} \to 0$ and comparability band $c_g \hat g \le g = \beta^{-1/2} \le C_g \hat g$. Set the localization radius $r = M_c$ (with $M_f / M_c \in [1/2, 2]$) comparable to $(\log\hat g^{-2})^2$, the super-logarithmic factor $S = \exp((\log\log\hat g^{-2})^2)$, small-field thresholds $t_f = t, t_c = t'$ satisfying $c_t \hat g S \le t, t' \le C_t \hat g S$ and $t'/t \in [1/2, 2]$, and forced-family decay weight $w = \exp(-S_f^{1/5})$ with $S_f \asymp S$.

**Lemma 3.1 (Scale hierarchy comparisons).** For every fixed $d, c > 0$ and every fixed exponent $q \ge 0$, as $\hat g \to 0$,
\[
 r^q S^q g^d \longrightarrow 0, \qquad
 g^{-d} e^{-c r} \longrightarrow 0, \qquad
 g^{-d} e^{-c S^2 / (1+r)^q} \longrightarrow 0, \qquad
 \frac{(r + \log(1/g))^q}{S} \longrightarrow 0 .
\]

*Proof.* Set $u = \log(\hat g^{-2}) \to +\infty$. Then $\log r = 2\log u + O(1)$, $\log S = (\log u)^2$, and $\log(g^d) = -\frac{d}{2} u + O(1)$. Hence $\log(r^q S^q g^d) = -\frac{d}{2} u + q(\log u)^2 + 2q\log u + O(1) \to -\infty$; $\log(g^{-d} e^{-c r}) = \frac{d}{2} u - c' u^2 + O(1) \to -\infty$; $\log(g^{-d} e^{-c S^2/(1+r)^q}) = \frac{d}{2} u - c'' \exp(2(\log u)^2 - 2q\log u) \to -\infty$ (which also beats any fixed inverse power $w^{-C} = \exp(C S_f^{1/5})$ because $S^{1/5} \ll S^2/(1+r)^q$); and $\log((r + \log(1/g))^q / S) = 2q\log u - (\log u)^2 + O(1) \to -\infty$. $\square$

With analytic Fourier adjoint $F^\star(p) = F(-p)^t$ (agreeing with $F(p)^\dagger$ on real momenta for real kernels, with $q_\mu = e^{i p_\mu} - 1$ and $q_\mu^\star = e^{-i p_\mu} - 1$) and cubical exterior differential $\mathrm{d}_r$, the linear vacuum-step data constructed and verified in [`wilson_linear_flow.md`](wilson_linear_flow.md) consist of four groups:
1. *Curvature metric factorization:* $K = \mathrm{d}_1^\star \widetilde H \mathrm{d}_1$ where $\widetilde H(0) = I$, $c_J I \le \widetilde H(p) \le C_J I$ on $(\mathbb{R}/2\pi\mathbb{Z})^4$, and $J = (\sqrt{c_d}\,I, \ell)^t$ with $\ell = (\widetilde H - c_d I)^{1/2}$ ($0 < c_d < c_J$) satisfies $J^\star J = \widetilde H$ and exponential row/column decay at rate $c_J > 0$.
2. *Linear stationary responses:* Centered block average $Q_1$ and rooted derivative $Q_r = Q_1 + \mathrm{d}_0' \psi$ ($\|\psi\|_{\mathrm{row}} \le C_J L$), with centered stationary lift $A_0$ and tree-slice stationary lift $A_{\mathrm{tr}} b = A_0 b + \mathrm{d}_0 \varphi[b]$ ($\varphi_y[b] = -(\psi_y A_0)b$ at roots, vanishing on tree edges) solving
   \[
    K A_0 = Q_1^\star K_0, \quad Q_1 A_0 = I - \kappa^{-1} K_0, \qquad
    K A_{\mathrm{tr}} = Q_r^\star K_0, \quad Q_r A_{\mathrm{tr}} = I - \kappa^{-1} K_0,
   \]
   where $K_0 = \mathrm{d}_1'^\star \widetilde H' \mathrm{d}_1'$ is the coarse precision, $\|\nabla^j A_0\|_{\mathrm{row}} \le C_J L^{-1-j}$ ($0 \le j \le J-2$), and $\|A_{\mathrm{tr}}\|_{\mathrm{row}} \le C_J$.
3. *Orthogonal curvature-noise-complement splitting:* $M = (M_f, M_n)^t$ and $N$ satisfying $M^\star M + N^\star N = I$, $\sqrt{\kappa}\,M_n^\star = J' \mathrm{d}_1'$, $N J' \mathrm{d}_1' = 0$, $M J' \mathrm{d}_1' = (J \mathrm{d}_1 A_0, \kappa^{-1/2} K_0)^t$, and $M^\star(J \mathrm{d}_1, -\sqrt{\kappa} Q_1)^t = 0$ on all inputs including zero-momentum harmonic forms, giving $\|K_0 b\|_{\infty,\mathrm{row}} \le C_J \|\mathrm{d}_1' b\|_\infty$ and $\|\mathrm{d}_1 A_0 b\|_\infty \le C_J L^{-2}\|\mathrm{d}_1' b\|_\infty$.
4. *Momentum-constrained Laurent lift and Bianchi null relation:*

**Proposition 3.2 (Translation-invariant Laurent lift and null relation).** Fix $2 \le n \le n_*$ and let $T(p_1, \dots, p_{n-1})$ (with $p_n = -\sum_{j=1}^{n-1} p_j$ and $z_j = e^{i p_j}$) be an analytic translation-invariant tensor on $n$ lattice $1$-form arguments in $\ell_\omega^1(\mathbb{Z}^{4(n-1)})$ ($\omega > 0$) satisfying transverse closure $\iota_j T = 0$ ($\iota_j$ contracting with $q_j = z_j - \mathbf{1}$) in every slot $1 \le j \le n$; for $n = 2$, assume in addition $T(0) = 0$ and $\partial_p T(0) = 0$. Then:
1. There exists a linear, permutation-equivariant lift $U \in \ell_{\omega'}^1(\mathbb{Z}^{4(n-1)})$ ($0 < \omega' < \omega$, losing only a fixed polynomial in $(\omega - \omega')^{-1}$) on $n$ $2$-form arguments such that $T = (\prod_{j=1}^n \iota_j) U$.
2. If $(\prod_{j=1}^n \iota_j) U = 0$ on $2$-form arguments (with $U(0) = 0$ when $n = 2$, which holds automatically whenever $U$ is invariant under individual axis reflections), then $U = \sum_{j=1}^n \iota_j C_j$ where $C_j \in \ell_{\omega'}^1$ has exterior degree $3$ in slot $j$ and degree $2$ in all other slots.

*Proof.* On $(\mathbb{C}^\times)^4$, the Koszul complex formed by contraction $\iota(q)$ with $q = (z_1 - 1, \dots, z_4 - 1)$ is exact at every $z \neq (1,1,1,1)$ because at least one coordinate $q_\mu \neq 0$ supplies the homotopy $h_\mu = q_\mu^{-1} e_\mu \wedge (\cdot)$. Using a smooth partition of unity on a small polydisk $|z - \mathbf{1}| < 2\varepsilon$ and its complement in the analytic strip $|\log|z_\mu|| < \omega$: outside $|z - \mathbf{1}| < \varepsilon$ the explicit Koszul homotopy $\overline{q}\cdot e / |q|^2$ (or holomorphic coordinate division on the four overlapping sectors $|z_\mu - 1| \ge \varepsilon/2$) divides $(\iota_j T)$ cleanly; near $z_j = \mathbf{1}$, for a single slot $j \le n-1$ while at least one other slot moves independently ($n \ge 3$), Taylor division in $q_j$ works termwise once $\iota_j T = 0$ because in local coordinates $q_j \in \mathbb{C}^4$ a holomorphic $r$-form $\alpha(q_j)$ satisfying $\sum_\mu q_{j,\mu} \alpha_{\mu I}(q_j) = 0$ satisfies the polynomial Poincaré/Koszul homotopy identity (evaluating $q_{j,\mu} = (e^{i p_{j,\mu}}-1)$ as invertible analytic coordinates near $p_j = 0$): writing $\alpha(q) = \alpha(0) + \int_0^1 \frac{d}{ds}\alpha(sq)\,ds$, note first that $\iota(q)\alpha = 0$ forces $\alpha(0) = 0$ (differentiating $\sum_\mu q_\mu \alpha_{\mu I}(q) = 0$ at $q = 0$ for degree $r = 1$ gives $\alpha_\mu(0) = 0$; for $r = 2$ differentiating twice gives $\partial_\nu \alpha_{\mu\rho}(0) + \partial_\mu \alpha_{\nu\rho}(0) = 0$, while $\alpha_{\mu\nu}(0) = 0$ when $\alpha(0)=0$ is imposed at $n=2$, or for $n \ge 3$ after applying slot-$n$ dependency $q_n = \prod_{j<n}(1+q_j)^{-1} - 1$). Specifically, when $\alpha(0) = 0$ on $1$-forms ($\sum_\mu q_\mu \alpha_\mu(q) = 0$, $\alpha_\mu(0) = 0$), setting
\[
 \beta_{\mu\nu}(q) = \int_0^1 s\big(\partial_\mu \alpha_\nu(sq) - \partial_\nu \alpha_\mu(sq)\big)\,ds
\]
gives $(\iota(q)\beta)_\nu = \int_0^1 s\big(q\cdot\partial \alpha_\nu(sq) - \partial_\nu(q\cdot\alpha)(sq) + \alpha_\nu(sq)\big)\,ds = \int_0^1 \frac{d}{ds}\big(s\alpha_\nu(sq)\big)\,ds = \alpha_\nu(q)$ because $(q\cdot\alpha)(sq) = s^{-1}\iota(sq)\alpha(sq) = 0$! At $n = 2$ ($p_2 = -p_1$, so $q_2 = (1+q_1)^{-1} - 1 = -q_1 + O(q_1^2)$), applying this homotopy first in slot $1$ (using $T(0) = 0$) produces $\widetilde T = \iota_1^{-1} T$ satisfying $\iota_2 \widetilde T = 0$, and the hypothesis $\partial_p T(0) = 0$ forces $\widetilde T(0) = 0$, enabling the second homotopy in slot $2$ to give $T = \iota_1 \iota_2 U$. For $n \ge 3$, $q_1, \dots, q_{n-1}$ vary independently: $\iota_j T = 0$ forces $T|_{q_j = 0} = 0$ for each $1 \le j \le n-1$, lifting slots $1, \dots, n-1$ successively; on the resulting $(1,2,\dots,2)$-tensor $W$ satisfying $\iota_n W = 0$, restriction to $q_n = 0$ vanishes so the final slot-$n$ homotopy yields $U$, and averaging over $S_n$ restores permutation equivariance. Exactly the same degree-$2 \to 3$ Koszul homotopy $\gamma_{\lambda\mu\nu}(q) = \int_0^1 s^2(\partial_\lambda U_{\mu\nu} + \partial_\mu U_{\nu\lambda} + \partial_\nu U_{\lambda\mu})(sq)\,ds$ proves (2) whenever $U|_{q_j=0} = 0$; at $n = 2$, any $\iota_1\iota_2$-annihilated $2$-form tensor satisfies $q_{1,\mu} q_{1,\rho} U_{\mu\nu,\rho\sigma}(0) = 0$ for all $q_1 \in \mathbb{C}^4$, so $U(0)_{(\mu|\nu,|\rho)\sigma} = 0$, making $U(0)_{\mu\nu,\rho\sigma}$ completely alternating in $(\mu,\nu,\rho,\sigma)$, i.e. $c\,\varepsilon_{\mu\nu\rho\sigma}$; reflection of a single coordinate axis flips the sign of $\varepsilon_{\mu\nu\rho\sigma}$, forcing $c = 0$ and $U(0) = 0$. Cauchy contour integration on $|\Im p| \le \omega'$ bounds the $\ell_{\omega'}^1$ norm with polynomial loss in $(\omega - \omega')^{-1}$. $\square$

## 4. Stationary block action, loop prescription, flags, and admissible density representation

On the unclipped base action $\mathcal{A}_{\mathrm{base}}(U) = c_d \sum_p s(U_p) + \frac{1}{2}\sum_p |(\ell_U k)_p|^2$ (averaged over the signed coordinate permutation group $H$ of order $2^4 \cdot 4! = 384$), let $\mathcal{C}_n r_n$ ($n=3,4$) and $\mathcal{C}_2 r_2$ denote $H$-invariant parallel-transported $n$-curvature contractions with path-exponential norm $\le C_J$ (for $n=3,4$) and $\le \Upsilon = g^{-o(1)}$ (for $n=2$).
1. *Unmasked stationary block action `(7.1)` and loop prescription `(7.2)`:* Set
   \[
    \mathcal{A}_{\mathrm{block}}(U, B) = \mathcal{A}_{\mathrm{base}}(U) + \sum_{n=3}^4 (\mathcal{C}_n r_n)(U) + \kappa \sum_b s\!\left(V_b Q_b(U)^{-1}\right), \qquad V = e^B .
   \]
   On the active tree-slice coordinates $a$ ($U_e = e^{a_e}\bar V_e$), the unique analytic stationary germ $a(B)$ solving $\partial_a \mathcal{A}_{\mathrm{block}}(U(a(B)), B) = 0$ with $a(0) = 0$ has linear part $a_{\mathrm{lin}}(B) = (A_{\mathrm{tr}} - T_{\mathrm{cp}})B$ (where $\log\bar V = T_{\mathrm{cp}}B$) and matches $\mathcal{A}_{\mathrm{base}}'(e^B) + \sum_{n=3,4}(\mathcal{C}_n r_n')(e^B)$ through degree four on every admitted period ([`stationary_recursion_and_symbols.md` §1](stationary_recursion_and_symbols.md)). The quadratic coefficient in $B$ of
   \[
    (\mathcal{C}_2 r_2)(U(a(B))) + \frac{1}{2}\operatorname{Tr}\log\partial_a^2 \mathcal{A}_{\mathrm{block}}(U(a(B)), B) - \log j_H(a(B))
   \]
   (where $j_H$ is the product of active-slice exponential-chart Haar densities, entering with a **minus** sign because $\int da\,j_H(a) e^{-\beta \mathcal{A}_{\mathrm{block}}} \propto \exp(\log j_H(a(B)) - \frac{1}{2}\operatorname{Tr}\log\partial_a^2 \mathcal{A}_{\mathrm{block}})$ enters the effective action $-\log(\text{density})$ with $+\frac{1}{2}\operatorname{Tr}\log\partial_a^2 - \log j_H$) converges as $R \to \infty$ at fixed $L$ to the quadratic part of $\alpha \mathcal{A}_{\mathrm{base}}' + \mathcal{C}_2 r_2'$, with $|\alpha + \frac{11 C_A}{24\pi^2}\log L| \le C_J$ (written $u_{g,s} = \alpha$ in `stationary.md` §2 and `screening.md` §2) and finite-period plane-wave discrepancy per coarse site $\le C_L \Upsilon e^{-c_L R}$.
2. *Flags, clipped base, and exact represented density `(7.3)`–`(7.4)`:* Define $\operatorname{Bad}(U) = \{x : \exists p \ni x,\ r(U_p) > t_f\}$ and $G_X = \{U : \operatorname{Bad}(U) \cap X = \emptyset\}$ ($\mathbf{1}_{G_X}$ held fixed under left link derivatives $D_{\mathrm{left}}^j$). When a final predicate tests $\operatorname{Bad}(V)$ on an unintegrated external field $V$, it may read the one-plaquette neighborhood of each tested center $x$ without initiating recursive flag checks; on the next integration step all links and vertices of that one-plaquette neighborhood join the active support. Define the clipped base action
   \[
    \mathcal{A}_{\mathrm{base},t}^{b_f}(U) = \sum_{p:\,r_p \le t}\frac{c_d}{2} r_p^2 + \sum_{p:\,r_p > t} b_f t r_p + \frac{1}{2}\sum_{p:\,m_p(U)=1} |(\ell_U k)_p|^2, \qquad
    m_p(U) = \mathbf{1}\!\left\{r_q \le t e^{d(p,q)/r_{\mathrm{sel}}}\ \forall q\right\},
   \]
   where $0 < b_f < \min(1/8, c_d/16)$ and $r_{\mathrm{sel}}$ are fixed before $L$. Since $r_q \le 2$, any $q$ with $d(p,q) \ge r_{\mathrm{sel}}\log(2/t)$ satisfies the condition automatically, so $m_p(U)$ has finite inspection radius $O_J(1 + \log(1/t))$. Relative to product probability Haar measure, the admissible density has the exact form
   \[
    e^{v|\Lambda| - \beta \mathcal{A}_{\mathrm{base},t}^{b_f}(U) - \sum_i \mathbf{1}_{G_{X_i}} I_i(U)} \sum_{b \text{ adm}} \prod_{\alpha \in b} K_\alpha(U), \qquad
    I_i \in \{\beta\mathcal{C}_3 r_3,\, \beta\mathcal{C}_4 r_4,\, \mathcal{C}_2 r_2,\, E_j\},
   \]
   where $E_j$ vanishes with its affine-link Hessian at $U = I$ and obeys the rooted cover norm $\|E\|_{a_{\mathrm{in}},M_f;k,t,P} \le \delta$, while admissible families $b$ have pairwise disjoint supports $X_\alpha$ whose non-empty flag sets $D_\alpha = \operatorname{Bad}(U) \cap X_\alpha$ partition $\operatorname{Bad}(U)$ (the empty product $1$ occurring iff $\operatorname{Bad}(U) = \emptyset$), bounded in site-hit norm $\sup_x \sum_{\alpha:\,x \in X_\alpha} e^{a_{\mathrm{in}} d_{M_f}(X_\alpha)}\|K_\alpha\|_\infty \le w$.

**Lemma 4.1 (Support-cover projection and anchored-to-hit conversion).** Let $d_r(X)$ denote the minimum number of $\ell^\infty$-balls of radius $r$ with nearest-neighbor-connected union covering $X$, and for a fine support $X$ let $\widehat X_c = \{y : d_\infty'(y, \pi(X^{\mathrm{flag}})) \le c_0 r\}$ be the $c_0 r$-enlarged coarse projection. Then:
1. $d_r(\widehat X_c) \le c_1(c_0)\big(1 + d_{M_f}(X)/L\big)$ with $c_1(c_0)$ independent of $L, r$, and $|X| \le (2r+1)^4 d_r(X) \le C(1+r)^4 d_r(X)$.
2. Converting an anchored sum to a hit sum at the same scale, or a fine anchored sum to a coarse hit sum, costs at most $C_L(1+r)^4$ times a polynomial in cover size, absorbed by any fixed positive reserve $\Delta a > 0$ in the exponential cover weight $e^{a_{\mathrm{in}} d_{M_f}(X)}$.

*Proof.* (1) If $d_{M_f}(X) = m$, connect the $m$ covering fine $M_f$-balls (plus bounded flag halos) into a lattice walk on the fine grid of total $\ell^\infty$-length $\le C M_f m$ (spanning tree traversed twice). Projecting to the coarse grid divides distances by $L$, yielding a connected coarse walk of length $\le C(M_f / L)m + C' \le 2 C r (m/L) + C'$ since $M_f \le 2 r$. Partitioning this coarse walk into at most $1 + 2 C m / L$ segments of length $\le r$ and covering the $(c_0 + 1)r$-neighborhood of each segment by at most $(2\lceil c_0 + 2\rceil + 1)^4$ coarse $r$-balls gives a connected $r$-ball cover of $\widehat X_c$ of size $\le c_1(c_0)(1 + m/L)$. Each $r$-ball in $\mathbb{Z}^4$ contains $(2r+1)^4 \le 81(1+r)^4$ sites, giving $|X| \le C(1+r)^4 d_r(X)$. (2) If $x \in X$ and $X$ has anchor $o \in X$, then $\|o - x\|_\infty \le \operatorname{diam}(X) \le (2r + 1)d_r(X)$, giving at most $(2(2r+1)d_r(X) + 1)^4 \le C(1+r)^4 d_r(X)^4$ possible anchors $o$ (or $C L^4 (1+M_f)^4 d_{M_f}(X)^4$ fine anchors hitting a coarse site), and $d^4 \le (4/\Delta a)^4 e^{\Delta a \cdot d}$ absorbs the polynomial factor. $\square$
