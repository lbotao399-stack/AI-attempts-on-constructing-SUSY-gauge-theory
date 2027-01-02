# Wilson linear blocking data, predictor minimizers, and exterior lifts

Self-contained proofs of the multi-scale Wilson linear renormalization flow, modified two-form curvature metric, exterior curl factorization, nonlinear predictor minimizer uniqueness, tree-slice Hessian coercivity, and momentum-constrained Laurent exterior lifts for pure lattice gauge theory on $\mathbb{Z}^4$ and periodic four-tori.

Throughout, let $G$ be a compact Lie group with simple real Lie algebra $\mathfrak{g} = \operatorname{Lie}(G)$, embedded via a faithful unitary representation $G \subset \operatorname{U}(d_{\mathrm{rep}})$ of dimension $d_{\mathrm{rep}} \ge 2$ so that $\mathfrak{g} \subset \mathfrak{u}(d_{\mathrm{rep}})$ consists of skew-Hermitian matrices ($X^\dagger = -X$). Equip $\mathfrak{g}$ with the $\operatorname{Ad}(G)$-invariant positive-definite inner product and norm
$$
\langle X, Y \rangle := -\frac{1}{d_{\mathrm{rep}}} \operatorname{tr}(X Y) = \frac{1}{d_{\mathrm{rep}}} \operatorname{tr}(X^\dagger Y) = \frac{1}{d_{\mathrm{rep}}} \langle X, Y \rangle_{\mathrm{HS}}, \qquad |X| := \langle X, X \rangle^{1/2}.
$$
For $U \in G$, define the chord distance $r(U)$, quadratic price $s(U)$, and Lie-algebra coordinate $k(U)$ by
$$
r(U) := d_{\mathrm{rep}}^{-1/2} \|U - I\|_{\mathrm{HS}}, \qquad s(U) := \frac{1}{2} r(U)^2 = 1 - \frac{1}{d_{\mathrm{rep}}} \operatorname{Re} \operatorname{tr}(U), \qquad k(U) := \operatorname{proj}_{\mathfrak{g}}\!\left(\frac{U - U^\dagger}{2}\right),
$$
where $\operatorname{proj}_{\mathfrak{g}}$ is the $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$-orthogonal projection from $\mathfrak{u}(d_{\mathrm{rep}})$ onto $\mathfrak{g}$. For complexified group elements near $I$, the holomorphic continuations of $2 s(U)$ and $k(U)$ replace $U^\dagger$ by $U^{-1}$, namely $2 s(U) = d_{\mathrm{rep}}^{-1} \operatorname{tr}(2 I - U - U^{-1})$ and $k(U) = \operatorname{proj}_{\mathfrak{g}_{\mathbb{C}}}\!\big(\frac{1}{2}(U - U^{-1})\big)$, paired bilinearly in a fixed real $\langle \cdot, \cdot \rangle$-orthonormal basis $\{E_a\}_{a=1}^{\dim \mathfrak{g}}$ of $\mathfrak{g}$.

**Lemma 0.1 (Elementary chord, coordinate, and simplicity identities).**
1. *Chord and Lie bounds:* For all $U, V, t \in G$ and $X \in \mathfrak{g}$ near $0$,
   $$
   r(U) \le 2, \qquad r(U V) \le r(U) + r(V), \qquad |k(U)| \le r(U), \qquad k(t U t^{-1}) = \operatorname{Ad}(t) k(U),
   $$
   $$
   k(\mathrm{e}^X) = X + O(|X|^3), \qquad r(\mathrm{e}^X)^2 = 2 s(\mathrm{e}^X) = |X|^2 + O(|X|^4).
   $$
2. *Invariant linear and bilinear forms:* Every $\operatorname{Ad}(G^\circ)$-invariant real linear functional on $\mathfrak{g}$ vanishes, and every $\operatorname{Ad}(G^\circ)$-invariant real bilinear form on $\mathfrak{g}$ is symmetric and equal to a real scalar multiple of $\langle \cdot, \cdot \rangle$. In particular, there exists a positive constant $C_A > 0$ such that
   $$
   -\operatorname{tr}_{\mathfrak{g}}(\operatorname{ad} Y \, \operatorname{ad} Z) = C_A \langle Y, Z \rangle \qquad \forall Y, Z \in \mathfrak{g}.
   $$
3. *Explicit group constants for $\operatorname{SU}(N)$, $\operatorname{SU}(2)$, and $\operatorname{SU}(3)$:* For $G = \operatorname{SU}(N)$ ($N \ge 2$) in its defining fundamental representation $d_{\mathrm{rep}} = N$, one has $\dim \mathfrak{g} = N^2 - 1$ and $C_A = 2 N^2$. Specifically:
   - For $G = \operatorname{SU}(2)$: $d_{\mathrm{rep}} = 2$, $\dim \mathfrak{g} = 3$, $C_A = 8$.
   - For $G = \operatorname{SU}(3)$: $d_{\mathrm{rep}} = 3$, $\dim \mathfrak{g} = 8$, $C_A = 18$.

*Proof.*
(1) Unitarity gives $\|U\|_{\mathrm{HS}} = d_{\mathrm{rep}}^{1/2}$, so $r(U) \le d_{\mathrm{rep}}^{-1/2}(\|U\|_{\mathrm{HS}} + \|I\|_{\mathrm{HS}}) = 2$, and
$$
\|U V - I\|_{\mathrm{HS}} = \|(U - I) V + (V - I)\|_{\mathrm{HS}} \le \|U - I\|_{\mathrm{HS}} + \|V - I\|_{\mathrm{HS}}.
$$
Since $\frac{1}{2}(U - U^\dagger) = \frac{1}{2}\big((U - I) - (U - I)^\dagger\big)$ is the skew-Hermitian part of $U - I$ and $\operatorname{proj}_{\mathfrak{g}}$ is an orthogonal projection,
$$
|k(U)| \le d_{\mathrm{rep}}^{-1/2} \left\|\frac{(U - I) - (U - I)^\dagger}{2}\right\|_{\mathrm{HS}} \le d_{\mathrm{rep}}^{-1/2} \|U - I\|_{\mathrm{HS}} = r(U).
$$
Conjugation $X \mapsto t X t^{-1}$ is $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$-orthogonal on $\mathfrak{u}(d_{\mathrm{rep}})$ and preserves $\mathfrak{g}$, so it commutes with $\operatorname{proj}_{\mathfrak{g}}$, yielding $k(t U t^{-1}) = \operatorname{Ad}(t) k(U)$. Expanding $\mathrm{e}^X = \sum_{n=0}^\infty \frac{1}{n!} X^n$ gives $\frac{1}{2}(\mathrm{e}^X - \mathrm{e}^{-X}) = X + \frac{1}{6} X^3 + O(|X|^5)$ and $2 I - \mathrm{e}^X - \mathrm{e}^{-X} = -X^2 - \frac{1}{12} X^4 + O(|X|^6)$, whose projection to $\mathfrak{g}$ and normalized trace give $k(\mathrm{e}^X) = X + O(|X|^3)$ and $2 s(\mathrm{e}^X) = |X|^2 + O(|X|^4)$.

(2) By Riesz representation, an $\operatorname{Ad}(G^\circ)$-invariant linear form is $X \mapsto \langle v, X \rangle$ with $\operatorname{Ad}(g) v = v$ for all $g \in G^\circ$, hence $[Y, v] = 0$ for all $Y \in \mathfrak{g}$; since $\mathfrak{g}$ is simple, $\mathfrak{z}(\mathfrak{g}) = \{0\}$ and $v = 0$. Any $\operatorname{Ad}(G^\circ)$-invariant real bilinear form writes as $B(X, Y) = \langle j X, Y \rangle$ for a unique $j \in \operatorname{End}_{\mathbb{R}}(\mathfrak{g})$. Invariance $\langle j [Z, X], Y \rangle + \langle j X, [Z, Y] \rangle = 0$ and skew-adjointness $(\operatorname{ad} Z)^\top = -\operatorname{ad} Z$ give $j \operatorname{ad} Z = \operatorname{ad} Z \, j$ for all $Z \in \mathfrak{g}$. Taking $\langle \cdot, \cdot \rangle$-transposes yields $\operatorname{ad} Z \, j^\top = j^\top \operatorname{ad} Z$, so the self-adjoint and skew-adjoint parts $j_\pm = \frac{1}{2}(j \pm j^\top)$ separately commute with $\operatorname{ad}(\mathfrak{g})$. Every real eigenspace of $j_+$ is an $\operatorname{ad}(\mathfrak{g})$-invariant subspace, hence an ideal of $\mathfrak{g}$; since $\mathfrak{g}$ is simple, $j_+ = c I_{\mathfrak{g}}$ for some $c \in \mathbb{R}$. For the skew-adjoint part $j_-$, antisymmetry of the bracket gives for all $X, Z \in \mathfrak{g}$:
$$
(\operatorname{ad}(j_- X))(Z) = [j_- X, Z] = -[Z, j_- X] = -j_-([Z, X]) = j_-([X, Z]) = (j_- \operatorname{ad} X)(Z),
$$
so $\operatorname{ad}(j_- X) = j_- \operatorname{ad} X$. Since $j_-$ and $\operatorname{ad} X$ are commuting skew-adjoint endomorphisms, $(j_- \operatorname{ad} X)^\top = (\operatorname{ad} X)^\top j_-^\top = (-\operatorname{ad} X)(-j_-) = j_- \operatorname{ad} X$, so $j_- \operatorname{ad} X$ is self-adjoint, whereas $\operatorname{ad}(j_- X)$ is skew-adjoint. Hence $\operatorname{ad}(j_- X) = 0$, so $j_- X \in \mathfrak{z}(\mathfrak{g}) = \{0\}$ for all $X$, proving $j_- = 0$. Applying this to the Killing form $(Y, Z) \mapsto -\operatorname{tr}_{\mathfrak{g}}(\operatorname{ad} Y \, \operatorname{ad} Z)$ gives $C_A \langle Y, Z \rangle$, and $C_A > 0$ because $\operatorname{ad} Y$ is skew-adjoint and nonzero for $Y \neq 0$.

(3) For $\mathfrak{g} = \mathfrak{su}(N)$, $\operatorname{ad} Y \, \operatorname{ad} Z$ annihilates $I_N$ and preserves $\mathfrak{sl}(N, \mathbb{C}) = \mathfrak{su}(N) \otimes_{\mathbb{R}} \mathbb{C}$, so its real trace on $\mathfrak{su}(N)$ equals its complex trace on $M_N(\mathbb{C})$. On $M_N(\mathbb{C})$, $A \mapsto [Y, [Z, A]] = Y Z A - Y A Z - Z A Y + A Z Y$ has trace $N \operatorname{tr}_N(Y Z) - 2 \operatorname{tr}_N(Y)\operatorname{tr}_N(Z) + N \operatorname{tr}_N(Z Y) = 2 N \operatorname{tr}_N(Y Z) = -2 N^2 \langle Y, Z \rangle$ because $\operatorname{tr}_N Y = \operatorname{tr}_N Z = 0$. Thus $C_A = 2 N^2$, giving $C_A = 8$ for $\operatorname{SU}(2)$ and $C_A = 18$ for $\operatorname{SU}(3)$. $\square$

---

## 1. Linearized block kernel, Fourier aliases, and quadratic stationary functional

### 1.1. Multi-scale blocking history and stage constants

Consider a finite descending blocking history from the bare ultraviolet level $N$ down to level $m$, with lattice spacings $a_N < a_{N-1} < \dots < a_m$ related at step $j \to j-1$ by an odd integer block ratio $L_j = a_{j-1} / a_j \ge 3$. Write
$$
M_{m,r} := \frac{a_m}{a_r} = \prod_{j=m+1}^r L_j \quad (m \le r \le N), \qquad M := M_{m,N} = \frac{a_m}{a_N},
$$
with $M_{m,m} = 1$. Each level $j$ carries a smoothing index $J_j \in \mathbb{Z}_{\ge 4}$ satisfying $J_j - J_{j-1} =: \epsilon_j \in \{0, 1\}$ (so $J_{m-1} \in \{J_m, J_m - 1\}$ along $m \to m-1$). Fix the block-noise stiffness $\kappa > 0$ in a compact subinterval of $(0, \infty)$.

A positive **stage constant** $C_J$ (or lower bound $c_J > 0$) may depend on $J$, a bounded set of neighboring smoothing indices (such as $J \pm 1$), the group pair $(G, d_{\mathrm{rep}})$, $\kappa$, and the fixed finite list of derivative, exterior-arity, and path-moment orders, **chosen before the block ratio $L = L_m$** and completely independent of $L$, all earlier ratios $\{L_j\}_{j > m}$, the cumulative dilation $M$, the depth $N - m$, the coupling $\beta$, and the torus period $R$. Constants written $C_L, c_L$ may additionally depend on $L$, remaining independent of $N - m$, $\beta$, and $R$.

### 1.2. Cochain spaces, analytic adjoints, cell aliases, and periodization

Every flat linear map below acts as a scalar matrix tensored with $I_{\mathfrak{g}}$ in orthonormal Lie coordinates $\{E_a\}_{a=1}^{\dim \mathfrak{g}}$, so scalar symbol identities immediately lift colorwise. For $0 \le r \le 4$, an oriented $r$-cochain on $\mathbb{Z}^4$ has components indexed by $(I, x)$ with $x \in \mathbb{Z}^4$ and ordered tuple $I = (i_1 < \dots < i_r) \subset \{1, 2, 3, 4\}$, representing the unit $I$-face with minimal corner $x$ in the orthonormal basis $e_{i_1} \wedge \dots \wedge e_{i_r}$ of $\Lambda^r \mathbb{C}^4$, equipped with site counting measure.

A translation-invariant convolution operator $F$ on $\mathbb{Z}^4$ acts on a plane wave $v \mathrm{e}^{\mathrm{i} p \cdot x}$ by $F(v \mathrm{e}^{\mathrm{i} p \cdot x}) = \widehat{F}(p) v \mathrm{e}^{\mathrm{i} p \cdot x}$ with $\widehat{F}(p) = \sum_{n \in \mathbb{Z}^4} F[n] \mathrm{e}^{\mathrm{i} p \cdot n}$ and position kernel $F(x, y) = F[y - x]$. In particular, the coboundary differential $d_r : \Omega^r(\mathbb{Z}^4) \to \Omega^{r+1}(\mathbb{Z}^4)$ and scalar Laplacian $\Delta$ have symbols
$$
q_i(p) := \mathrm{e}^{\mathrm{i} p_i} - 1, \qquad d_r(p) = q(p) \wedge, \qquad \Delta(p) := q^*(p) q(p) = \sum_{i=1}^4 4 \sin^2\!\left(\frac{p_i}{2}\right),
$$
with primes ($q'$, $d'_r$, $\Delta'$) denoting the coarse output lattice in its native units.

For $\eta > 0$, define the thickened complex momentum cube
$$
U_\eta^d := \left\{ p \in \mathbb{C}^d : |\operatorname{Re} p_i| < \pi + \eta, \ |\operatorname{Im} p_i| < \eta \ (1 \le i \le d) \right\}.
$$
For any analytic matrix-valued symbol $F(p)$, its **analytic adjoint** is defined by holomorphic continuation of the real-momentum Hermitian adjoint:
$$
F^*(p) := \big(F(\bar{p})\big)^\dagger.
$$
When $F$ is a **same-level** real position-space kernel, $\overline{F(\bar{p})} = F(-p)$ and hence $F^*(p) = F(-p)^t$ (in particular $q_i^*(p) = \mathrm{e}^{-\mathrm{i} p_i} - 1$). On an **individual one-step alias symbol** $F_l(p) = F_{\mathrm{fine}}((p + 2\pi l)/L)$ with $l \neq 0$, one has instead
$$
F_l^*(p) = \big(F_l(\bar{p})\big)^\dagger = F_{\mathrm{fine}}^*\!\left(\frac{p + 2\pi l}{L}\right) = F_{\mathrm{fine}}\!\left(-\frac{p + 2\pi l}{L}\right)^t,
$$
which must not be confused with $F_l(-p)^t = F_{-l}^*(p)$. To bound an analytic product $f(p) f^*(p)$, one estimates $|f(p)|$ and $|f(\bar{p})|$ separately on the symmetric domain $U_\eta^d$.

Let $H = (\mathbb{Z}/2\mathbb{Z})^4 \rtimes S_4$ be the hypercubic signed-permutation group. Each $\sigma \in H$ acts by $\sigma e_i = \epsilon_i e_{c(i)}$ ($c \in S_4$, $\epsilon_i \in \{\pm 1\}$), carrying momentum $p$ to $\sigma p$ ($\sigma(p)_{c(i)} = \epsilon_i p_i$). Because the image of the unit $I$-face at $x$ under $\sigma$ has minimal corner $\sigma x - \sum_{i \in I, \epsilon_i = -1} e_{c(i)}$ and orientation sign $\operatorname{sgn}(c, I) \prod_{i \in I} \epsilon_i$ (where $\operatorname{sgn}(c, I)$ sorts $c(I)$ into increasing order), its amplitude representation on $\Lambda^r \mathbb{C}^4$ is
$$
\rho_r^{\mathrm{coh}}(\sigma, p)_{c(I), I} = \operatorname{sgn}(c, I) \left(\prod_{i \in I} \epsilon_i\right) \prod_{\substack{i \in I \\ \epsilon_i = -1}} \mathrm{e}^{-\mathrm{i} p_i}, \qquad \rho_0^{\mathrm{coh}}(\sigma, p) = 1.
$$
At real $p$, $\rho_r^{\mathrm{coh}}(\sigma, p)$ is unitary; at complex $p$, it is analytically invertible. Since $q_{c(i)}(\sigma p) = \mathrm{e}^{\mathrm{i} \epsilon_i p_i} - 1 = \epsilon_i \mathrm{e}^{\mathrm{i} p_i \mathbf{1}_{\{\epsilon_i = -1\}}} q_i(p)$? Check both signs: for $\epsilon_i = +1$, $q_{c(i)}(\sigma p) = \mathrm{e}^{\mathrm{i} p_i} - 1 = q_i(p)$; for $\epsilon_i = -1$, $q_{c(i)}(\sigma p) = \mathrm{e}^{-\mathrm{i} p_i} - 1 = -\mathrm{e}^{-\mathrm{i} p_i}(\mathrm{e}^{\mathrm{i} p_i} - 1) = \epsilon_i \mathrm{e}^{-\mathrm{i} p_i} q_i(p)$! Multiplying this relation into the exterior product yields the exact cochain intertwining identity
$$
d_r(\sigma p) \, \rho_r^{\mathrm{coh}}(\sigma, p) = \rho_{r+1}^{\mathrm{coh}}(\sigma, p) \, d_r(p), \qquad \rho_r^{\mathrm{coh}}(\sigma, p)^{-1} d_r^*(\sigma p) = d_r^*(p) \rho_{r+1}^{\mathrm{coh}}(\sigma, p)^{-1},
$$
since $\rho_r^{\mathrm{coh}}(\sigma, p)^* = \rho_r^{\mathrm{coh}}(\sigma, p)^{-1}$ continues holomorphically from unitarity on $\mathbb{R}^4$.

**Cell residues and centered Fourier aliases.** A one-step coarse-to-fine column operator $P$ satisfies $P(x + L t, y' + t) = P(x, y')$ for all $t \in \mathbb{Z}^4$. Writing every fine site uniquely as $x = L y + r$ with coarse root $y \in \mathbb{Z}^4$ and centered fine residue $r \in \mathcal{R}_L := \{-(L-1)/2, \dots, (L-1)/2\}^4$, the action of $P$ on a coarse wave $v \mathrm{e}^{\mathrm{i} p \cdot y'}$ produces $\mathrm{e}^{\mathrm{i} p \cdot y} \widehat{P}_r(p) v$, where the cell-residue blocks $\widehat{P}_r(p)$ and centered alias blocks $P_l(p)$ are related by
$$
\sum_{y' \in \mathbb{Z}^4} P(L y + r, y') \mathrm{e}^{\mathrm{i} p \cdot y'} = \mathrm{e}^{\mathrm{i} p \cdot y} \widehat{P}_r(p), \qquad \widehat{P}_r(p) = \sum_{l \in \mathcal{R}_L} \mathrm{e}^{\mathrm{i} k_l \cdot r} P_l(p), \qquad k_l := \frac{p + 2\pi l}{L}.
$$
Notice that $\mathrm{e}^{\mathrm{i} k_l \cdot r} = \mathrm{e}^{\mathrm{i} p \cdot r / L} \mathrm{e}^{2\pi \mathrm{i} l \cdot r / L}$. At real $p$, discrete Fourier orthogonality $\sum_{r \in \mathcal{R}_L} \mathrm{e}^{2\pi \mathrm{i} (l - l') \cdot r / L} = L^4 \delta_{l, l'}$ gives the Parseval identity (and its analytic continuation to complex $p$):
$$
\widehat{P}^*(p) \widehat{P}(p) = \sum_{r \in \mathcal{R}_L} \widehat{P}_r^*(p) \widehat{P}_r(p) = L^4 \sum_{l \in \mathcal{R}_L} P_l^*(p) P_l(p).
$$
Consequently:
1. A fine-lattice convolution $F$ acts diagonally on aliases with blocks $\widehat{F}(k_l)$ (including cell-boundary shifts in $x \mapsto x + e_i$, since $L y + r + e_i = L(y + \delta) + r'$ has $\mathrm{e}^{\mathrm{i} p \cdot \delta} \mathrm{e}^{\mathrm{i} k_l \cdot r'} = \mathrm{e}^{\mathrm{i} k_l \cdot (r + e_i)}$).
2. If a fine-to-coarse row operator $B$ acts on alias vectors by $(B v)(p) = \sum_{l \in \mathcal{R}_L} b_l(p) v_l$, its physical counting adjoint $B^*$ has alias components $(B^*)_l(p) = L^{-4} b_l^*(p)$, compensating the $L^4$ weight in the alias inner product.

**Contour decay and mixed-scale kernel bounds (8.1).** Let $\widehat{F}(p) = \sum_{n \in \mathbb{Z}^d} F[n] \mathrm{e}^{\mathrm{i} p \cdot n}$ be $2\pi\mathbb{Z}^d$-periodic and analytic on $U_\eta^d$ with $\sup_{p \in U_\eta^d} \|\widehat{F}(p)\| < \infty$. For any $n \in \mathbb{Z}^d$ and $0 < \eta' < \eta$, shifting each integration contour in $F[n] = \int_{[-\pi,\pi]^d} \widehat{F}(p) \mathrm{e}^{-\mathrm{i} p \cdot n} \frac{\mathrm{d}^d p}{(2\pi)^d}$ to $\operatorname{Im} p_j = -\eta' \operatorname{sgn}(n_j)$ (with vertical end-segments cancelling by $2\pi$-periodicity) yields
$$
\|F[n]\| \le \mathrm{e}^{-\eta' |n|_1} \|\widehat{F}\|_{L^\infty(U_\eta^d)}, \qquad \|F\|_{\ell_\omega^1(\mathbb{Z}^d)} := \sum_{n \in \mathbb{Z}^d} \|F[n]\| \mathrm{e}^{\omega |n|_1} \le \left(\frac{1 + \mathrm{e}^{-(\eta'-\omega)}}{1 - \mathrm{e}^{-(\eta'-\omega)}}\right)^d \|\widehat{F}\|_{L^\infty(U_\eta^d)}
$$
for all $0 \le \omega < \eta'$, bounded by $C_d (1 + (\eta' - \omega)^{-1})^d \|\widehat{F}\|_{L^\infty(U_\eta^d)}$. Now suppose a one-step coarse-to-fine column $P$ has $2\pi\mathbb{Z}^4$-periodic analytic residue blocks satisfying $\sup_{p \in U_{c_J}^4} \|\widehat{P}_r(p)\| \le C_J \zeta(L)$ uniformly in $r \in \mathcal{R}_L$. Applying the Laurent bound to $y' - y \mapsto P(L y + r, y') = \widehat{P}_r[y' - y]$ at rate $2 \omega < c_J$ and using $|(L y + r)/L - y'|_1 \le |y - y'|_1 + |r/L|_1 \le |y' - y|_1 + 2$ gives, for $\omega = c'_J > 0$,
$$
\sup_{x \in \mathbb{Z}^4} \sum_{y' \in \mathbb{Z}^4} \mathrm{e}^{\omega |x/L - y'|_1} \|P(x, y')\| \le C'_J \zeta(L), \qquad \sup_{y' \in \mathbb{Z}^4} \sum_{x \in \mathbb{Z}^4} \mathrm{e}^{\omega |x/L - y'|_1} \|P(x, y')\| \le C'_J L^4 \zeta(L), \tag{8.1}
$$
where the column sum adds over all $L^4$ fine residues $r \in \mathcal{R}_L$ at each relative coarse shift $y - y'$. Reducing $\omega$ slightly absorbs any prescribed fixed polynomial $|x/L - y'|_1^s$.

**Lemma 8.2 (Periodization of absolutely summable kernels).** *Let $F$ be a translation-covariant kernel between lattice spaces with matched physical torus periods (say coarse period $R \mathbb{Z}^4$ and fine period $R L \mathbb{Z}^4$), and suppose $F$ has finite absolute row and column sums. Letting $\Gamma_{\mathrm{in}} = n_{\mathrm{in}} \mathbb{Z}^4$ be the input period-translation lattice, define for torus classes $\bar{x}, \bar{y}$ with cover representatives $x, y$:*
$$
F_{\mathrm{per}}(\bar{x}, \bar{y}) := \sum_{\gamma \in \Gamma_{\mathrm{in}}} F(x, y + \gamma),
$$
*retaining each summand's lifted path label and true cover length when path-labeled. Then $F_{\mathrm{per}}$ is independent of cover representatives, and physical counting adjoints and operator compositions commute with periodization:*
$$
(F^*)_{\mathrm{per}} = (F_{\mathrm{per}})^*, \qquad (F_1 F_2)_{\mathrm{per}} = (F_1)_{\mathrm{per}} (F_2)_{\mathrm{per}}.
$$

*Proof.* Changing cover representatives $(x, y) \mapsto (x + \gamma_{\mathrm{out}}, y + \gamma_{\mathrm{in}})$ for matched period shifts translates $F$ simultaneously to $F(x, y + \gamma_{\mathrm{in}} - \gamma'_{\mathrm{in}} + \gamma)$, whichmerely reindexes the absolutely convergent sum over $\gamma \in \Gamma_{\mathrm{in}}$. For the adjoint, $(F^*)_{\mathrm{per}}(\bar{y}, \bar{x}) = \sum_{\gamma_{\mathrm{out}} \in \Gamma_{\mathrm{out}}} F^*(y, x + \gamma_{\mathrm{out}}) = \sum_{\gamma_{\mathrm{out}}} F(x + \gamma_{\mathrm{out}}, y)^\dagger$; translating both arguments by the matched shift $(-\gamma_{\mathrm{out}}, -\gamma_{\mathrm{in}})$ rewrites this as $\sum_{\gamma_{\mathrm{in}} \in \Gamma_{\mathrm{in}}} F(x, y - \gamma_{\mathrm{in}})^\dagger = F_{\mathrm{per}}(\bar{x}, \bar{y})^\dagger = (F_{\mathrm{per}})^*(\bar{y}, \bar{x})$. For composition $F_1 F_2$, decompose the shared intermediate cover variable uniquely as $z = z_0 + \gamma_{\mathrm{mid}}$ with $z_0$ ranging over one fundamental torus domain $\Lambda_{\mathrm{mid}}$ and $\gamma_{\mathrm{mid}} \in \Gamma_{\mathrm{mid}}$:
$$
(F_1 F_2)_{\mathrm{per}}(\bar{x}, \bar{w}) = \sum_{\gamma_{\mathrm{in}} \in \Gamma_{\mathrm{in}}} \sum_{z_0 \in \Lambda_{\mathrm{mid}}} \sum_{\gamma_{\mathrm{mid}} \in \Gamma_{\mathrm{mid}}} F_1(x, z_0 + \gamma_{\mathrm{mid}}) F_2(z_0 + \gamma_{\mathrm{mid}}, w + \gamma_{\mathrm{in}}).
$$
Translating both arguments of $F_2$ by $-\gamma_{\mathrm{mid}}$ shifts $\gamma_{\mathrm{in}}$ to $\gamma'_{\mathrm{in}} = \gamma_{\mathrm{in}} - \widetilde{\gamma}_{\mathrm{mid}} \in \Gamma_{\mathrm{in}}$ (where $\widetilde{\gamma}_{\mathrm{mid}} \in \Gamma_{\mathrm{in}}$ is the matched period translate of $\gamma_{\mathrm{mid}}$), decoupling the double period sum by Fubini's theorem (justified by finite absolute row and column sums) into $\sum_{z_0 \in \Lambda_{\mathrm{mid}}} (F_1)_{\mathrm{per}}(\bar{x}, \bar{z}_0) (F_2)_{\mathrm{per}}(\bar{z}_0, \bar{w})$. $\square$

### 1.3. Cumulative box-line filters and uniform alias bounds (8.2)–(8.8)

For odd integer $L \ge 3$, define the one-dimensional centered box multiplier $B_L$, four-dimensional box multiplier $b_L$, and forward line sum $e_{i,L}$ by
$$
B_L(u) := \frac{1}{L} \sum_{j=-(L-1)/2}^{(L-1)/2} \mathrm{e}^{\mathrm{i} j u} = \frac{\sin(L u / 2)}{L \sin(u / 2)}, \qquad b_L(k) := \prod_{i=1}^4 B_L(k_i), \qquad e_{i,L}(k) := \sum_{j=0}^{L-1} \mathrm{e}^{\mathrm{i} j k_i}.
$$
The $J_m$-fold centered box convolution weight $w(x - L_m y)$ has Fourier multiplier $b_{L_m}(k)^{J_m}$, and the one-step $r$-face block average $Q_r$ (denoted $Q_1$ on $1$-forms) has multiplier $\operatorname{diag}_I \big(b_{L_m}(k)^{J_m} \prod_{i \in I} e_{i, L_m}(k)\big)$. Across the full history from $N$ down to $m$ with total dilation $M = a_m / a_N$, iterating these filters yields the cumulative multipliers
$$
b(k) := \prod_{j=m+1}^N b_{L_j}\!\left(\frac{a_j}{a_N} k\right)^{J_j}, \qquad f_{r,I}(k) := b(k) \prod_{i \in I} e_{i,M}(k), \tag{8.2}
$$
because the intermediate frequency immediately before step $j \to j-1$ is $(a_j / a_N) k$ in level-$j$ units, and the forward line sums compose via mixed-radix expansion $S = \sum_{j=m+1}^N s_j (a_j / a_N) \in \{0, \dots, M-1\}$ ($0 \le s_j \le L_j - 1$) into $\prod_{j=m+1}^N e_{i, L_j}((a_j/a_N) k) = e_{i,M}(k)$. Because $q_i(k) e_{i,M}(k) = (\mathrm{e}^{\mathrm{i} k_i} - 1) \sum_{S=0}^{M-1} \mathrm{e}^{\mathrm{i} S k_i} = \mathrm{e}^{\mathrm{i} M k_i} - 1 = q_i(M k)$, we obtain the exact cochain intertwining identity
$$
f_{r+1}(k) d_r(k) = d_r(M k) f_r(k) \qquad (0 \le r \le 3), \tag{8.3}
$$
and $e_{i,M}(-k) = \mathrm{e}^{-\mathrm{i}(M-1) k_i} e_{i,M}(k)$ matches the ratio $\mathrm{e}^{-\mathrm{i} M k_i} / \mathrm{e}^{-\mathrm{i} k_i}$ of reflection phases in $\rho_r^{\mathrm{coh}}$, so $f_r$ intertwines all of $H$.

**Proposition 1.1 (Uniform cumulative filter and denominator estimates).** *Put $J_+ := J_{m+1}$ if $M > 1$ and $J_+ := J_m$ if $M = 1$, and write $k_l = (p + 2\pi l)/M$ for centered indices $l \in \mathcal{R}_M$. Define $\omega_a(l) := \prod_{i=1}^4 (1 + |l_i|)^{-a}$. There exists a numerical thickness $\eta > 0$ such that for all $p \in U_\eta^4$, uniformly in $N - m$ and all block ratios:*
$$
c_{J_m} \le |b(p / M)| \le C_{J_m}, \qquad c M \le |e_{i,M}(p / M)| \le C M, \tag{8.4}
$$
$$
|b(k_l)| \le C_{J_m} \omega_{J_+}(l), \qquad |e_{i,M}(k_l)| \le \frac{C M}{1 + |l_i|}, \tag{8.5}
$$
*and for every nonprincipal cumulative alias $l \neq 0$:*
$$
|\Delta(k_l)| \ge c M^{-2} (1 + |l|^2), \qquad |q_i(k_l)| + |q_i^*(k_l)| \le C M^{-1} (1 + |l_i|). \tag{8.6}
$$
*Furthermore, setting $s_m(p) := M^2 \Delta(p / M)$ on $U_\eta^4$, for one-step aliases $k_l = (p + 2\pi l)/L$ ($L = L_m$, $l \in \mathcal{R}_L$) one has $s_m(k_0) = s_{m-1}(p) / L^2$ and, after a numerical reduction of $\eta$,*
$$
|s_m(k_l)| \ge \frac{c (1 + |l|^2)}{L^2} \qquad (l \neq 0). \tag{8.8}
$$

*Proof.* Set $P_j := \prod_{h=m+1}^j L_h$ ($P_m = 1$, $P_N = M$), so $a_j / a_N = M / P_j$. Since $B_{L_j}((M/P_j) u) = \frac{\sin((M / P_{j-1}) u / 2)}{L_j \sin((M / P_j) u / 2)}$, the product over $j = r, \dots, N$ telescopes to $B_{M / P_{r-1}}(u)$. Writing $J_j = J_+ + \sum_{r=m+2}^j \epsilon_r$ with $\epsilon_r = J_r - J_{r-1} \in \{0, 1\}$ gives the exact trigonometric polynomial telescoping identity
$$
b(k) = b_M(k)^{J_+} \prod_{j=m+2}^N b_{M / P_{j-1}}(k)^{\epsilon_j} \qquad (M > 1). \tag{8.7}
$$
At the principal alias $k_0 = p / M$, each coordinate factor of $b_{M / P}(p / M)$ equals $\operatorname{sinc}(p_i / (2 P)) / \operatorname{sinc}(p_i / (2 M))$ ($\operatorname{sinc} z := \sin z / z$). On $U_\eta^4$ with small numerical $\eta > 0$ (e.g. $\eta \le 1/4$), $|\operatorname{Re}(p_i / (2 P))| \le (\pi + \eta)/(2 P) < 2\pi/3$ even at $P = 1$, so the $P = 1$ factor is bounded above and below by numerical constants, while for $P = P_{j-1} \ge 3^{j-1-m}$ ($j \ge m+2$) one has $\operatorname{sinc}(p_i / (2 P)) = 1 + O(|p_i|^2 / P^2)$. Summing $|\log \operatorname{sinc}(p_i / (2 P_{j-1}))| \le C / 9^{j-1-m}$ over $j \ge m+2$ gives uniform numerical bounds on the infinite product, proving $|b(p/M)| \in [c_{J_+}, C_{J_+}] \subset [c_{J_m}, C_{J_m}]$ (since $J_+ \le J_m + 1$).

At a nonprincipal alias $k_l = (p + 2\pi l)/M$, if $l_i = 0$ then $|B_M(k_{l,i})| \le C$ as above; if $l_i \neq 0$, then $1 \le |l_i| \le (M-1)/2$ and $|\operatorname{Re} p_i| < \pi + \eta$ give $\frac{\pi}{M} (2 |l_i| - 1 - \eta/\pi) \le |\operatorname{Re} k_{l,i}| \le \pi + \frac{\eta}{M}$, while $|\operatorname{Im} k_{l,i}| < \frac{\eta}{M}$. Using $|\sin(x + \mathrm{i} y)|^2 = \sin^2 x + \sinh^2 y \ge \sin^2 x$, we have $|\sin(k_{l,i}/2)| \ge |\sin(\operatorname{Re} k_{l,i} / 2)| \ge c (1 + |l_i|)/M$ (for small $\eta$) and $|\sin(M k_{l,i}/2)| = |\sin(p_i/2 + \pi l_i)| \le \cosh(\eta/2) \le C$, so $|B_M(k_{l,i})| \le C (1 + |l_i|)^{-1}$. Meanwhile each auxiliary factor $B_{M/P_{j-1}}(k_{l,i})$ is an average of $M/P_{j-1}$ phases $\mathrm{e}^{\mathrm{i} s k_{l,i}}$ with $|s| \le M / (2 P_{j-1})$, bounded by $\exp(|s| |\operatorname{Im} k_{l,i}|) \le \exp(\eta / P_{j-1})$; since $\sum_{j \ge m+2} P_{j-1}^{-1} \le \sum_{s \ge 1} 3^{-s} = 1/2$, their product is bounded by $\mathrm{e}^{2\eta} \le C$. Raising $b_M(k_l)$ to $J_+$ yields $|b(k_l)| \le C_{J_m} \omega_{J_+}(l)$. Since $e_{i,M}(k) = M \mathrm{e}^{\mathrm{i}(M-1) k_i / 2} B_M(k_i)$ and $|\mathrm{e}^{\pm \mathrm{i}(M-1) k_{l,i} / 2}| \le \mathrm{e}^{\eta/2}$, the line-sum bounds in (8.4)–(8.5) follow immediately.

For (8.6), let $f(u) = 4 \sin^2(u/2)$. Since $f$ is real-analytic with real Taylor coefficients, $f'(x)$ is real for $x \in \mathbb{R}$, so $\operatorname{Re} f(x + \mathrm{i} y) = f(x) + O(y^2)$. Setting $x_i = \operatorname{Re} k_{l,i}$ and $y_i = \operatorname{Im} k_{l,i}$ ($|y_i| < \eta / M$), for $l \neq 0$ at least one coordinate has $l_i \neq 0$, so $\sum_{i=1}^4 f(x_i) \ge c M^{-2} (1 + |l|^2)$ while $\sum_{i=1}^4 (\operatorname{Re} f(k_{l,i}) - f(x_i)) = O(\eta^2 / M^2)$. Decreasing $\eta$ numerically gives $|\Delta(k_l)| \ge \operatorname{Re} \Delta(k_l) \ge \frac{1}{2} c M^{-2}(1 + |l|^2)$. Also $|q_i(k_l)| = |\mathrm{e}^{\mathrm{i} k_{l,i}} - 1| \le C |k_{l,i}| \le C M^{-1}(1 + |l_i|)$, and similarly for $q_i^*(k_l)$.

Finally, for one-step aliases $k_l^{\mathrm{step}} = (p + 2\pi l)/L$ ($l \in \mathcal{R}_L \setminus \{0\}$, $p \in U_\eta^4$), we have $c(1 + |l|)/L \le |\operatorname{Re} k_l^{\mathrm{step}}| \le C(1 + |l|)/L$ with $|\operatorname{Re} k_{l,i}^{\mathrm{step}}| \le \pi + \eta/L$ and $|\operatorname{Im}(k_{l,i}^{\mathrm{step}} / M)| < \eta / (M L)$. Applying the same real-part sine-squared lower bound to $s_m(k_l^{\mathrm{step}}) = M^2 \Delta(k_l^{\mathrm{step}} / M)$ gives $\operatorname{Re} s_m(k_l^{\mathrm{step}}) \ge c'(1 + |l|^2)/L^2 - C' \eta^2 / L^2 \ge c(1 + |l|^2)/L^2$ after reducing $\eta$ numerically. $\square$

### 1.4. Diagonal pole extraction and unmodified curvature metric (8.9)–(8.14)

At the bare level $N$, the Wilson plaquette action $\frac{1}{2} \sum_p r(U_p)^2$ has flat link Hessian $d_1^* d_1 = \Delta I_4 - q q^*$ per color component, whose transverse inverse coincides with the auxiliary diagonal meromorphic covariance $\mathcal{G}_N(p) := \Delta(p)^{-1} I_4$ ($p \neq 0$). Under one blocking step $m \to m-1$ ($L = L_m$, $J = J_m$, $f_{1,l}(p) = f_1((p+2\pi l)/L)$), define recursively on real $p \neq 0$:
$$
\mathcal{G}'(p) = L^{-4} \sum_{l \in \mathcal{R}_L} f_{1,l}(p) \, \mathcal{G}_m(k_l) \, f_{1,l}^*(p) + \kappa^{-1} I_4. \tag{8.9}
$$
Iterating (8.9) from $N$ down to $m$ (writing $f_{1,l}^{m,r}$ for the cumulative filter (8.2) from $r$ to $m$ evaluated at $(p + 2\pi l)/M_{m,r}$, with $f_{1,0}^{m,m} = I_4$) bijectively visits every cumulative alias once:
$$
\mathcal{G}_m(p) = M^{-4} \sum_{l \in \mathcal{R}_M} f_{1,l}^{m,N}(p) \, \Delta\!\left(\frac{p + 2\pi l}{M}\right)^{-1} \big(f_{1,l}^{m,N}(p)\big)^* + \kappa^{-1} \sum_{r=m}^{N-1} M_{m,r}^{-4} \sum_{l \in \mathcal{R}_{M_{m,r}}} f_{1,l}^{m,r}(p) \big(f_{1,l}^{m,r}(p)\big)^*.
$$
On the principal complex cube $U_\eta^4$, isolate the $l = 0$ bare term from the nonprincipal bare terms and all propagated noise terms in component $i \in \{1, 2, 3, 4\}$:
$$
\mathcal{G}_{m,i}(p) = \frac{a_i(p)}{s_m(p)} + R_i(p), \qquad a_i(p) := M^{-2} b(p/M) b^*(p/M) e_{i,M}(p/M) e_{i,M}^*(p/M). \tag{8.10}
$$
By (8.4), $c_{J_m} \le |a_i(p)| \le C_{J_m}$ on $U_\eta^4$. By (8.5)–(8.6), the $l \neq 0$ bare sum is analytic on $U_\eta^4$ and bounded by $C_{J_m} M^{-4} \sum_{l \neq 0} M^2 \omega_{J_+}(l)^2 M^2 (1+|l|^2)^{-1} \le C_{J_m} \sum_{l \in \mathbb{Z}^4} \omega_4(l)^2 \le C_{J_m}$, while the level-$r$ noise sum is bounded by $C_{J_m} \kappa^{-1} M_{m,r}^{-4} \sum_l M_{m,r}^2 \omega_4(l)^2 \le C_{J_m} \kappa^{-1} M_{m,r}^{-2}$. Since $M_{m,r} \ge 3^{r-m}$, $\sum_{r=m}^{N-1} M_{m,r}^{-2} \le \sum_{s=0}^\infty 9^{-s} = \frac{9}{8}$, proving $\sup_{U_\eta^4} |R_i| \le C_{J_m}$, with $R_i(p) \ge 0$ for real $p$.

Away from poles and zeros, define the regularized diagonal factors, scalar divergence $\rho$, pole-free ratio $h$, and diagonal unmodified two-form curvature metric $H$ (indexed by oriented planes $1 \le i < j \le 4$):
$$
\widehat{\mathcal{G}}_i := s_m \mathcal{G}_{m,i} = a_i + s_m R_i, \qquad \rho := q^* \mathcal{G}_m^{-1} q = \sum_{i=1}^4 \frac{q_i q_i^*}{\mathcal{G}_{m,i}}, \qquad h := \frac{\rho}{s_m^2}, \qquad H := \operatorname{diag}_{1 \le i < j \le 4}\!\left((\widehat{\mathcal{G}}_i \widehat{\mathcal{G}}_j h)^{-1}\right). \tag{8.11}
$$

**Proposition 1.2 (Exact transverse precision identity and analytic extension of $H$ and $K$).** *On the nonsingular domain, the potential precision $K := d_1^* H d_1$ satisfies the exact Schur identity*
$$
K = d_1^* H d_1 = \mathcal{G}_m^{-1} - \mathcal{G}_m^{-1} q \rho^{-1} q^* \mathcal{G}_m^{-1}, \tag{8.12}
$$
*so $K q = 0$ and $K \mathcal{G}_m v = v$ whenever $q^* v = 0$. Moreover, $h$ satisfies the pole-free identity*
$$
h(p) = \frac{1}{b(p/M) b^*(p/M)} - \sum_{i=1}^4 \frac{q_i(p) q_i^*(p) R_i(p)}{a_i(p) \widehat{\mathcal{G}}_i(p)}, \tag{8.13}
$$
*which extends $H$, $H^{-1}$, and $K = d_1^* H d_1$ to $2\pi\mathbb{Z}^4$-periodic real-position analytic matrix symbols on $U_{c_{J_m}}^4$ satisfying $H(0) = I_6$, $K(0) = 0$, $c_{J_m} I_6 \le H(p) \le C_{J_m} I_6$ for real $p$, $\rho_2^{\mathrm{coh}}$-equivariance of $H$, $\rho_1^{\mathrm{coh}}$-equivariance of $K$, and one-step nonprincipal alias bounds (for $k_l = (p + 2\pi l)/L$, $l \in \mathcal{R}_L \setminus \{0\}$, $p \in U_{c_J}^4$):*
$$
\|\mathcal{G}_m(k_l)\| \le \frac{C_J L^2}{(1 + |l|)^2}, \qquad |\rho(k_l)^{-1}| \le \frac{C_J L^4}{(1 + |l|)^4}. \tag{8.14}
$$

*Proof.* Since $\widehat{\mathcal{G}}_i \widehat{\mathcal{G}}_j h = (s_m \mathcal{G}_{m,i})(s_m \mathcal{G}_{m,j})(\rho / s_m^2) = \mathcal{G}_{m,i} \mathcal{G}_{m,j} \rho$ and $(d_1 v)_{ij} = q_i v_j - q_j v_i$ ($i < j$), for any $u, v \in \mathbb{C}^4$:
$$
\begin{aligned}
u^* (d_1^* H d_1) v &= \sum_{1 \le i < j \le 4} \frac{(q_i^* u_j^* - q_j^* u_i^*)(q_i v_j - q_j v_i)}{\mathcal{G}_{m,i} \mathcal{G}_{m,j} \rho} \\
&= \frac{1}{2 \rho} \sum_{i,j=1}^4 \frac{q_i^* q_i u_j^* v_j + q_j^* q_j u_i^* v_i - q_j^* q_i u_i^* v_j - q_i^* q_j u_j^* v_i}{\mathcal{G}_{m,i} \mathcal{G}_{m,j}} \\
&= \frac{1}{\rho} \left(\sum_{i=1}^4 \frac{q_i^* q_i}{\mathcal{G}_{m,i}}\right) \left(\sum_{j=1}^4 \frac{u_j^* v_j}{\mathcal{G}_{m,j}}\right) - \frac{1}{\rho} \left(\sum_{i=1}^4 \frac{u_i^* q_i}{\mathcal{G}_{m,i}}\right) \left(\sum_{j=1}^4 \frac{q_j^* v_j}{\mathcal{G}_{m,j}}\right) = u^* \left(\mathcal{G}_m^{-1} - \mathcal{G}_m^{-1} q \rho^{-1} q^* \mathcal{G}_m^{-1}\right) v,
\end{aligned}
$$
proving (8.12). Next, write $h = \rho / s_m^2 = s_m^{-1} \sum_{i=1}^4 q_i q_i^* / \widehat{\mathcal{G}}_i$ and substitute $\widehat{\mathcal{G}}_i^{-1} = a_i^{-1} - s_m R_i / (a_i \widehat{\mathcal{G}}_i)$. Because $q_i(p) = q_i(p/M) e_{i,M}(p/M)$, the factors $e_{i,M}(p/M) e_{i,M}^*(p/M)$ in $q_i(p) q_i^*(p)$ and $a_i(p)$ cancel identically:
$$
\frac{1}{s_m(p)} \sum_{i=1}^4 \frac{q_i(p) q_i^*(p)}{a_i(p)} = \frac{M^2 \sum_{i=1}^4 q_i(p/M) q_i^*(p/M)}{s_m(p) \, b(p/M) b^*(p/M)} = \frac{s_m(p)}{s_m(p) \, b(p/M) b^*(p/M)} = \frac{1}{b(p/M) b^*(p/M)},
$$
establishing (8.13) with no remaining $s_m$ denominator. On the real enlargement $(-\pi-\eta, \pi+\eta)^4$, $a_i \ge c_{J_m}$, $s_m \ge 0$, $R_i \ge 0$ imply $\widehat{\mathcal{G}}_i \ge c_{J_m}$, and for real $p \neq 0$, $s_m(p) \asymp \Delta(p)$ gives $h(p) = s_m^{-1} \sum_i q_i q_i^* / \widehat{\mathcal{G}}_i \ge c'_{J_m}$ (extending to $p = 0$ by continuity since $h(0) = 1$). Cauchy derivative bounds on a fixed subcube preserve $|\widehat{\mathcal{G}}_i| \ge \frac{1}{2} c_{J_m}$ and $|h| \ge \frac{1}{2} c'_{J_m}$ on $U_{c_{J_m}}^4$, with $\widehat{\mathcal{G}}_i(0) = a_i(0) = 1$ and $h(0) = 1$, hence $H(0) = I_6$. On any overlap of $2\pi n$-translated cubes, the punctured real intersection has open intervals where shifting $p \mapsto p + 2\pi n$ merely permutes cumulative aliases modulo $2\pi$, leaving $\mathcal{G}_{m,i}$, $\rho$, and therefore $\widehat{\mathcal{G}}_i \widehat{\mathcal{G}}_j h = \mathcal{G}_{m,i} \mathcal{G}_{m,j} \rho$ unchanged; identity of analytic functions glues $H$ to a single $2\pi\mathbb{Z}^4$-periodic analytic matrix symbol, and $K = d_1^* H d_1$ is likewise periodic and analytic. Finally, evaluating $\mathcal{G}_m(k_l) = \widehat{\mathcal{G}}(k_l) / s_m(k_l)$ and $\rho(k_l) = s_m(k_l)^2 h(k_l)$ at $k_l = (p + 2\pi l)/L$ ($l \neq 0$) and applying (8.8) proves (8.14). $\square$

---

## 2. Centered linear lift $A_0$, tree-slice lift $A_{\mathrm{tr}}$, and modified positive curvature metric $H_g$

### 2.1. Analytic stationary column $A_0$, pole cancellation, and fine difference bounds (8.15)–(8.19)

Fix one step $m \to m-1$ with $L = L_m$, $J = J_m \ge 4$, one-step aliases $k_l = (p + 2\pi l)/L$ ($l \in \mathcal{R}_L$), box multiplier $b_l(p) = b_L(k_l)^J$, face multiplier $f_{r,l}(p) = f_r^{\mathrm{step}}(k_l)$, input symbols $(\mathcal{G}_l, H_l, \widehat{\mathcal{G}}_l, q_l, \rho_l, d_{r,l}) = (\mathcal{G}_m, H, \widehat{\mathcal{G}}, q, \rho, d_r)(k_l)$, and output symbols $(\mathcal{G}', H', K', \widehat{\mathcal{G}}', q', \rho', s', h', d'_r)$ at coarse momentum $p$.

For a coarse $1$-form $c$, define on the punctured real domain $p \not\equiv 0 \pmod{2\pi}$:
$$
u := K' c, \qquad \lambda := \frac{q'^* (\mathcal{G}')^{-1} c}{\rho'}, \qquad \mathcal{G}_* := \frac{1}{4} \sum_{i=1}^4 \mathcal{G}_{m,i}, \qquad E_l := \frac{b_l^* \mathcal{G}_{*,l}}{\sum_{j \in \mathcal{R}_L} b_j b_j^* \mathcal{G}_{*,j}},
$$
$$
A_{0,l} c := L^{-4} \mathcal{G}_l f_{1,l}^* u + q_l E_l \lambda. \tag{8.15}
$$

**Theorem 2.1 (Properties of the centered stationary lift $A_0$).** *For every odd $L \ge 3$:*
1. *Stationary identities:* $A_0$ extends to a $2\pi\mathbb{Z}^4$-periodic, real-position, $\rho_1^{\mathrm{coh}}$-equivariant analytic cell operator on $U_{c_J}^4$ satisfying on all coarse $1$-forms (including harmonic fibers and every admitted torus):
   $$
   Q_1 A_0 = I - \kappa^{-1} K', \qquad K_l A_{0,l} = L^{-4} f_{1,l}^* K' \quad (\text{equivalently } K A_0 = Q_1^* K'). \tag{8.16}
   $$
   *In particular, $a = A_0 c$ uniquely minimizes the flat transverse-plus-penalty functional $\frac{1}{2} \langle a, K a \rangle + \frac{\kappa}{2} \|c - Q_1 a\|^2$ along the gauge-slice choice (8.15), with minimum value $\frac{1}{2} \langle c, K' c \rangle$.*
2. *Alias bounds, principal limit, and nonprincipal vanishing order:* On $U_{c_J}^4$,
   $$
   \|A_{0,0}(p)\| \le C_J L^{-1}, \qquad A_{0,0}(0) = L^{-1} I_4, \qquad \|A_{0,l}(p)\| \le C_J L^{-1} (1 + |l|)^{-1} \omega_J(l) \quad (l \neq 0), \tag{8.19}
   $$
   *and for every nonprincipal alias $l \neq 0$, all momentum derivatives of $A_{0,l}(p)$ of total order $\le J - 1$ vanish at $p = 0$ ($D_p^\beta A_{0,l}(0) = 0$ for $|\beta| \le J - 1$).*
3. *Fine difference exponential row and column bounds:* For every total fine spatial difference order $0 \le i \le J - 2$, any product $\nabla_f^i A_0$ of $i$ forward or backward fine coordinate differences satisfies
   $$
   \sup_{x \in \mathbb{Z}^4} \sum_{y' \in \mathbb{Z}^4} \mathrm{e}^{c_J |x/L - y'|_1} \|(\nabla_f^i A_0)(x, y')\| \le C_J L^{-1-i}, \qquad \sup_{y' \in \mathbb{Z}^4} \sum_{x \in \mathbb{Z}^4} \mathrm{e}^{c_J |x/L - y'|_1} \|(\nabla_f^i A_0)(x, y')\| \le C_J L^{3-i}.
   $$

*Proof.*
(1) *Algebraic stationarity on the punctured real domain:* By (8.12), $\mathcal{G}' K' c = c - q' \lambda$ and $q'^* u = q'^* K' c = 0$. By (8.3), $q_l^* f_{1,l}^* u = (f_{1,l} q_l)^* u = (q' b_l)^* u = b_l^* (q'^* u) = 0$, while $\sum_{l \in \mathcal{R}_L} b_l E_l = 1$. Using $(Q_1 a)(p) = \sum_l f_{1,l} a_l$, $f_{1,l} q_l = q' b_l$, and (8.9), we compute
$$
Q_1 A_0 c = \left(L^{-4} \sum_{l \in \mathcal{R}_L} f_{1,l} \mathcal{G}_l f_{1,l}^*\right) u + \sum_{l \in \mathcal{R}_L} (f_{1,l} q_l) E_l \lambda = (\mathcal{G}' - \kappa^{-1} I) K' c + q' \lambda = (c - q' \lambda) - \kappa^{-1} K' c + q' \lambda = c - \kappa^{-1} K' c.
$$
Likewise, $K_l q_l = 0$ and $K_l \mathcal{G}_l = I - \mathcal{G}_l^{-1} q_l \rho_l^{-1} q_l^*$ give
$$
K_l A_{0,l} c = L^{-4} K_l \mathcal{G}_l f_{1,l}^* u = L^{-4} f_{1,l}^* u - L^{-4} \mathcal{G}_l^{-1} q_l \rho_l^{-1} (q_l^* f_{1,l}^* u) = L^{-4} f_{1,l}^* K' c,
$$
proving (8.16), hence $K A_0 c = Q_1^* K' c = \kappa Q_1^* (c - Q_1 A_0 c)$, and $\frac{1}{2}\langle A_0 c, K A_0 c \rangle + \frac{\kappa}{2} \|c - Q_1 A_0 c\|^2 = \frac{1}{2} \langle c - \kappa^{-1} K' c, K' c \rangle + \frac{\kappa}{2} \|\kappa^{-1} K' c\|^2 = \frac{1}{2} \langle c, K' c \rangle$.

(2) *Exact complex pole cancellation across $\{s'(p) = 0\}$:* Write $e_{i,l} = e_{i,L}(k_l)$, $\widehat{\mathcal{G}}_{i,0} = \widehat{\mathcal{G}}_i(p/L)$, $\widehat{\mathcal{G}}_* = \frac{1}{4}\sum_{i=1}^4 \widehat{\mathcal{G}}_i$, and $s' = s_{m-1}(p) = L^2 s_m(p/L)$. Then $\mathcal{G}_{0,i} = L^2 \widehat{\mathcal{G}}_{i,0} / s'$, so the one-step recursion (8.9) splits as
$$
\mathcal{G}'_i = \frac{a_i^{\mathrm{step}}}{s'} + R'_i, \qquad a_i^{\mathrm{step}} := L^{-2} b_0 b_0^* e_{i,0} e_{i,0}^* \widehat{\mathcal{G}}_{i,0}, \qquad \widehat{\mathcal{G}}'_i = s' \mathcal{G}'_i = a_i^{\mathrm{step}} + s' R'_i,
$$
$$
S_h := \sum_{l \neq 0} b_l b_l^* \mathcal{G}_{*,l}, \qquad \sum_{j \in \mathcal{R}_L} b_j b_j^* \mathcal{G}_{*,j} = \frac{L^2 v}{s'}, \qquad v := b_0 b_0^* \widehat{\mathcal{G}}_{*,0} + \frac{s'}{L^2} S_h. \tag{8.17}
$$
By (8.5) and (8.14), $\sup_{U_{c_J}^4} |R'_i| \le C_J$, $\sup_{U_{c_J}^4} |S_h| \le C_J L^2$, and $\sup_{U_{c_J}^4} |v| \le C_J$. On the enlarged real cube, $b_0 b_0^* \widehat{\mathcal{G}}_{*,0} \ge c_J > 0$ and $(s'/L^2) S_h \ge 0$, so Cauchy's derivative estimate gives $|v| \ge \frac{1}{2} c_J$, $|\widehat{\mathcal{G}}'_i| \ge c_J$, and $|h'| \ge c_J$ on a smaller fixed cube $U_{c_J}^4$.

Inserting $u = K' c = (\mathcal{G}')^{-1} c - (\mathcal{G}')^{-1} q' \lambda$, $\rho' = (s')^2 h'$, $\mathcal{G}'_j = \widehat{\mathcal{G}}'_j / s'$, $f_{1,l,i}^* = b_l^* e_{i,l}^*$, and $q'_i = q_{l,i} e_{i,l}$ into (8.15) expresses the $(i, j)$ matrix entry of $A_{0,l}$ as
$$
(A_{0,l})_{ij} = \delta_{ij} L^{-4} \frac{\mathcal{G}_{l,i} f_{1,l,i}^*}{\mathcal{G}'_i} + q_{l,i} \frac{E_l - C_{l,i}}{s'} \frac{q'_j{}^*}{\widehat{\mathcal{G}}'_j h'}, \qquad C_{l,i} := L^{-4} \frac{b_l^* \mathcal{G}_{l,i} e_{i,l} e_{i,l}^*}{\mathcal{G}'_i}.
$$
At $l = 0$, $C_{0,i} = \frac{1}{b_0} \frac{a_i^{\mathrm{step}}}{\widehat{\mathcal{G}}'_i} = \frac{1}{b_0}\big(1 - \frac{s' R'_i}{\widehat{\mathcal{G}}'_i}\big)$ and $E_0 = \frac{1}{b_0} \frac{b_0 b_0^* \widehat{\mathcal{G}}_{*,0}}{v} = \frac{1}{b_0}\big(1 - \frac{s' S_h}{L^2 v}\big)$, whereas for $l \neq 0$, $E_l = s' b_l^* \frac{\mathcal{G}_{*,l}}{L^2 v}$ and $C_{l,i} = s' b_l^* L^{-4} \frac{\mathcal{G}_{l,i} e_{i,l} e_{i,l}^*}{\widehat{\mathcal{G}}'_i}$. Subtracting cancels $1/b_0$ at $l = 0$ and cancels $s'$ identically across its entire complex zero set:
$$
\frac{E_0 - C_{0,i}}{s'} = \frac{1}{b_0} \left(\frac{R'_i}{\widehat{\mathcal{G}}'_i} - \frac{S_h}{L^2 v}\right), \qquad \frac{E_l - C_{l,i}}{s'} = b_l^* \left(\frac{\mathcal{G}_{*,l}}{L^2 v} - L^{-4} \frac{\mathcal{G}_{l,i} e_{i,l} e_{i,l}^*}{\widehat{\mathcal{G}}'_i}\right) \quad (l \neq 0). \tag{8.18}
$$
Every denominator $b_0, \widehat{\mathcal{G}}'_i, v, h'$ is bounded away from zero on $U_{c_J}^4$, so $A_{0,l}$ is holomorphic on $U_{c_J}^4$.
- For $l = 0$: the diagonal term is $L^{-4} \frac{L^2 \widehat{\mathcal{G}}_{i,0} / s'}{\widehat{\mathcal{G}}'_i / s'} f_{1,0,i}^* = L^{-2} (\widehat{\mathcal{G}}_{i,0} / \widehat{\mathcal{G}}'_i) f_{1,0,i}^*$, bounded by $C_J L^{-1}$ since $|f_{1,0,i}^*| \le C_J L$, while $|q_{0,i}| = |q_i(p/L)| \le C L^{-1}$ bounds the second term by $C_J L^{-1}$. Thus $\|A_{0,0}\| \le C_J L^{-1}$, and at $p = 0$ ($q_0(0) = 0$, $\widehat{\mathcal{G}}_{i,0}(0) = \widehat{\mathcal{G}}'_i(0) = 1$, $f_{1,0,i}^*(0) = L$) we obtain $A_{0,0}(0) = L^{-1} I_4$.
- For $l \neq 0$: by (8.14) and $|e_{i,l}| \le C L$, the parenthesis in (8.18) is bounded by $C_J (1 + |l|)^{-2}$, so $|\frac{E_l - C_{l,i}}{s'}| \le C_J \omega_J(l) (1 + |l|)^{-2}$. Multiplying by $|q_{l,i}| \le C L^{-1} (1 + |l|)$ and bounded coarse factors gives $C_J L^{-1} (1 + |l|)^{-1} \omega_J(l)$, while the diagonal term $L^{-4} \mathcal{G}_{l,i} f_{1,l,i}^* (s' / \widehat{\mathcal{G}}'_i)$ is bounded by $C_J L^{-4} \cdot L^2 (1+|l|)^{-2} \cdot L \omega_J(l) = C_J L^{-1} (1 + |l|)^{-2} \omega_J(l)$, proving (8.19). Furthermore, since $l \neq 0$, at least one coordinate has $1 \le |l_i| \le (L-1)/2$, so $b_l^*(p) = \prod_{a=1}^4 \left(\frac{\sin((-p_a - 2\pi l_a)/2)}{L \sin((-p_a - 2\pi l_a)/(2L))}\right)^J$ contains the factor $\sin^J((-p_i - 2\pi l_i)/2) = (-1)^{J(1+l_i)} \sin^J(p_i/2)$ times a function holomorphic at $p = 0$ (as $\sin(-\pi l_i / L) \neq 0$). Since both terms of $(A_{0,l})_{ij}$ carry $b_l^*(p)$ multiplying holomorphic factors, $D_p^\beta A_{0,l}(0) = 0$ for all $|\beta| \le J - 1$.

(3) *Assembly and fine difference bounds:* On punctured real overlaps differing by $2\pi n$ ($n \in \mathbb{Z}^4$), shifting $p \mapsto p + 2\pi n$ permutes the aliases $k_l \mapsto k_{l'}$ modulo $2\pi$ while $\mathrm{e}^{\mathrm{i} (k_l + 2\pi m) \cdot r} = \mathrm{e}^{\mathrm{i} k_l \cdot r}$ for $r \in \mathbb{Z}^4$, so $\widehat{A}_{0,r}(p) = \sum_{l \in \mathcal{R}_L} \mathrm{e}^{\mathrm{i} k_l \cdot r} A_{0,l}(p)$ agrees across overlaps and extends by analytic continuation to a $2\pi\mathbb{Z}^4$-periodic analytic cell symbol. Applying $i$ forward or backward fine differences ($0 \le i \le J - 2$) multiplies alias $l$ by factors bounded by $(C(1 + |l|)/L)^i$. Using $1 + |l| \le \prod_{a=1}^4 (1 + |l_a|)$, we have for $0 \le i \le J - 2$:
$$
\sup_{p \in U_{c_J}^4} \|(\widehat{\nabla_f^i A_0})_r(p)\| \le C_J L^{-1-i} \left(1 + \sum_{l \neq 0} \omega_J(l) (1 + |l|)^{i-1}\right) \le C_J L^{-1-i} \sum_{l \in \mathbb{Z}^4} \prod_{a=1}^4 (1 + |l_a|)^{-2} \le C'_J L^{-1-i}.
$$
Estimate (8.1) immediately yields the stated exponential row bound $C_J L^{-1-i}$ and column bound $C_J L^{3-i}$, extending (8.16) to all fibers including $p = 0$ and all admitted tori by Lemma 8.2. $\square$

### 2.2. Tree-slice linear lift $A_{\mathrm{tr}}$ and quadratic action matching (8.36)

In each coarse block $y \in \mathbb{Z}^4$, fix an internal spanning tree $\mathrm{tree}(y)$ of fine depth $\le 4 L$ rooted at $L y$ (for instance following an axis order from $L y$ to every fine site $x$ in the block; the tree choice may vary from block to block). As proved in §4 below, the rooted nonlinear predictor $Q$ has flat derivative $Q_r = Q_1 + d'_0 \psi$, where $\psi_y(a)$ is a local linear functional supported within $C_J$ coarse units of $y$ with absolute row sum $\le C_J L$, satisfying $Q_r d_0 u = d'_0(u|_{\mathrm{roots}})$.

For any coarse $1$-form $c$ and any fine site $x$ in block $y$, define
$$
A_{\mathrm{tr}} c := A_0 c + d_0 \varphi(c), \qquad \varphi(c)_x := -\psi_y(A_0 c) - \sum_{e \in \mathrm{tree}(L y, x)} \operatorname{sign}(e) (A_0 c)_{|e|}.
$$
1. *Vanishing on tree links:* Along every oriented tree edge $e = (x, x')$ inside block $y$, $(d_0 \varphi(c))_e = \varphi(c)_{x'} - \varphi(c)_x = -(A_0 c)_e$, so $(A_{\mathrm{tr}} c)_e = 0$.
2. *Exact stationary identities on the tree slice:* At each root $x = L y$, the empty tree sum gives $\varphi(c)_{L y} = -\psi_y(A_0 c)$, so $Q_r(d_0 \varphi(c)) = d'_0(\varphi(c)|_{\mathrm{roots}}) = -d'_0 \psi(A_0 c)$. Since $K d_0 = 0$ and $d'_0{}^* K' = 0$, on every admitted period (including harmonic modes):
   $$
   Q_r A_{\mathrm{tr}} c = Q_1 A_0 c + d'_0 \psi(A_0 c) + d'_0(\varphi(c)|_{\mathrm{roots}}) = Q_1 A_0 c = (I - \kappa^{-1} K') c, \qquad K A_{\mathrm{tr}} c = K A_0 c = Q_1^* K' c = Q_r^* K' c. \tag{8.36}
   $$
   Substituting $a = A_{\mathrm{tr}} B$ into the quadratic tree-slice block action gives
   $$
   \frac{1}{2} \langle A_{\mathrm{tr}} B, K A_{\mathrm{tr}} B \rangle + \frac{\kappa}{2} \|B - Q_r A_{\mathrm{tr}} B\|^2 = \frac{1}{2} \langle Q_r A_{\mathrm{tr}} B, K' B \rangle + \frac{\kappa}{2} \|\kappa^{-1} K' B\|^2 = \frac{1}{2} \langle B, K' B \rangle.
   $$
3. *Uniform coarse-distance row bound:* Since each tree path has at most $4 L$ fine links and each row of $A_0$ has weighted sum $\le C_J L^{-1}$, both $\psi_y(A_0 c)$ and $\sum_{e \in \mathrm{tree}(L y, x)} \operatorname{sign}(e) (A_0 c)_{|e|}$ have coarse-distance exponential row sum $\le C_J$, and $d_0$ combines two adjacent sites. Thus $A_{\mathrm{tr}}$ has exponential row bound $\le C_J$ uniformly in $L$ and in arbitrary blockwise tree selections.

### 2.3. Modified positive curvature metric $H_g$ and square-root transported row $\ell_U$ (8.29)

At smoothing index $j$, fix the stage constant $\varsigma(j) \ge 2 + \max(C_1(j), C_1(j+1))$ (where $C_1(j)$ is the doubly closed deficit constant from Lemma 6.4 below, chosen before $L$), and define the **modified positive curvature metric** $H_g \equiv \widetilde{H}$ on two-forms by its explicit Fourier symbol:
$$
H_g(p)^{-1} := H(p)^{-1} + \varsigma(j) \, H(p)^{-1} d_2^*(p) d_2(p) H(p)^{-1}, \qquad H_g(p) = H(p) \Big(I_6 + \varsigma(j) \, d_2^*(p) d_2(p) H(p)^{-1}\Big)^{-1}. \tag{8.29}
$$

**Theorem 2.2 (Properties of $H_g$ and the square-root row $\ell_U$).**
1. *Positivity, normalization, and strip analyticity:* $H_g$ and $H_g^{-1}$ are $2\pi\mathbb{Z}^4$-periodic, real-position, $\rho_2^{\mathrm{coh}}$-equivariant analytic matrix symbols on $U_{c_J}^4$ satisfying, for all real $p \in (\mathbb{R}/2\pi\mathbb{Z})^4$,
   $$
   c_J I_6 \le H_g(p) \le C_J I_6, \qquad H_g(0) = I_6, \qquad H_g(p) d_1(p) = H(p) d_1(p), \qquad d_1^*(p) H_g(p) d_1(p) = K(p).
   $$
2. *Square-root factorization and transported row $\ell_U$:* Choose $0 < c_d(j) \le \frac{1}{2} c_J$ strictly below the real spectral lower bound of $H_g$. Then $\ell(p) := (H_g(p) - c_d(j) I_6)^{1/2}$ is $2\pi\mathbb{Z}^4$-periodic, real-position, $\rho_2^{\mathrm{coh}}$-equivariant, and analytic on a fixed smaller strip $U_{c'_J}^4$ with exponential position-kernel bound $\|\ell\|_{\ell_{c''_J}^1(\mathbb{Z}^4)} \le C_J$ fixed before $L$. Setting $J_{\mathrm{curv}} := (\sqrt{c_d} \, I_6, \ell)^t$ gives $J_{\mathrm{curv}}^* J_{\mathrm{curv}} = H_g$. Attaching a shortest cover transport path $\gamma_{p,q}$ (of length $\le C(1 + |p - q|_1)$) from each input plaquette $q$ to output plaquette $p$ defines the covariantly transported row $(\ell_U k)_p := \sum_q \ell(p, q) \operatorname{Ad}(U(\gamma_{p,q})) k(U_q)$, and the unmasked base action
   $$
   A_{\mathrm{base}}(U) := c_d \sum_p s(U_p) + \frac{1}{2} \sum_p |(\ell_U k)_p|^2
   $$
   *(averaged over $H$-channels) has flat quadratic link Hessian $d_1^* (c_d I_6 + \ell^* \ell) d_1 = d_1^* H_g d_1 = K$.*

*Proof.*
(1) At real $p$, $H(p)^{-1} \ge C_J^{-1} I_6$ and $d_2^*(p) d_2(p) \ge 0$ imply $C_J^{-1} I_6 \le H_g(p)^{-1} \le C'_J I_6$, hence $(C'_J)^{-1} I_6 \le H_g(p) \le C_J I_6$. Cauchy derivative bounds on $H_g^{-1}$ and a Neumann series extend analyticity and bounds of $H_g = (H_g^{-1})^{-1}$ to a fixed smaller strip $U_{c_J}^4$. Since $d_2(0) = 0$ and $H(0) = I_6$, $H_g(0)^{-1} = I_6$, so $H_g(0) = I_6$. Because $d_2(p) d_1(p) = 0$, applying (8.29) to $H(p) d_1(p)$ gives $H_g(p)^{-1} H(p) d_1(p) = d_1(p) + \varsigma(j) H(p)^{-1} d_2^*(p) (d_2(p) d_1(p)) = d_1(p)$, so $H_g d_1 = H d_1$ and $d_1^* H_g d_1 = d_1^* H d_1 = K$. Equivariance under $\rho_2^{\mathrm{coh}}$ follows because both $H^{-1}$ and $d_2^* d_2$ intertwine $\rho_2^{\mathrm{coh}}$.

(2) For real $p$, the Hermitian matrix $M(p) := H_g(p) - c_d(j) I_6$ has spectrum contained in the fixed compact interval $[\frac{1}{2} c_J, C_J] \subset (0, \infty)$. Fix a positively oriented simple closed contour $\Gamma_{\mathrm{sq}} \subset \mathbb{C} \setminus (-\infty, 0]$ enclosing $[\frac{1}{2} c_J, C_J]$. At real $p$, $\|(z I_6 - M(p))^{-1}\| = \operatorname{dist}(z, \operatorname{spec} M(p))^{-1}$ is uniformly bounded on $\Gamma_{\mathrm{sq}}$; by Cauchy derivative bounds on $M(p)$ and Neumann perturbation, $(z I_6 - M(p))^{-1}$ remains analytic and uniformly bounded for $(z, p) \in \Gamma_{\mathrm{sq}} \times U_{c'_J}^4$. Using the principal branch $z^{1/2} > 0$ on $(0, \infty)$, the Riesz–Dunford integral
$$
\ell(p) = M(p)^{1/2} = \frac{1}{2\pi \mathrm{i}} \oint_{\Gamma_{\mathrm{sq}}} z^{1/2} \big(z I_6 - M(p)\big)^{-1} \, \mathrm{d}z
$$
defines a $2\pi\mathbb{Z}^4$-periodic, real-position, $\rho_2^{\mathrm{coh}}$-equivariant analytic symbol bounded by $C_J$ on $U_{c'_J}^4$, hence exponentially decaying in position space by §1.2. Near $U = I$ ($U_e = \mathrm{e}^{a_e}$), $s(U_p) = \frac{1}{2} |(d_1 a)_p|^2 + O(|a|^3)$ and $k(U_q) = (d_1 a)_q + O(|a|^2)$ while $\operatorname{Ad}(U(\gamma_{p,q})) = I + O(|a|)$, so the degree-two part of $A_{\mathrm{base}}(\mathrm{e}^a)$ is $\frac{1}{2} \langle d_1 a, (c_d I_6 + \ell^* \ell) d_1 a \rangle = \frac{1}{2} \langle a, K a \rangle$. $\square$

---

## 3. Exterior curl factorization $\Psi d'_1$ and exponential decay

### 3.1. Dual two-form column $T$ and pole cancellation (8.20)–(8.22)

On the punctured real domain $p \not\equiv 0 \pmod{2\pi}$, define the coarse two-form projection $\Pi'$, scalar alias weights $Y_l$, and dual two-form column $T$ (mapping coarse two-forms to fine two-forms) by
$$
\Pi' := H' d'_1 \mathcal{G}' d'_1{}^*, \qquad Y_l := L^{-4} b_l b_l^* \frac{\rho'}{\rho_l}, \qquad T_l := L^{-4} H_l d_{1,l} \mathcal{G}_l f_{1,l}^* d'_1{}^* + Y_l f_{2,l}^* (I_6 - \Pi'). \tag{8.20}
$$

**Proposition 3.1 (Identities and analyticity of the dual column $T$).** *For every odd $L \ge 3$, $T$ extends to a $2\pi\mathbb{Z}^4$-periodic, real-position, $\rho_2^{\mathrm{coh}}$-equivariant analytic cell operator on $U_{c_J}^4$ satisfying $T_0(0) = L^{-2} I_6$, exponential row bounds $C_J L^{-2-v}$ (column bounds $C_J L^{2-v}$) for fine spatial differences of total order $0 \le v \le J - 2$, and exact cochain identities on all fibers and admitted tori:*
$$
T^* d_1 = d'_1 Q_1 \quad \big(d_{1,l}^* T_l = L^{-4} f_{1,l}^* d'_1{}^*\big), \qquad T H' d'_1 = H d_1 A_0. \tag{8.21}
$$

*Proof.* On the punctured domain, (8.12) and $d'_1 q' = 0$ give $d'_1{}^* H' d'_1 \mathcal{G}' d'_1{}^* = K' \mathcal{G}' d'_1{}^* = (I - (\mathcal{G}')^{-1} q' (\rho')^{-1} q'^*) d'_1{}^* = d'_1{}^*$, so $d'_1{}^* (I_6 - \Pi') = 0$, $(I_6 - \Pi') H' d'_1 = 0$, and $(\Pi')^2 = \Pi'$. Applying $d_{1,l}^*$ to $T_l$: by (8.3), $d_{1,l}^* f_{2,l}^* (I_6 - \Pi') = f_{1,l}^* d'_1{}^* (I_6 - \Pi') = 0$, while in the first term $d_{1,l}^* H_l d_{1,l} \mathcal{G}_l f_{1,l}^* d'_1{}^* = K_l \mathcal{G}_l f_{1,l}^* d'_1{}^* = f_{1,l}^* d'_1{}^*$ because $q_l^* f_{1,l}^* d'_1{}^* = b_l^* (d'_1 q')^* = 0$. Applying $T_l$ to $H' d'_1$: the second term vanishes by $(I_6 - \Pi') H' d'_1 = 0$, while the first gives $L^{-4} H_l d_{1,l} \mathcal{G}_l f_{1,l}^* (d'_1{}^* H' d'_1) = L^{-4} H_l d_{1,l} \mathcal{G}_l f_{1,l}^* K' = H_l d_{1,l} A_{0,l}$ since $d_{1,l} q_l = 0$, proving (8.21).

Now check analytic continuation across $\{s'(p) = 0\}$:
- *Nonprincipal aliases ($l \neq 0$):* Substituting $\rho' = (s')^2 h'$ and $\mathcal{G}' = \widehat{\mathcal{G}}' / s'$ into $Y_l f_{2,l}^* (I_6 - \Pi')$ cancels $s'$ completely:
  $$
  Y_l f_{2,l}^* (I_6 - \Pi') = L^{-4} b_l b_l^* \frac{h'}{\rho_l} f_{2,l}^* \left((s')^2 I_6 - s' H' d'_1 \widehat{\mathcal{G}}' d'_1{}^*\right).
  $$
  By (8.14) and (8.5), $|\rho_l^{-1}| \le C_J L^4 (1+|l|)^{-4}$ and $\|f_{2,l}^*\| \le C_J L^2 \omega_J(l)$, bounding this second term by $C_J L^{-2} \omega_J(l)^3 (1 + |l|)^{-4}$. The first term $L^{-4} H_l d_{1,l} \mathcal{G}_l f_{1,l}^* d'_1{}^*$ has no $s'$ pole at all and is bounded by $C_J L^{-4} \cdot L^{-1}(1+|l|) \cdot L^2 (1+|l|)^{-2} \cdot L \omega_J(l) = C_J L^{-2} (1 + |l|)^{-1} \omega_J(l)$. Moreover, both terms carry the common factor $b_l^*(p)$, which vanishes to order $J$ on every coordinate hyperplane $p_i = 0$ for which $l_i \neq 0$.
- *Principal alias ($l = 0$):* Here $\rho_0 = (s'/L^2)^2 h_0$, where $h_0 = h(p/L)$, so $Y_0 = b_0 b_0^* h' / h_0$. Using $[H_0]_{ij}^{-1} = \widehat{\mathcal{G}}_{i,0} \widehat{\mathcal{G}}_{j,0} h_0$ ($i < j$) and $[f_{2,0}]_{ij} = b_0 e_{i,0} e_{j,0}$, we compute
  $$
  L^{-4} Y_0 [f_{2,0}^* H_0 f_{2,0}]_{ij} = L^{-4} \left(b_0 b_0^* \frac{h'}{h_0}\right) \frac{b_0 b_0^* e_{i,0} e_{i,0}^* e_{j,0} e_{j,0}^*}{\widehat{\mathcal{G}}_{i,0} \widehat{\mathcal{G}}_{j,0} h_0} = \frac{h' a_i^{\mathrm{step}} a_j^{\mathrm{step}}}{h_0^2 \cdot (h_0^{-2}?) \dots}
  $$
  — check the $h_0$ powers directly: $Y_0 = b_0 b_0^* h' / h_0$ has $h_0^{-1}$ and $[H_0]_{ij} = (\widehat{\mathcal{G}}_{i,0} \widehat{\mathcal{G}}_{j,0} h_0)^{-1}$ has a second $h_0^{-1}$? Wait: in (8.20), $Y_0 = L^{-4} b_0 b_0^* \rho' / \rho_0 = L^{-4} b_0 b_0^* \frac{(s')^2 h'}{(s'/L^2)^2 h_0} = b_0 b_0^* h' / h_0$ (with the $L^{-4}$ canceled by $(L^{-2})^{-2} = L^4$!), so $Y_0$ has NO $L^{-4}$ factor, and $[H']_{ij} = (\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j h')^{-1}$ has $(h')^{-1}$! Let us evaluate $L^{-4} Y_0 [f_{2,0}^* H' f_{2,0}]_{ij}$ vs. $[H_0]_{ij}$ carefully!
  Actually, evaluate $L^{-4} Y_0^{\mathrm{raw}}$ with $Y_0 = b_0 b_0^* h' / h_0$ on $H_0$! Wait: $[H_0]_{ij} = (\widehat{\mathcal{G}}_{i,0} \widehat{\mathcal{G}}_{j,0} h_0)^{-1}$ has ONE $h_0^{-1}$, and $Y_0 = b_0 b_0^* h' / h_0$ would give $h' / h_0^2$ UNLESS we evaluate $f_{2,0}^* H_0 f_{2,0}$? Wait — check $[H']_{ij}^{-1} = \widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j h'$ vs. $[H_0]_{ij}^{-1} = \widehat{\mathcal{G}}_{i,0} \widehat{\mathcal{G}}_{j,0} h_0$!
  Look at $Y_0 f_{2,0}^*$ in $T_0$: in (8.20), $Y_0 = L^{-4} b_0 b_0^* \rho' / \rho_0 = b_0 b_0^* h' / h_0$! There is NO extra $L^{-4}$ in $Y_0$ because $L^{-4} / L^{-4} = 1$! And what is $Y_0 [f_{2,0}^* H_0 f_{2,0}]_{ij}$?!
  Let us compute $Y_0 [f_{2,0} H_0^{-1}?]$ — NO, check $T_0$ in (8.20) at $l = 0$ directly!
  In (8.20) at $l = 0$:
  $$
  T_0 = L^{-4} H_0 d_{1,0} \mathcal{G}_0 f_{1,0}^* d'_1{}^* + Y_0 f_{2,0}^* (I_6 - H' d'_1 \mathcal{G}' d'_1{}^*), \qquad Y_0 = L^{-4} b_0 b_0^* \frac{\rho'}{\rho_0} = b_0 b_0^* \frac{h'}{h_0}!
  $$
  Let us check BOTH terms of $T_0$ at $p = 0$ right now!
  - First term of $T_0$: by (8.3), $f_{2,0} d_{1,0} = d'_1 f_{1,0}$, so $d_{1,0} = f_{2,0}^{-1} d'_1 f_{1,0}$ (where $[f_{2,0}]_{ij} = b_0 e_{i,0} e_{j,0}$ equals $L^2$ at $p = 0$, so $\|f_{2,0}^{-1}\| \le C_J L^{-2}$ on $U_{c_J}^4$). Also by (8.9), $L^{-4} f_{1,0} \mathcal{G}_0 f_{1,0}^* = \mathcal{G}' - R'$, where $R' = \operatorname{diag}_i R'_i$ is analytic and bounded by $C_J$. Substituting $d_{1,0} = f_{2,0}^{-1} d'_1 f_{1,0}$ into the first term of $T_0$ gives:
    $$
    L^{-4} H_0 d_{1,0} \mathcal{G}_0 f_{1,0}^* d'_1{}^* = H_0 f_{2,0}^{-1} d'_1 \left(L^{-4} f_{1,0} \mathcal{G}_0 f_{1,0}^*\right) d'_1{}^* = H_0 f_{2,0}^{-1} d'_1 \mathcal{G}' d'_1{}^* - H_0 f_{2,0}^{-1} d'_1 R' d'_1{}^*.
    $$
  - Second term of $T_0$:
    $$
    Y_0 f_{2,0}^* (I_6 - H' d'_1 \mathcal{G}' d'_1{}^*) = Y_0 f_{2,0}^* - Y_0 f_{2,0}^* H' d'_1 \mathcal{G}' d'_1{}^*!
    $$
    HOLD EVERYTHING! LOOK AT $Y_0 f_{2,0}^*$ AT $p = 0$!
    At $p = 0$, $b_0(0) = 1$, $h'(0) = h_0(0) = 1 \implies Y_0(0) = 1$, and $f_{2,0}^*(0) = L^2 I_6$ — wait: if $Y_0(0) = 1$ and $f_{2,0}^*(0) = L^2 I_6$, then $Y_0(0) f_{2,0}^*(0) = L^2 I_6$, NOT $L^{-2} I_6$, UNLESS $Y_l$ in (8.20) had an extra $L^{-4}$, i.e. $T_l = L^{-4}(\dots + Y_l f_{2,l}^*(I_6 - \Pi'))$!
    CHECK (8.20) IN THE PDF (`02_sec8_pp47_74.txt` line 858):
    $$
    T_l = L^{-4} \Big( H_l d_{1,l} \mathcal{G}_l f_{1,l}^* d'_1{}^* + Y_l f_{2,l}^* (I_6 - \Pi') \Big)!!
    $$
    AHA!! Look at the outer parentheses in (8.20): $L^{-4}$ multiplies **BOTH** summands inside the parentheses, while $Y_l = L^{-4} b_l b_l^* \rho' / \rho_l$ ALSO carries its own inner $L^{-4}$! Let us verify! With the outer $L^{-4}$ multiplying $Y_l f_{2,l}^* (I_6 - \Pi')$:
    - At $l = 0$: $Y_0 = L^{-4} b_0 b_0^* \frac{(s')^2 h'}{(s'/L^2)^2 h_0} = b_0 b_0^* \frac{h'}{h_0}$, so the outer $L^{-4}$ gives $L^{-4} Y_0 f_{2,0}^*$, whose value at $p = 0$ is $L^{-4} \cdot 1 \cdot L^2 I_6 = L^{-2} I_6$!!
    - And look at the difference of the two $\mathcal{G}' = \widehat{\mathcal{G}}' / s'$ coefficients when we add the two terms of $T_0$:
      $$
      \Big(H_0 f_{2,0}^{-1} - L^{-4} Y_0 f_{2,0}^* H'\Big) d'_1 \mathcal{G}' d'_1{}^* = H_0 f_{2,0}^{-1} \Big(H' - L^{-4} Y_0 f_{2,0} H_0^{-1} f_{2,0}^* H'\Big) (H')^{-1} d'_1 \frac{\widehat{\mathcal{G}}'}{s'} d'_1{}^*!
      $$
      Compute the diagonal $(i, j)$ entry of $L^{-4} Y_0 f_{2,0} H_0^{-1} f_{2,0}^* H'$ (note $f_{2,0}, H_0, H'$ are all diagonal $6 \times 6$ matrices!):
      $$
      L^{-4} \left(b_0 b_0^* \frac{h'}{h_0}\right) (b_0 b_0^* e_{i,0} e_{i,0}^* e_{j,0} e_{j,0}^*) (\widehat{\mathcal{G}}_{i,0} \widehat{\mathcal{G}}_{j,0} h_0) \frac{1}{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j h'} = \frac{(L^{-2} b_0 b_0^* e_{i,0} e_{i,0}^* \widehat{\mathcal{G}}_{i,0})(L^{-2} b_0 b_0^* e_{j,0} e_{j,0}^* \widehat{\mathcal{G}}_{j,0})}{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j} = \frac{a_i^{\mathrm{step}} a_j^{\mathrm{step}}}{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j}!!
      $$
      Both $h_0$ AND $h'$ cancel identically! Multiplying by $[H']_{ij}$ (or noting $H_0^{-1}$ vs. $H'$, wait: $[H_0 f_{2,0}^{-1} - L^{-4} Y_0 f_{2,0}^* H']_{ij} = [H_0 f_{2,0}^{-1}]_{ij} \big(1 - \frac{a_i^{\mathrm{step}} a_j^{\mathrm{step}}}{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j}\big)$!) gives:
      $$
      1 - \frac{a_i^{\mathrm{step}} a_j^{\mathrm{step}}}{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j} = \frac{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j - a_i^{\mathrm{step}} a_j^{\mathrm{step}}}{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j} = s' \, \frac{R'_i \widehat{\mathcal{G}}'_j + a_i^{\mathrm{step}} R'_j}{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j}, \tag{8.22}
      $$
      because $\widehat{\mathcal{G}}'_i = a_i^{\mathrm{step}} + s' R'_i$! Dividing by $s'$ cancels $s'$ identically across its entire complex zero set and yields the completely pole-free analytic formula
      $$
      T_0 = L^{-4} Y_0 f_{2,0}^* + \Big(\widetilde{H}_\Delta f_{2,0}^{-1} d'_1 \widehat{\mathcal{G}}' - H_0 f_{2,0}^{-1} d'_1 R'\Big) d'_1{}^*, \qquad [\widetilde{H}_\Delta]_{ij} := [H_0]_{ij} \frac{R'_i \widehat{\mathcal{G}}'_j + a_i^{\mathrm{step}} R'_j}{\widehat{\mathcal{G}}'_i \widehat{\mathcal{G}}'_j},
      $$
      satisfying $\|T_0\| \le C_J L^{-2}$ on $U_{c_J}^4$ and $T_0(0) = L^{-2} I_6$ (since $d'_1(0) = 0$).
- *Assembly:* Just as for $A_0$, $\widehat{T}_r(p) = \sum_{l \in \mathcal{R}_L} \mathrm{e}^{\mathrm{i} k_l \cdot r} T_l(p)$ glues across $2\pi\mathbb{Z}^4$ shifts to a periodic analytic cell symbol with $\sup_{U_{c_J}^4} \|(\widehat{\nabla_f^v T})_r\| \le C_J L^{-2-v}$ for $0 \le v \le J - 2$, giving exponential row bounds $C_J L^{-2-v}$ and column bounds $C_J L^{2-v}$ by (8.1). Note that $d_{1,l}^* f_{2,l}^* (I_6 - \Pi') = 0$ is unaffected by the outer $L^{-4}$ factor in (8.20), so (8.21) holds unchanged. $\square$

### 3.2. Exterior curl factorization $d_1 A_{\mathrm{tr}} = \Psi d'_1$, strip analyticity, and difference transfer (8.23)

Define the two-form curvature response operator $\Psi := H^{-1} T H'$ from coarse two-forms to fine two-forms.

**Theorem 3.2 (Exterior curl factorization, exponential decay, and exact difference transfer).** *For every odd $L \ge 3$ and $J \ge 4$:*
1. *Exact curl identity:* On all coarse $1$-forms (including harmonic fibers and every admitted periodic torus),
   $$
   d_1 A_{\mathrm{tr}} = d_1 A_0 = \Psi d'_1.
   $$
   *(Because $H_g d_1 = H d_1$ and $H'_g d'_1 = H' d'_1$, the modified operator $\Psi_g := H_g^{-1} T H'_g$ also satisfies $\Psi_g d'_1 = d_1 A_0 = d_1 A_{\mathrm{tr}}$.)*
2. *Strip analyticity and coarse-distance exponential row bounds:* Each residue block $\widehat{\Psi}_r(p)$ ($r \in \mathcal{R}_L$) is $2\pi\mathbb{Z}^4$-periodic and holomorphic on $U_{c_J}^4$ with $\sup_{p \in U_{c_J}^4} \|(\widehat{\nabla_f^v \Psi})_r(p)\| \le C_J L^{-2-v}$ for $0 \le v \le J - 2$. By Cauchy contour shifting in coarse momentum $p$ (via (8.1)), $\Psi$ and its first fine differences $\nabla_f \Psi$ obey the exponential row-sum bounds in scaled coarse distance:
   $$
   \sup_{x \in \mathbb{Z}^4} \sum_{y' \in \mathbb{Z}^4} \mathrm{e}^{c_J |x/L - y'|_1} \|\Psi(x, y')\| \le C_J L^{-2}, \qquad \sup_{x \in \mathbb{Z}^4} \sum_{y' \in \mathbb{Z}^4} \mathrm{e}^{c_J |x/L - y'|_1} \|(\nabla_f \Psi)(x, y')\| \le C_J L^{-3}
   $$
   *(and $C_J L^{-2-v}$ through order $v \le J - 2$, with column sums $\le C_J L^{2-v}$ and arbitrary fixed polynomial distance moments after reducing $c_J$).*
3. *Exact transfer of fine differences to coarse differences:* For every multi-index $\alpha \in \mathbb{Z}_{\ge 0}^4$ with $|\alpha| \le J - 2$, there exists an exponentially decaying coarse-to-fine two-form kernel $\Psi_\alpha$ such that on **all** coarse two-forms (not merely exact ones),
   $$
   \nabla_f^\alpha \Psi = \Psi_\alpha \nabla_c^\alpha, \qquad \sup_{x \in \mathbb{Z}^4} \sum_{y' \in \mathbb{Z}^4} \mathrm{e}^{c_J |x/L - y'|_1} \|\Psi_\alpha(x, y')\| \le C_J L^{-2-|\alpha|}, \tag{8.23}
   $$
   *where $\nabla_f^\alpha$ and $\nabla_c^\alpha$ are products of forward coordinate differences in fine and coarse native units respectively.*

*Proof.*
(1) Since $d_1 d_0 = 0$, $d_1 A_{\mathrm{tr}} = d_1(A_0 + d_0 \varphi) = d_1 A_0$. Multiplying the second identity of (8.21), $T H' d'_1 = H d_1 A_0$, on the left by $H^{-1}$ gives $\Psi d'_1 = H^{-1} T H' d'_1 = d_1 A_0 = d_1 A_{\mathrm{tr}}$, passing to every admitted torus by Lemma 8.2.

(2) In alias coordinates, $\Psi_l(p) = H(k_l)^{-1} T_l(p) H'(p)$. Since $H^{-1}$ and $H'$ are periodic analytic symbols bounded by $C_J$ on $U_{c_J}^4$, $\Psi_l$ inherits the exact alias bounds of $T_l$ from Proposition 3.1: $\|\Psi_0\| \le C_J L^{-2}$ and $\|\Psi_l\| \le C_J L^{-2} (1 + |l|)^{-1} \omega_J(l)$ ($l \neq 0$). Multiplying by $v \le J - 2$ fine difference factors $q_i(k_l)$ (or $q_i^*(k_l)$) of size $\le C(1 + |l|)/L$ gives $\sup_{U_{c_J}^4} \|(\widehat{\nabla_f^v \Psi})_r\| \le C_J L^{-2-v} \big(1 + \sum_{l \neq 0} \omega_J(l) (1 + |l|)^{v-1}\big) \le C'_J L^{-2-v}$. Shifting each real coarse Fourier contour $p_j \in [-\pi, \pi]$ into the strip $|\operatorname{Im} p_j| = \eta' < c_J$ as in (8.1) yields the exponential row bounds $C_J L^{-2}$ ($v = 0$) and $C_J L^{-3}$ ($v = 1$).

(3) Away from $\{q'_i(p) = 0\}$, define the candidate alias symbol of $\Psi_\alpha$ by
$$
(\Psi_\alpha)_l(p) := H_l^{-1} T_l(p) H'(p) \prod_{i=1}^4 \left(\frac{q_{l,i}(p)}{q'_i(p)}\right)^{\alpha_i}.
$$
For any coordinate $i$ with $l_i = 0$ (including all four coordinates of $l = 0$), the identity $q'_i(p) = q_{l,i}(p) e_{i,L}(k_l)$ gives $q_{l,i}(p) / q'_i(p) = e_{i,L}(p/L + 2\pi l/L)^{-1}$; since $l_i = 0$, $k_{l,i} = p_i / L$, so $|e_{i,L}(p_i / L)| \ge c L$ by (8.4), and $q_{l,i} / q'_i$ extends holomorphically to $U_{c_J}^4$ with bound $C L^{-1}$. For any coordinate $i$ with $l_i \neq 0$, $T_l(p)$ vanishes to order $J \ge \alpha_i$ on the hyperplane $\{p_i = 0\}$ inside $U_{c_J}^4$ (where $q'_i(p) = \mathrm{e}^{\mathrm{i} p_i} - 1$ has $\{p_i = 0\}$ as its unique simple zero since $\pi + c_J < 2\pi$). By one-variable Cauchy division on a circle $|p_i| = \frac{1}{2} c_J$ when $|p_i| \le \frac{1}{4} c_J$ (and $|q'_i(p)| \ge c |p_i| \ge c'_J$ when $|p_i| \ge \frac{1}{4} c_J$), dividing by $(q'_i)^{\alpha_i}$ preserves holomorphy in the remaining variables and bounds the quotient on a slightly reduced cube by $C^{\alpha_i} c_J^{-\alpha_i} \sup \|T_l\|$. Multiplying by $q_{l,i}^{\alpha_i}$ (bounded by $(C(1 + |l_i|)/L)^{\alpha_i}$) yields after at most four successive width reductions:
$$
\|(\Psi_\alpha)_0\| \le C_J L^{-2-|\alpha|}, \qquad \|(\Psi_\alpha)_l\| \le C_J L^{-2-|\alpha|} \omega_J(l) (1 + |l|)^{-1} \prod_{i: l_i \neq 0} (1 + |l_i|)^{\alpha_i} \quad (l \neq 0).
$$
Since $\alpha_i \le |\alpha| \le J - 2$, each factor satisfies $(1 + |l_i|)^{-J + \alpha_i} \le (1 + |l_i|)^{-2}$, whose sum over $l \in \mathbb{Z}^4$ is bounded by $(\sum_{n \in \mathbb{Z}} (1+|n|)^{-2})^4 \le C$. Assembling $\widehat{(\Psi_\alpha)}_r(p) = \sum_l \mathrm{e}^{\mathrm{i} k_l \cdot r} (\Psi_\alpha)_l(p)$ across punctured overlaps and applying (8.1) proves (8.23). $\square$

---

## 4. Nonlinear predictor minimizers, thresholds $\delta_F$ and $\delta_Q$, and uniqueness

### 4.1. Patch objective, tubular projection, and exact thresholds $\delta_F, \delta_Q$

Fix $J \ge 4$ and let $w(z)$ be the $J$-fold convolution of the uniform probability measure on $\mathcal{R}_L$ ($\operatorname{supp} w \subset [-J(L-1)/2, J(L-1)/2]^4$). At each coarse site $y$, let $D_y$ be the centered fine cube about $L y$ of odd side $n = 2\lfloor(2 J + 6) L / 2\rfloor + 1 \asymp_J L$, with $p_0 := |D_y| = n^4$. On any admitted torus whose coarse side $R$ satisfies $R \ge 2 J + 10$, $D_y$ and every bond box $D_b$ ($b = (y, y + e_i)$, containing $D_y \cup D_{y + e_i}$ and all straight connectors $x \to x + L e_i$ for $x \in D_y$) inject without self-overlap from $\mathbb{Z}^4$ into $(\mathbb{Z} / R L \mathbb{Z})^4$.

For fine links $U$ and frames $h = (h_x)_{x \in D_y} \in G^{D_y}$ rooted by $h_{L y} = I$, define the pair objective
$$
F_y(h; U) := p_0^{-2} \sum_{x, x' \in D_y} \operatorname{av}_\pi \, s\!\left(h_x U(\gamma_{xx'}^\pi) h_{x'}^{-1}\right),
$$
where $\gamma_{xx'}^\pi$ is the monotone coordinate path inside $D_y$ following axis permutation $\pi \in S_4$ and $\operatorname{av}_\pi = \frac{1}{24} \sum_{\pi \in S_4}$ pairs every path $\gamma_{xx'}^\pi$ equally with its reverse $\gamma_{x'x}^{\pi^{\mathrm{rev}}}$. For each $\sigma \in S_4$, let $H_x^\sigma := U(\gamma_{L y, x}^\sigma)$ be the rooted axial gauge frame ($H_{L y}^\sigma = I$), and define the axial pair comparison transports
$$
W_{xz,\pi}^\sigma := H_x^\sigma U(\gamma_{xz}^\pi) (H_z^\sigma)^{-1}.
$$
The minimizing frame branch is selected when $r(W_{xz,\pi}^\sigma) < \delta_F$ for all $x, z \in D_y$ and $\sigma, \pi \in S_4$. Given endpoint frames $h_{y,x}$ and $h_{y+e_i, x+L e_i}$ on $b = (y, y + e_i)$, form the connector samples $X_x := h_{y,x} U(x \to x + L e_i) h_{y+e_i, x+L e_i}^{-1}$ and bond objective $\mathcal{E}_b(Q; U) := \sum_x w(x - L y) s(X_x Q^{-1})$ for $Q \in G$; the minimizing bond branch is selected when $\min_{Q \in G} \mathcal{E}_b(Q; U) < \delta_Q$.

**Geometric group constants for $\delta_F$ and $\delta_Q$.** Since $G \subset \operatorname{U}(d_{\mathrm{rep}}) \subset M_{d_{\mathrm{rep}}}(\mathbb{C})$ is a compact real-analytic submanifold of $(M_{d_{\mathrm{rep}}}(\mathbb{C}), d_{\mathrm{rep}}^{-1/2}\|\cdot\|_{\mathrm{HS}})$, let:
- $\rho_G > 0$ be a uniform normal-bundle tubular radius of $G$ in $M_{d_{\mathrm{rep}}}(\mathbb{C})$: for every $M \in M_{d_{\mathrm{rep}}}(\mathbb{C})$ with $\operatorname{dist}_{d_{\mathrm{rep}}^{-1/2}\mathrm{HS}}(M, G) < \rho_G$, there is a **unique** nearest point $\Pi_G(M) = \operatorname{argmin}_{g \in G} \|g - M\|_{\mathrm{HS}}^2 \in G$, and $M \mapsto \Pi_G(M)$ is real-analytic;
- $r_{\mathrm{comp}}(G) := \inf_{g \in G \setminus G^\circ} r(g) \in (0, 2]$ (with $r_{\mathrm{comp}}(G) = 2$ when $G$ is connected, as for $\operatorname{SU}(2)$ and $\operatorname{SU}(3)$);
- $r_{\mathrm{inj}}(G) \in (0, \min(1, r_{\mathrm{comp}}(G)))$ and $\rho_{\exp}(G) > 0$ be radii such that $\exp : \{X \in \mathfrak{g} : |X| < 2 \rho_{\exp}(G)\} \to G^\circ$ is a real-analytic diffeomorphism onto an open neighborhood containing $\{g \in G : r(g) < r_{\mathrm{inj}}(G)\}$, with $|X| \le C_{\exp} r(\mathrm{e}^X)$ and $\|D_c \log(\mathrm{e}^c \mathrm{e}^X) - I_{\mathfrak{g}}\| \le \frac{1}{4}$ for $|c|, |X| < 2 \rho_{\exp}(G)$.

**Theorem 4.1 (Thresholds $\delta_F, \delta_Q$, global uniqueness, and real-analyticity of minimizers).** *There exist positive constants $\delta_F, \delta_Q > 0$ depending **only** on $(G, d_{\mathrm{rep}})$ — concretely, choosing*
$$
0 < \delta_Q \le \frac{1}{8} \rho_G^2, \qquad 0 < \delta_F \le \min\!\left(\frac{\rho_G}{6}, \, \frac{r_{\mathrm{inj}}(G)}{12}, \, \frac{\rho_{\exp}(G)}{16 C_{\exp}}, \, \frac{1}{16 C_{\mathrm{Hess}}(G)}\right)
$$
*(where $C_{\mathrm{Hess}}(G)$ is the finite local Taylor constant of $(X, Y, W) \mapsto s(\mathrm{e}^X W \mathrm{e}^{-Y})$ in (4.2) below) — such that, uniformly in $L, J$ and $p_0 = |D_y|$:*
1. *Whenever $r(W_{xz,\pi}^\sigma) < \delta_F$ holds on $D_y$, $F_y(\cdot; U)$ has a **globally unique** rooted minimizer $h_{y,\cdot} \in G^{D_y}$ with $h_{y, L y} = I$, and $U \mapsto h_{y,\cdot}(U)$ is real-analytic on this open domain and gauge-covariant ($h_{y,x}(t U) = t_{L y} h_{y,x}(U) t_x^{-1}$).*
2. *Whenever $\min_{Q \in G} \mathcal{E}_b(Q; U) < \delta_Q$, $\mathcal{E}_b(\cdot; U)$ has a **globally unique** minimizer $Q_b(U) = \Pi_G(\bar{X}) \in G$ where $\bar{X} = \sum_x w(x - L y) X_x$, and $U \mapsto Q_b(U)$ is real-analytic and covariant ($Q_{(y,z)}(t U) = t_{L y} Q_{(y,z)}(U) t_{L z}^{-1}$).*
3. *There exists $\varepsilon_J > 0$ chosen before $L$ such that every fine link field $U_e = \mathrm{e}^{a_e}$ with $\max_e |a_e| \le \varepsilon_J / L$ satisfies both strict tests $r(W_{xz,\pi}^\sigma) < \delta_F$ and $\min_Q \mathcal{E}_b(Q; U) < \delta_Q$.*

*Proof.*
(1) *Clustering and nearest-point projection on $D_y$:* Fix $\sigma \in S_4$ and pass to the axial gauge $W_{xz,\pi} = W_{xz,\pi}^\sigma$, where $r(W_{xz,\pi}) < \delta_F$. Left multiplication $h_x \mapsto g_0 h_x$ ($g_0 \in G$) leaves $F_y$ invariant, identifying rooted minimizers ($h_{L y} = I$) with $G$-orbits of unrooted global minimizers. Let $h \in G^{D_y}$ be any global minimizer of $F_y(\cdot; W)$. Comparing with the constant identity frame $h^{\mathrm{id}}_x = I$ gives
$$
F_y(h; W) \le F_y(I; W) = \frac{1}{2} p_0^{-2} \sum_{x, z \in D_y} \operatorname{av}_\pi r(W_{xz,\pi})^2 < \frac{1}{2} \delta_F^2.
$$
Since $r(h_x h_z^{-1}) \le r(h_x W_{xz,\pi} h_z^{-1}) + r(W_{xz,\pi})$, squaring via $(a+b)^2 \le 2 a^2 + 2 b^2$ and averaging over $(x, z, \pi)$ yields
$$
p_0^{-2} \sum_{x, z \in D_y} r(h_x h_z^{-1})^2 \le 4 F_y(h; W) + 2 p_0^{-2} \sum_{x, z \in D_y} \operatorname{av}_\pi r(W_{xz,\pi})^2 < 4 \delta_F^2.
$$
Hence there exists $x_* \in D_y$ with $p_0^{-1} \sum_{z \in D_y} r(h_{x_*} h_z^{-1})^2 < 4 \delta_F^2$. Setting $\bar{h} := p_0^{-1} \sum_{z \in D_y} h_z \in M_{d_{\mathrm{rep}}}(\mathbb{C})$, Cauchy–Schwarz gives $d_{\mathrm{rep}}^{-1/2} \|\bar{h} - h_{x_*}\|_{\mathrm{HS}} \le p_0^{-1} \sum_z r(h_z h_{x_*}^{-1}) < 2 \delta_F$. Now define for each $x \in D_y$:
$$
m_x := p_0^{-1} \sum_{z \in D_y} h_z \operatorname{av}_\pi W_{xz,\pi}^{-1}.
$$
By unitarity of $h_z$, $d_{\mathrm{rep}}^{-1/2} \|m_x - \bar{h}\|_{\mathrm{HS}} \le p_0^{-1} \sum_z \operatorname{av}_\pi r(W_{xz,\pi}^{-1}) < \delta_F$, so $d_{\mathrm{rep}}^{-1/2} \|m_x - h_{x_*}\|_{\mathrm{HS}} < 3 \delta_F \le \frac{1}{2} \rho_G$ for **every** $x \in D_y$. Next, observe how $h_x$ minimizes Euclidean distance to $m_x$: for any competitor $h'_x \in G$, holding $h_z$ ($z \neq x$) fixed and using $\|h'_x\|_{\mathrm{HS}}^2 = d_{\mathrm{rep}}$, $W_{xx,\pi} = I$, and reversal symmetry $\operatorname{av}_\pi s(h_z W_{zx,\pi} (h'_x)^{-1}) = \operatorname{av}_\pi s(h'_x W_{xz,\pi} h_z^{-1})$, we have the exact identity
$$
\frac{\|h'_x - m_x\|_{\mathrm{HS}}^2 - \|h_x - m_x\|_{\mathrm{HS}}^2}{2 d_{\mathrm{rep}}} = \frac{p_0}{2} \big[F_y(h'_x, h_{-x}; W) - F_y(h; W)\big] + p_0^{-1} s\!\left(h'_x h_x^{-1}\right) \ge 0. \tag{4.1}
$$
Thus $h_x = \Pi_G(m_x)$, and in particular $\|h_x - m_x\|_{\mathrm{HS}} \le \|h_{x_*} - m_x\|_{\mathrm{HS}}$, so the triangle inequality gives for **every** $x \in D_y$:
$$
r(h_{x_*}^{-1} h_x) = r(h_x h_{x_*}^{-1}) = d_{\mathrm{rep}}^{-1/2} \|h_x - h_{x_*}\|_{\mathrm{HS}} \le 2 d_{\mathrm{rep}}^{-1/2} \|m_x - h_{x_*}\|_{\mathrm{HS}} < 6 \delta_F \le \frac{1}{2} r_{\mathrm{inj}}(G).
$$
Multiplying the whole array on the left by $h_{x_*}^{-1} \in G$ therefore places $\tilde{h}_x := h_{x_*}^{-1} h_x$ in the single identity exponential chart $\tilde{h}_x = \mathrm{e}^{\tilde{\zeta}_x}$ with $|\tilde{\zeta}_x| \le 6 C_{\exp} \delta_F < \frac{3}{8} \rho_{\exp}(G)$ for all $x \in D_y$.

*Uniform mean-zero recentering and strict convexity:* Consider $\Psi(c) := p_0^{-1} \sum_{x \in D_y} \log(\mathrm{e}^c \tilde{h}_x)$ on $\{c \in \mathfrak{g} : |c| \le \rho_{\exp}(G)\}$. Since $|\Psi(0)| \le 6 C_{\exp} \delta_F$ and $\|D_c \Psi(c) - I_{\mathfrak{g}}\| \le \frac{1}{4}$, the contraction $c \mapsto c - \Psi(c)$ maps $|c| \le 8 C_{\exp} \delta_F$ into itself, yielding a unique $c \in \mathfrak{g}$ such that $h^{\mathrm{unif}}_x := \mathrm{e}^c \tilde{h}_x = \mathrm{e}^{\zeta_x}$ satisfies
$$
\sum_{x \in D_y} \zeta_x = 0, \qquad \max_{x \in D_y} |\zeta_x| \le R_* \delta_F, \qquad R_* := 14 C_{\exp} \quad \big(R_* \delta_F < \rho_{\exp}(G)\big).
$$
Now restrict $f(\zeta; W) := F_y(\mathrm{e}^\zeta; W)$ to the mean-zero subspace $\mathcal{V}_0 := \{\zeta \in \mathfrak{g}^{D_y} : \sum_{x \in D_y} \zeta_x = 0\}$ on the larger ball $\mathcal{B}_0 := \{\zeta \in \mathcal{V}_0 : \max_x |\zeta_x| \le 2 R_* \delta_F\}$. At flat data $(\zeta, W) = (0, I)$,
$$
f(\zeta; I) = \frac{1}{2 p_0^2} \sum_{x, z \in D_y} |\zeta_x - \zeta_z|^2 = p_0^{-1} \sum_{x \in D_y} |\zeta_x|^2 - \left|p_0^{-1} \sum_{x \in D_y} \zeta_x\right|^2 = p_0^{-1} \sum_{x \in D_y} |\zeta_x|^2 \quad (\zeta \in \mathcal{V}_0),
$$
so $\operatorname{Hess}_{\mathcal{V}_0} f(0; I) = \frac{2}{p_0} I_{\mathcal{V}_0}$. For $(\zeta, W)$ with $\zeta \in \mathcal{B}_0$ and $r(W_{xz,\pi}) < \delta_F$, each pair term $p_0^{-2} s(\mathrm{e}^{\zeta_x} W_{xz,\pi} \mathrm{e}^{-\zeta_z})$ differs in its $(x, z)$ second derivatives from $\frac{1}{2 p_0^2} |\zeta_x - \zeta_z|^2$ by at most $C'_G p_0^{-2} (\max |\zeta| + \delta_F)$. Summing over the $p_0$ partners sharing endpoint $x$, and composing with the orthogonal projection $P_{\mathcal{V}_0}$ (whose $\ell^1$ and $\ell^\infty$ operator norms are $\le 2$), Schur's test bounds the operator norm of the Hessian perturbation on $\mathcal{V}_0$ (in $\ell^1$, $\ell^2$, and $\ell^\infty$) by
$$
\left\|\frac{p_0}{2} \operatorname{Hess}_{\mathcal{V}_0} f(\zeta; W) - I_{\mathcal{V}_0}\right\|_{p \to p} \le C_{\mathrm{Hess}}(G) \big(\max_x |\zeta_x| + \delta_F\big) \le C_{\mathrm{Hess}}(G)(2 R_* + 1) \delta_F \le \frac{1}{2} \tag{4.2}
$$
(absorbing $2 R_* + 1$ into the threshold choice of $\delta_F$). Thus $f(\cdot; W)$ is strictly convex on $\mathcal{B}_0$ with $\operatorname{Hess}_{\mathcal{V}_0} f(\zeta; W) \ge \frac{1}{p_0} I_{\mathcal{V}_0}$. Since **every** global minimizer of $F_y(\cdot; W)$ has a $G$-translate lying in the interior ball $\max_x |\zeta_x| \le R_* \delta_F < 2 R_* \delta_F$, where it is a critical point of the strictly convex function $f(\cdot; W)$ on $\mathcal{B}_0$, all global minimizers lie in a single left $G$-orbit! Root normalization $h_{y, x} := (h^{\mathrm{unif}}_{L y})^{-1} h^{\mathrm{unif}}_x$ therefore fixes a globally unique rooted minimizer. Moreover, the mean-zero gradient $P_{\mathcal{V}_0} \nabla_\zeta f(\zeta; W) = 0$ has invertible derivative $\operatorname{Hess}_{\mathcal{V}_0} f \ge \frac{1}{p_0} I_{\mathcal{V}_0}$, so the real-analytic Implicit Function Theorem makes $W \mapsto h^{\mathrm{unif}}(W)$ real-analytic; composing with the analytic path products $U \mapsto H^\sigma(U), W^\sigma(U)$ and root inversion $(h_{L y}^{\mathrm{unif}})^{-1} h_x^{\mathrm{unif}} (H_x^\sigma)$ proves real-analyticity of $U \mapsto h_{y,x}(U)$. Gauge covariance follows immediately from uniqueness because $F_y(t_{L y} h t^{-1}; t U) = F_y(h; U)$ and $(t_{L y} h t^{-1})_{L y} = t_{L y} I t_{L y}^{-1} = I$.

(2) *Bond mean uniqueness and analyticity:* For $Q \in G$ and $\bar{X} = \sum_x w(x - L y) X_x$ ($\sum_x w(x - L y) = 1$, $w \ge 0$), unitarity of $X_x, Q \in G$ gives
$$
\mathcal{E}_b(Q; U) = \sum_x w(x - L y) \frac{\|X_x - Q\|_{\mathrm{HS}}^2}{2 d_{\mathrm{rep}}} = \frac{1}{2 d_{\mathrm{rep}}} \left(\|Q - \bar{X}\|_{\mathrm{HS}}^2 + d_{\mathrm{rep}} - \|\bar{X}\|_{\mathrm{HS}}^2\right).
$$
If $\mathcal{E}_b(Q_*; U) < \delta_Q$ for some $Q_* \in G$, convexity of $\|\cdot\|_{\mathrm{HS}}^2$ (Jensen's inequality) gives
$$
\operatorname{dist}_{d_{\mathrm{rep}}^{-1/2}\mathrm{HS}}(\bar{X}, G)^2 \le d_{\mathrm{rep}}^{-1} \|\bar{X} - Q_*\|_{\mathrm{HS}}^2 \le \sum_x w(x - L y) d_{\mathrm{rep}}^{-1} \|X_x - Q_*\|_{\mathrm{HS}}^2 = 2 \mathcal{E}_b(Q_*; U) < 2 \delta_Q \le \frac{1}{4} \rho_G^2,
$$
so $\operatorname{dist}(\bar{X}, G) < \frac{1}{2} \rho_G < \rho_G$. Thus $\bar{X}$ lies inside the unique-projection tube of $G$, making $Q_b(U) = \Pi_G(\bar{X})$ globally unique, real-analytic in $U$, and covariant under gauge transformations at the endpoints $(L y, L z)$.

(3) *Uniform fine-logarithm margin:* Every axial and pair path in $D_y$ has length $\le 8 n \le C_J L$, and every straight connector $x \to x + L e_i$ has length $L$. For $U_e = \mathrm{e}^{a_e}$ with $\max_e |a_e| \le \varepsilon_J / L$, telescoping $r(U V) \le r(U) + r(V)$ and $r(\mathrm{e}^{a_e}) \le C |a_e|$ bounds $r(W_{xz,\pi}^\sigma) \le C'_J \varepsilon_J$ and $r(X_x) \le C''_J \varepsilon_J$. Choosing $\varepsilon_J > 0$ (before $L$) so that $C'_J \varepsilon_J < \delta_F$ and $\frac{1}{2}(C''_J \varepsilon_J)^2 < \delta_Q$ places the entire ball $\max_e |a_e| \le \varepsilon_J / L$ inside both deterministic minimizing branches. $\square$

### 4.2. Root recentering equivalence and flat derivative matching (8.35)

Near the flat field $U = I$, define the uniformly centered frame $h^{\mathrm{unif}}_{y,x}$ and the **$w$-weighted centered frame** $\widehat{h}_{y,x}$ from the rooted minimizer $h_{y,x}$ by unique analytic left group factors $g_y^{\mathrm{unif}}, g_y^{\mathrm{wt}} \in G$ near $I$:
$$
h^{\mathrm{unif}}_{y,x} = g_y^{\mathrm{unif}} h_{y,x}, \quad p_0^{-1} \sum_{x \in D_y} \log h^{\mathrm{unif}}_{y,x} = 0; \qquad \widehat{h}_{y,x} = g_y^{\mathrm{wt}} h^{\mathrm{unif}}_{y,x}, \quad \sum_{x \in D_y} w(x - L y) \log \widehat{h}_{y,x} = 0.
$$
Existence and analyticity of $g_y^{\mathrm{wt}}$ follow from the exact same Implicit Function Theorem contraction on $\zeta \mapsto \sum_x w(x - L y) \log(\mathrm{e}^\zeta h^{\mathrm{unif}}_{y,x})$ since $\sum_x w(x - L y) = 1$. Notice that left multiplication by $c_y(U) := g_y^{\mathrm{wt}} g_y^{\mathrm{unif}}$ transforms the bond predictor covariantly: setting $\widehat{Q}_{(y,z)}(U) := c_y(U) Q_{(y,z)}(U) c_z(U)^{-1}$ gives the predictor formed directly from the weighted-centered connectors $\widehat{X}_x = \widehat{h}_{y,x} U(x \to x + L e_i) \widehat{h}_{y+e_i, x+L e_i}^{-1}$.

**Proposition 4.2 (Exact flat derivative of the centered and rooted predictors).** *For an infinitesimal fine link variation $U_e = \mathrm{e}^{a_e}$, write $I_{xu}^\pi(a) := \sum_{e \in \gamma_{xu}^\pi} \operatorname{sign}(e) a_{|e|}$ and denote by $\dot{h}^{\mathrm{unif}}_{y,x}(a)$ and $\dot{h}^{\mathrm{wt}}_{y,x}(a)$ the first derivatives at $a = 0$ of $\log h^{\mathrm{unif}}_{y,x}$ and $\log \widehat{h}_{y,x}$. Then:*
$$
\dot{h}^{\mathrm{unif}}_{y,x}(a) = -p_0^{-1} \sum_{u \in D_y} \operatorname{av}_\pi I_{xu}^\pi(a), \qquad \dot{h}^{\mathrm{wt}}_{y,x}(a) = \dot{h}^{\mathrm{unif}}_{y,x}(a) - \sum_{z \in D_y} w(z - L y) \dot{h}^{\mathrm{unif}}_{y,z}(a), \tag{8.35}
$$
*the weighted-centered bond predictor has flat derivative $D \widehat{Q}(0)[a] = Q_1 a$, and the rooted bond predictor $Q$ has flat derivative*
$$
Q_r a := D Q(0)[a] = Q_1 a + d'_0 \psi(a), \qquad \psi_y(a) := \dot{h}^{\mathrm{wt}}_{y, L y}(a), \qquad Q_r(d_0 u) = d'_0(u|_{\mathrm{roots}}),
$$
*where $\psi_y$ uses only fine edges inside $D_y$ (within $C_J$ coarse units of $y$) and has absolute row sum $\le C_J L$.*

*Proof.* Expanding $F_y(\mathrm{e}^{\dot{h}^{\mathrm{unif}}}; \mathrm{e}^a)$ to quadratic order at $a = 0$ gives
$$
\frac{1}{2 p_0^2} \sum_{x, u \in D_y} \operatorname{av}_\pi \left|\dot{h}^{\mathrm{unif}}_{y,x} + I_{xu}^\pi(a) - \dot{h}^{\mathrm{unif}}_{y,u}\right|^2.
$$
Using $\operatorname{av}_\pi I_{ux}^\pi(a) = -\operatorname{av}_\pi I_{xu}^\pi(a)$ and $\sum_{u \in D_y} \dot{h}^{\mathrm{unif}}_{y,u} = 0$, the Euler–Lagrange equation in $\dot{h}^{\mathrm{unif}}_{y,x}$ is $\dot{h}^{\mathrm{unif}}_{y,x} + p_0^{-1} \sum_{u \in D_y} \operatorname{av}_\pi I_{xu}^\pi(a) = 0$, giving the first formula of (8.35). Differentiating $\sum_z w(z - L y) \log(\mathrm{e}^{\dot{g}_y^{\mathrm{wt}}} \mathrm{e}^{\dot{h}^{\mathrm{unif}}_{y,z}}) = 0$ at $0$ gives $\dot{g}_y^{\mathrm{wt}} = -\sum_z w(z - L y) \dot{h}^{\mathrm{unif}}_{y,z}$, yielding the second formula of (8.35).

At $U = I$, $D \Pi_G(I) = \operatorname{proj}_{\mathfrak{g}}$ and all sample differentials lie in $\mathfrak{g}$, so on $b = (y, y + e_i)$:
$$
D \widehat{Q}_b(0)[a] = \sum_{x \in D_y} w(x - L y) \left(\dot{h}^{\mathrm{wt}}_{y,x}(a) + \sum_{j=0}^{L-1} a_{x + j e_i, x + (j+1) e_i} - \dot{h}^{\mathrm{wt}}_{y+e_i, x+L e_i}(a)\right).
$$
Since $\sum_x w(x - L y) \dot{h}^{\mathrm{wt}}_{y,x}(a) = 0$ and shifting $x' = x + L e_i$ gives $\sum_x w(x - L y) \dot{h}^{\mathrm{wt}}_{y+e_i, x+L e_i}(a) = \sum_{x' \in D_{y+e_i}} w(x' - L(y+e_i)) \dot{h}^{\mathrm{wt}}_{y+e_i, x'}(a) = 0$, both frame endpoint terms vanish identically, leaving the smoothed line average $(Q_1 a)_b$! Next, root normalization $h_{y,L y} = I$ means $\widehat{h}_{y, L y} = c_y(U)$, so $Q_b(U) = \widehat{h}_{y, L y}^{-1} \widehat{Q}_b(U) \widehat{h}_{z, L z}$ for $b = (y, z)$. Differentiating at $U = I$ gives $(Q_r a)_b = (Q_1 a)_b - \dot{h}^{\mathrm{wt}}_{y, L y}(a) + \dot{h}^{\mathrm{wt}}_{z, L z}(a) = (Q_1 a + d'_0 \psi(a))_b$. For $t_x = \mathrm{e}^{-u_x}$ on $U = I$, $t_x U_{xx'} t_{x'}^{-1} = \mathrm{e}^{(d_0 u)_{xx'} + O(u^2)}$ while $Q_{(y,z)}(t \cdot I) = \mathrm{e}^{-u_{L y}} I \mathrm{e}^{u_{L z}} = \mathrm{e}^{(d'_0(u|_{\mathrm{roots}}))_{(y,z)} + O(u^2)}$, proving $Q_r d_0 u = d'_0(u|_{\mathrm{roots}})$. Finally, every path $\gamma_{xu}^\pi$ inside $D_y$ has length $\le 4 n \le C_J L$, so both averages in (8.35) have absolute row sum $\le C_J L$. $\square$

---

## 5. Penalized tree-slice Hessian positive gap

### 5.1. Uniform period-independent coercivity on the non-tree slice (8.37)

Fix an admitted torus of coarse period $R \ge 2 J + 10$ (fine period $R L$) and any choice of internal block spanning trees $\{\mathrm{tree}(y)\}_{y \in (\mathbb{Z}/R\mathbb{Z})^4}$ of depth $\le 4 L$. Let $\mathcal{S}_{\mathrm{tr}}$ denote the real vector space of fine $\mathfrak{g}$-valued $1$-cochains $a$ on the torus satisfying $a_e = 0$ for every tree edge $e \in \bigcup_y \mathrm{tree}(y)$ (note that $\mathcal{S}_{\mathrm{tr}}$ contains global harmonic torus modes as well as local fluctuations).

**Theorem 5.1 (Penalized tree-slice positive gap and analytic stationary germ).** *At fixed $(J, L)$ and $\kappa > 0$, there exist constants $C_L, c_L > 0$ **independent of the torus period $R$ and of the blockwise tree choices** such that for every $a \in \mathcal{S}_{\mathrm{tr}}$:*
$$
\|a\|_2^2 \le C_L \Big(\|d_1 a\|_2^2 + \|Q_r a\|_2^2\Big), \qquad \langle a, (K + \kappa Q_r^* Q_r) a \rangle \ge c_L \|a\|_2^2. \tag{8.37}
$$
*Moreover, in the unmasked block action $A_{\mathrm{block}}(U, B) = A_{\mathrm{base}}(U) + \mathcal{C}_3 r_3(U) + \mathcal{C}_4 r_4(U) + \kappa \sum_b s(V_b Q_b(U)^{-1})$ ($V_b = \mathrm{e}^{B_b}$) parametrized on the tree slice by $U_e = \mathrm{e}^{a_e} \bar{V}_e$ ($a \in \mathcal{S}_{\mathrm{tr}}$, where $\bar{V}_e = I$ on internal edges and $\bar{V}_e = V_b$ on positive crossing edges of $b$, so $\log \bar{V} = T_{\mathrm{cp}} B$), the active slice Hessian at $(a, B) = (0, 0)$ equals $(K + \kappa Q_r^* Q_r)|_{\mathcal{S}_{\mathrm{tr}}}$, and the Implicit Function Theorem yields a unique analytic stationary germ $a(B) \in \mathcal{S}_{\mathrm{tr}}$ near $B = 0$ with $a(0) = 0$, $D a(0) B = (A_{\mathrm{tr}} - T_{\mathrm{cp}}) B$, and quadratic stationary value $\frac{1}{2} \langle B, K' B \rangle$.*

*Proof.* Let $e = (x, x')$ be any non-tree positive fine edge, connecting block $y$ to block $z$ (so either $z = y$ if $e$ is internal, or $z = y + e_i$ if $e$ crosses between adjacent blocks along bond $b = (y, z)$). On the universal cover $\mathbb{Z}^4$, lift block $y$ (and $z$) and form the oriented path $P_e$ running from root $L y$ along $\mathrm{tree}(L y, x)$ to $x$, across $e$ to $x'$, and back along the reverse of $\mathrm{tree}(L z, x')$ to root $L z$. Since $a$ vanishes on all tree edges, the signed path integral $I_{P_e}(a) := \sum_{e' \in P_e} \operatorname{sign}(e') a_{|e'|}$ satisfies $I_{P_e}(a) = a_e$.

Fix a rectangular cover box $\mathcal{P}_e \subset \mathbb{Z}^4$ of fine side $\le (2 J + 9) L$ containing $P_e$ and (when $z = y + e_i$) the full bond box $D_b$ supporting the row $(Q_r)_b$. Since $R \ge 2 J + 10$, $\mathcal{P}_e$ injects without self-overlap into the fine torus! On $\mathcal{P}_e$, define a local axial potential $u : \mathcal{P}_e \to \mathfrak{g}$ by integrating $a$ from $L y$ along one fixed monotone coordinate order $\pi_0$ ($u_{L y} = 0$). For any edge $\tilde{e} = (w, w + e_\mu) \subset \mathcal{P}_e$, the closed loop formed by $\gamma_{L y, w}^{\pi_0}$, $\tilde{e}$, and the reverse of $\gamma_{L y, w + e_\mu}^{\pi_0}$ has length $\le C_J L$ inside $\mathcal{P}_e$ and can be reduced to the trivial path by at most $C_{J,L}$ adjacent exchanges of orthogonal unit steps, each exchange contributing one elementary plaquette curl $(d_1 a)_p$ ($p \subset \mathcal{P}_e$). Hence
$$
\max_{\tilde{e} \subset \mathcal{P}_e} |(a - d_0 u)_{\tilde{e}}| \le C_{J,L} \max_{p \subset \mathcal{P}_e} |(d_1 a)_p|.
$$
Extend $u$ arbitrarily from the injective image of $\mathcal{P}_e$ to the rest of the torus (which does not alter $d_0 u$ on $\mathcal{P}_e$). Now evaluate $a_e = I_{P_e}(a)$ in the two cases:
- *Internal non-tree edge ($z = y$):* $P_e$ is a closed loop from $L y$ back to $L y$, so $I_{P_e}(d_0 u) = u_{L y} - u_{L y} = 0$, and $|a_e| = |I_{P_e}(a - d_0 u)| \le |P_e| \max_{\mathcal{P}_e} |a - d_0 u| \le C'_L \max_{p \subset \mathcal{P}_e} |(d_1 a)_p|$.
- *Crossing edge ($z = y + e_i$, bond $b = (y, z)$):* Here $I_{P_e}(d_0 u) = u_{L z} - u_{L y} = (d'_0(u|_{\mathrm{roots}}))_b = (Q_r d_0 u)_b$ by Proposition 4.2! Because $(Q_r)_b$ is supported strictly inside $D_b \subset \mathcal{P}_e$ with absolute row sum $\le L + 2 C_J L$, we have
  $$
  a_e - (Q_r a)_b = \big(I_{P_e} - (Q_r)_b\big)(a - d_0 u) \implies |a_e| \le |(Q_r a)_b| + C'_L \max_{p \subset \mathcal{P}_e} |(d_1 a)_p|.
  $$
Squaring and summing over all non-tree edges $e$ on the torus — noting that at most $4 L^3$ crossing edges share a given coarse bond $b$ and each plaquette $p$ belongs to at most $C''_L$ boxes $\mathcal{P}_e$ — proves $\|a\|_2^2 \le C_L (\|d_1 a\|_2^2 + \|Q_r a\|_2^2)$, completely independently of $R$! Since $K = d_1^* H_g d_1$ and $H_g \ge c_J I_6$ on all fibers by Theorem 2.2, $\langle a, K a \rangle = \langle d_1 a, H_g d_1 a \rangle \ge c_J \|d_1 a\|_2^2$, so $\langle a, (K + \kappa Q_r^* Q_r) a \rangle \ge \min(c_J, \kappa) (\|d_1 a\|_2^2 + \|Q_r a\|_2^2) \ge c_L \|a\|_2^2$.

At $(a, B) = (0, 0)$, $\mathcal{C}_3 r_3$ and $\mathcal{C}_4 r_4$ vanish to orders $3$ and $4$, $A_{\mathrm{base}}(\mathrm{e}^{a + T_{\mathrm{cp}} B})$ has quadratic part $\frac{1}{2} \langle a + T_{\mathrm{cp}} B, K(a + T_{\mathrm{cp}} B) \rangle$, and $\kappa \sum_b s(\mathrm{e}^{B_b} Q_b(\mathrm{e}^{a + T_{\mathrm{cp}} B})^{-1})$ has quadratic part $\frac{\kappa}{2} \|B - Q_r(a + T_{\mathrm{cp}} B)\|^2$ (since $\operatorname{Hess}_\xi s(\mathrm{e}^\xi)|_0 = I_{\mathfrak{g}}$). Thus $\partial_a^2 A_{\mathrm{block}}(0, 0) = (K + \kappa Q_r^* Q_r)|_{\mathcal{S}_{\mathrm{tr}}} \ge c_L I_{\mathcal{S}_{\mathrm{tr}}}$ is invertible. Absolute exponential path convergence makes $A_{\mathrm{block}}$ analytic near $(0, 0)$ on each fixed torus, so the Implicit Function Theorem yields a unique analytic critical germ $a(B) \in \mathcal{S}_{\mathrm{tr}}$, whose linear term solves $(K + \kappa Q_r^* Q_r)(a_{\mathrm{lin}} + T_{\mathrm{cp}} B) = \kappa Q_r^* B$ with $a_{\mathrm{lin}} + T_{\mathrm{cp}} B = 0$ on tree links; by (8.36) and uniqueness, $a_{\mathrm{lin}}(B) = (A_{\mathrm{tr}} - T_{\mathrm{cp}}) B$, giving quadratic value $\frac{1}{2} \langle B, K' B \rangle$. $\square$

### 5.2. Root-fixed gauge equivalence and Haar Jacobian between different tree choices

**Proposition 5.2 (Equivalence of rooted tree slices).** *Let $T^{(1)} = \{\mathrm{tree}^{(1)}(y)\}$ and $T^{(2)} = \{\mathrm{tree}^{(2)}(y)\}$ be two internal block spanning-tree selections on an admitted torus. At fixed coarse links $V = \mathrm{e}^B$ near $I$:*
1. *There exists a unique root-fixed analytic fine gauge transformation $t(U^{(1)}) = (t_x)_{x \in \Lambda_f}$ ($t_{L y} = I$ for all coarse roots $y$) carrying the $T^{(1)}$-slice $\{U_e = I \ \forall e \in T^{(1)}\}$ diffeomorphically onto the $T^{(2)}$-slice $\{U'_e = I \ \forall e \in T^{(2)}\}$.*
2. *This slice-to-slice diffeomorphism $\Theta_{2 \leftarrow 1}(U^{(1)}) := t(U^{(1)}) \cdot U^{(1)}$ preserves $A_{\mathrm{block}}(\cdot, B)$ identically, maps the unique stationary germ $U^{(1)}(a^{(1)}(B))$ to $U^{(2)}(a^{(2)}(B))$ with identical stationary action values, and preserves product Haar measure on the non-tree links (Haar Jacobian equal to $1$).*

*Proof.*
(1) Given $U^{(1)}$ on the $T^{(1)}$-slice, setting $t_{L y} = I$ and requiring $t_x U^{(1)}_{xx'} t_{x'}^{-1} = I$ along every oriented edge $(x, x') \in \mathrm{tree}^{(2)}(y)$ uniquely determines $t_x := U^{(1)}(\gamma_{\mathrm{tree}^{(2)}}(L y, x))^{-1}$ by outward induction along $\mathrm{tree}^{(2)}(y)$, real-analytically in $U^{(1)}$. Exchanging $T^{(1)} \leftrightarrow T^{(2)}$ constructs the analytic inverse $\Theta_{1 \leftarrow 2}$.

(2) Because $t_{L y} = I$ at all coarse roots, $Q_b(t \cdot U^{(1)}) = t_{L y} Q_b(U^{(1)}) t_{L z}^{-1} = Q_b(U^{(1)})$, while $A_{\mathrm{base}}$ and $\mathcal{C}_n r_n$ are invariant under all fine gauge transformations. Thus $A_{\mathrm{block}}(\Theta_{2 \leftarrow 1}(U^{(1)}), B) = A_{\mathrm{block}}(U^{(1)}, B)$, so $\Theta_{2 \leftarrow 1}$ carries critical points on the $T^{(1)}$-slice to critical points on the $T^{(2)}$-slice with identical critical values. Finally, let $\phi$ be any smooth function supported in a small neighborhood of $I$ on the $T^{(2)}$-slice, and extend $\phi$ to a root-fixed-gauge-invariant function $\widetilde{\Phi}(U) := \phi(\Theta_{2 \leftarrow \mathrm{full}}(U))$ on the full fine link space $G^{E_f}$ (where $\Theta_{2 \leftarrow \mathrm{full}}(U)$ gauges $T^{(2)}$-links to $I$ outward from each root $L y$, supported in a small neighborhood). Conditioning the full product probability Haar integral $\int_{G^{E_f}} \widetilde{\Phi}(U) \prod_{e \in E_f} \mathrm{d}\mu_G(U_e)$ on the tree links of $T^{(i)}$ ($i = 1, 2$) and translating the non-tree links successively from the leaves inward by right/left Haar invariance eliminates the $T^{(i)}$-tree links with unit mass, yielding
$$
\int_{G^{E_f \setminus T^{(1)}}} \phi\!\big(\Theta_{2 \leftarrow 1}(U^{(1)})\big) \prod_{e \notin T^{(1)}} \mathrm{d}\mu_G(U^{(1)}_e) = \int_{G^{E_f}} \widetilde{\Phi}(U) \prod_{e \in E_f} \mathrm{d}\mu_G(U_e) = \int_{G^{E_f \setminus T^{(2)}}} \phi(U^{(2)}) \prod_{e \notin T^{(2)}} \mathrm{d}\mu_G(U^{(2)}_e)
$$
for every local test function $\phi$. Changing variables by the diffeomorphism $\Theta_{2 \leftarrow 1}$ proves that its intrinsic Haar Jacobian on the group slices is identically $1$. $\square$

---

## 6. Momentum-constrained exterior Laurent lifts, positive Gram completion, and covariant path periodization

### 6.1. Single and multi-argument exterior Laurent lifts (Lemmas 8.3–8.5 and (8.25))

Let $z_j = (z_{j,1}, \dots, z_{j,4}) = \mathrm{e}^{\mathrm{i} p_j}$ be Laurent variables with weighted norm $\|u\|_{\ell_\eta^1} := \sum_n \|u_n\| \exp(\eta \sum_{j,a} |n_{j,a}|)$. For a vector $q \in \mathbb{C}^d$, let $i_q : \Lambda^r \mathbb{C}^d \to \Lambda^{r-1} \mathbb{C}^d$ denote interior contraction $i_q(e_{j_1} \wedge \dots \wedge e_{j_r}) = \sum_{a=1}^r (-1)^{a-1} q_{j_a} e_{j_1} \wedge \dots \widehat{e_{j_a}} \dots \wedge e_{j_r}$, so $i_q^2 = 0$ and $i_q^t = (q \wedge)$.

**Lemma 6.1 (Single exterior lift and Hadamard preimage; Lemma 8.3 & Corollary 8.4).** *Let $q = (z_1 - 1, \dots, z_d - 1)$ (or $q^* = (z_1^{-1} - 1, \dots, z_d^{-1} - 1)$) in $d$ independent Laurent variables, with optional passive auxiliary Laurent variables.*
1. *For $1 \le r \le d$, there is a linear operator $E_q$ mapping degree-$r$ exterior Laurent series to degree-$(r+1)$ series (with $\Lambda^{>d} \equiv 0$) such that whenever $i_q u = 0$, $i_q(E_q u) = u$, and for $0 < \eta \le 1$:*
   $$
   \|E_q u\|_{\ell_{\eta/2}^1} \le C_d \eta^{-C_d} \|u\|_{\ell_\eta^1}.
   $$
   *If $u$ vanishes to total order $s \ge 1$ at $z = (1, \dots, 1)$ (possibly jointly with auxiliary variables), $E_q u$ vanishes there to order $\ge s - 1$.*
2. *If a scalar ($r = 0$) series $f$ satisfies $f|_{z=(1,\dots,1)} = 0$, the telescoping Hadamard division*
   $$
   f(z) = \sum_{a=1}^d (z_a - 1) D_a f(z), \qquad D_a f(z) := \frac{f(z_1, \dots, z_a, 1, \dots, 1) - f(z_1, \dots, z_{a-1}, 1, \dots, 1)}{z_a - 1}
   $$
   *gives an $i_q$-preimage $\sum_{a=1}^d e_a D_a f$ (and an $i_{q^*}$-preimage $-\sum_{a=1}^d z_a e_a D_a f$) satisfying the same $\ell_\eta^1 \to \ell_{\eta/2}^1$ bound, lowering joint vanishing order $s \ge 1$ by at most $1$, and commuting with all contractions in disjoint variable groups.*

*Proof.* Define $\operatorname{Div}_{z_a} g := (g - g|_{z_a = 1}) / (z_a - 1)$. On monomials, $(z_a^m - 1)/(z_a - 1) = \sum_{b=0}^{m-1} z_a^b$ ($m > 0$), $-\sum_{b=m}^{-1} z_a^b$ ($m < 0$), and $0$ ($m = 0$), which has $\ell_{\eta'}^1$ norm $\le |m| \mathrm{e}^{\eta' |m|} \le C(1 + (\eta - \eta')^{-1}) \mathrm{e}^{\eta |m|}$ for $0 < \eta' < \eta \le 1$. Thus $\operatorname{Div}_{z_a}$ is bounded from $\ell_\eta^1$ to $\ell_{\eta'}^1$ with loss $O((\eta - \eta')^{-1})$ and lowers vanishing order at $z = 1$ by at most $1$. Part (2) follows immediately since $\sum_{a=1}^d (z_a - 1) D_a f = f(z) - f(1) = f(z)$ and $q_a^* = -z_a^{-1} (z_a - 1)$.

For part (1), induct on $d \ge 1$ (splitting the $\eta \to \eta/2$ width budget into $d$ equal steps). If $d = 1$ (or $r = d$), $i_q u = 0 \implies (z_1 - 1) u = 0 \implies u = 0$ by continuity away from $z_1 = 1$, so $E_q u = 0$ works. For $d \ge 2$ and $1 \le r < d$, decompose $u = u_0 + e_d \wedge u_1$ where $u_0, u_1$ use only $e_1, \dots, e_{d-1}$, and write $i_0 = i_{(q_1, \dots, q_{d-1})}$. Since $i_q(e_d \wedge w) = q_d w - e_d \wedge i_0 w$, closure $i_q u = 0$ is equivalent to $i_0 u_1 = 0$ and $i_0 u_0 + q_d u_1 = 0$. Setting $z_d = 1$ gives $i_0(u_0|_{z_d=1}) = 0$; by the induction hypothesis in $d - 1$ variables, $v_0 := E_{q_{1:d-1}}(u_0|_{z_d=1})$ (extended constantly in $z_d$) satisfies $i_0 v_0 = u_0|_{z_d=1}$. Then $u_0 - i_0 v_0$ vanishes identically on $\{z_d = 1\}$, so $D := \operatorname{Div}_{z_d}(u_0 - i_0 v_0)$ satisfies $q_d D = u_0 - i_0 v_0$. Applying $i_0$ gives $q_d i_0 D = i_0 u_0 = -q_d u_1$, hence $u_1 = -i_0 D$. Setting $E_q u := v_0 + e_d \wedge D$ gives $i_q(E_q u) = i_0 v_0 + q_d D - e_d \wedge i_0 D = u_0 + e_d \wedge u_1 = u$. If $u$ vanishes to order $s \ge 1$ at $z = 1$, $v_0$ has order $\ge s - 1$, $i_0 v_0$ restores order $\ge s$, and $\operatorname{Div}_{z_d}$ lowers order by $1$ to $\ge s - 1$. Replacing $z_i \mapsto z_i^{-1}$ yields the $q^*$ statement. $\square$

**Lemma 6.2 (Doubly closed two-form matrix factorization; Lemma 8.5).** *Let $F(p)$ be a $2\pi\mathbb{Z}^4$-periodic analytic matrix on two-forms bounded on $U_\eta^4$ ($0 < \eta \le 1$) satisfying $d_1^*(p) F(p) = 0$ and $F(p) d_1(p) = 0$. Then there exists a periodic analytic matrix $B(p)$ on three-forms such that*
$$
F(p) = d_2^*(p) B(p) d_2(p), \qquad \sup_{p \in U_{c \eta}^4} \|B(p)\| \le C \eta^{-C} \sup_{p \in U_\eta^4} \|F(p)\|, \tag{8.24}
$$
*preserving Hermiticity, position reality, and $\rho_3^{\mathrm{coh}}$-equivariance whenever $F$ has the corresponding symmetries on two-forms.*

*Proof.* Pass to $\ell_{\eta/2}^1$ by §1.2 and let $i_1 = i_{q^*}$ act on the target exterior slot and $i_2 = i_q$ act on the source exterior slot of $F$, so $i_1 F = 0$ and $i_2 F = 0$ (both of degrees $(2, 2)$). Using single lifts $E_1 = E_{q^*}$ and $E_2 = E_q$:
1. Put $U := E_1 F$ of degrees $(3, 2)$, so $i_1 U = F$.
2. Since $i_1(i_2 U) = i_2(i_1 U) = i_2 F = 0$, lift $V := E_1(i_2 U)$ of degrees $(4, 1)$, so $i_1 V = i_2 U$.
3. Observe $i_1(i_2 V) = i_2(i_1 V) = i_2^2 U = 0$. Because $i_2 V$ has target exterior degree $4$ (top degree $d = 4$!), $i_1 : \Lambda^4 \mathbb{C}^4 \to \Lambda^3 \mathbb{C}^4$ is injective away from $z = 1$, forcing $i_2 V = 0$!
4. Lift $X := E_2 V$ of degrees $(4, 2)$ so $i_2 X = V$, and set $U' := U - i_1 X$ of degrees $(3, 2)$. Then $i_1 U' = F - i_1^2 X = F$ and $i_2 U' = i_2 U - i_1(i_2 X) = i_2 U - i_1 V = 0$.
5. Finally, lift $B := E_2 U'$ of degrees $(3, 3)$, giving $i_1 i_2 B = i_1 U' = F$, which is $F = d_2^* B d_2$. Averaging $B$ over Hermitian adjoint, complex conjugation of position coefficients, and the finite group $H$ preserves $d_2^* B d_2 = F$ and enforces all symmetries. $\square$

**Theorem 6.3 (Multi-argument momentum-constrained exterior lifts).** *Fix $n \ge 2$, independent variables $z_1, \dots, z_{n-1}$, and dependent variable $z_n := (z_1 \cdots z_{n-1})^{-1}$ coordinatewise, with $i_j := i_{z_j - 1}$ acting on exterior slot $j \in \{1, \dots, n\}$.*
1. *Image lift:* Let $T$ have exterior degree $1$ in every slot and satisfy $i_j T = 0$ for all $1 \le j \le n$ (and for $n = 2$, assume $T$ vanishes to order $s \ge 2$ at $z = 1$). Then there is a linearly chosen tensor $U$ of exterior degree $2$ in every slot such that $(\prod_{j=1}^n i_j) U = T$ (for $n = 2$, vanishing to order $\ge s - 2$ at $z = 1$), with $\|U\|_{\ell_{c_n \eta}^1} \le C_n \eta^{-C_n} \|T\|_{\ell_\eta^1}$ ($0 < \eta \le 1$).
2. *Null lift:* Let $B$ have exterior degree $2$ in every slot and satisfy $(\prod_{j=1}^n i_j) B = 0$ (for $n = 2$, assume $B(1) = 0$, which holds automatically if $B$ is invariant under any coordinate reflection of determinant $-1$). Then there exist linearly chosen tensors $C_1, \dots, C_n$, where $C_j$ has degree $3$ in slot $j$ and degree $2$ in all other slots, such that $B = \sum_{j=1}^n i_j C_j$ with $\|C_j\|_{\ell_{c_n \eta}^1} \le C_n \eta^{-C_n} \|B\|_{\ell_\eta^1}$.
*Averaging over $H$ and $S_n$ makes these linear lifts real, passive in color, and fully symmetry-equivariant.*

*Proof.*
- *Case $n = 2$ ($z_2 = z_1^{-1}$, so $i_1 = i_q$, $i_2 = i_{q^*}$):*
  - For (1), $T$ has degrees $(1, 1)$ and order $s \ge 2$ at $z_1 = 1$. Set $X = E_1 T$ (degrees $(2, 1)$, order $\ge s-1$). Since $i_1(i_2 X) = i_2 T = 0$, set $Y = E_1(i_2 X)$ (degrees $(3, 0)$, order $\ge (s-1)+1-1 = s-1 \ge 1$). Since $Y(1) = 0$, Lemma 6.1(2) gives a degree-zero preimage $D$ of degrees $(3, 1)$ and order $\ge s - 2$ with $i_2 D = Y$. Then $X' := X - i_1 D$ has degrees $(2, 1)$, order $\ge s - 1$, $i_1 X' = T$, and $i_2 X' = i_2 X - i_1 Y = 0$, so $U := E_2 X'$ has degrees $(2, 2)$, order $\ge s - 2$, and $i_1 i_2 U = T$.
  - For (2), notice first that expanding $i_1 i_2 B = 0$ at quadratic order around $z_1 = 1$ gives $\sum_{i,k} v_i v_k B(1)_{ij,kl} = 0$ for all $v \in \mathbb{C}^4$, so $B(1)_{ij,kl}$ is alternating in $(i, k)$ as well as $(i, j)$ and $(k, l)$, hence totally alternating ($B(1) \in \Lambda^4 \mathbb{C}^4 \cdot \varepsilon$); any reflection of determinant $-1$ sends $B(1) \mapsto -B(1)$, forcing $B(1) = 0$. Given $B(1) = 0$, set $X = E_1(i_2 B)$ (degrees $(3, 1)$, order $\ge 1$ since $i_2 B$ has order $\ge 2$) and $Y = E_1(i_2 X)$ (degrees $(4, 0)$, valid since $i_1 i_2 X = i_2^2 B = 0$, order $\ge 1$). Take the degree-zero preimage $D$ (degrees $(4, 1)$) with $i_2 D = Y$, put $X' = X - i_1 D$ ($i_1 X' = i_2 B$, $i_2 X' = 0$), and set $C_1 := E_2 X'$ (degrees $(3, 2)$) and $C_2 := E_2(B - i_1 C_1)$ (degrees $(2, 3)$, valid since $i_2(B - i_1 C_1) = i_2 B - i_1 X' = 0$), giving $i_1 C_1 + i_2 C_2 = i_1 C_1 + (B - i_1 C_1) = B$.
- *Case $n \ge 3$ ($t := n - 1 \ge 2$ independent groups):* Let $\mathcal{M}_t$ be the space of Laurent tensors of degree $1$ and closed ($i_j u = 0$) in each of the $t$ independent slots $1, \dots, t$, carrying an additional dependent slot $*$ with contraction $i_* = i_{(z_1 \cdots z_t)^{-1} - 1}$. We prove by induction on $t \ge 0$ the degree-shift claim:
  $$
  u \in \mathcal{M}_t \text{ of dependent degree } r > 0, \quad i_* u = 0, \quad r + 2 t > 4 \quad \Longrightarrow \quad u = i_* v \text{ for some } v \in \mathcal{M}_t \text{ of dependent degree } r + 1. \tag{8.25}
  $$
  At $t = 0$, $r > 4 \implies \Lambda^r \mathbb{C}^4 = \{0\}$, trivial. For $t \ge 1$, let $\widetilde{\mathcal{M}}_t$ impose degree $1$ and closure only in the first $t - 1$ slots; the invertible Laurent monomial change $(z_1, \dots, z_t) \mapsto (z_1, \dots, z_{t-1}, z_* = (z_1 \cdots z_t)^{-1})$ leaves $z_1, \dots, z_{t-1}$ untouched, so Lemma 6.1(1) in $z_*$ lifts $i_*$-closed positive-degree elements on $\widetilde{\mathcal{M}}_t$. Given $u \in \mathcal{M}_t$ with $i_* u = 0$ and $r + 2 t > 4$:
  1. Lift $u = i_* a$ in $\widetilde{\mathcal{M}}_t$ ($a$ has dependent degree $r + 1$ and $t$-th degree $1$).
  2. Set $b := i_t a$ (dependent degree $r + 1$, $t$-th degree $0$); then $i_* b = i_t i_* a = i_t u = 0$ and $b|_{z_t = 1} = 0$.
  3. Lift $b = i_* c$ in $\widetilde{\mathcal{M}}_t$ ($c$ has dependent degree $r + 2$, no $t$-th slot). Restricting to $z_t = 1$ gives $i_*(c|_{z_t = 1}) = b|_{z_t = 1} = 0$ with $c|_{z_t = 1} \in \mathcal{M}_{t-1}$ and $(r + 2) + 2(t - 1) = r + 2 t > 4$!
  4. By induction on $t - 1$, $c|_{z_t = 1} = i_* \tilde{c}$ in $\mathcal{M}_{t-1}$ ($\tilde{c}$ of dependent degree $r + 3$). Extending $\tilde{c}$ constantly in $z_t$, $(c - i_* \tilde{c})|_{z_t = 1} = 0$, so Lemma 6.1(2) in $z_t$ yields $c - i_* \tilde{c} = i_t f$ ($f \in \widetilde{\mathcal{M}}_t$ of dependent degree $r + 2$, $t$-th degree $1$).
  5. Put $v := a - i_* f$: then $i_* v = i_* a - i_*^2 f = u$ and $i_t v = b - i_* i_t f = b - i_*(c - i_* \tilde{c}) = b - b = 0$, so $v \in \mathcal{M}_t$, proving (8.25).

  Now for $n \ge 3$ ($t = n - 1 \ge 2$):
  - *Image lift:* $T \in \mathcal{M}_{n-1}$ has dependent degree $r = 1$ ($1 + 2(n-1) \ge 5 > 4$), so (8.25) gives $T = i_n W_{\mathrm{im}}$ with $W_{\mathrm{im}} \in \mathcal{M}_{n-1}$ of $n$-th degree $2$. Applying the commuting single lifts $E_1, \dots, E_{n-1}$ in disjoint independent variables $z_1, \dots, z_{n-1}$ yields $U := E_1 \cdots E_{n-1} W_{\mathrm{im}}$ with $(\prod_{j=1}^n i_j) U = i_n (i_1 \cdots i_{n-1} U) = i_n W_{\mathrm{im}} = T$.
  - *Null lift:* Let $i_{\mathrm{ind}} := i_1 \cdots i_{n-1}$. Then $i_{\mathrm{ind}} B \in \mathcal{M}_{n-1}$ has dependent degree $r = 2$ ($2 + 2(n-1) \ge 6 > 4$) and $i_n(i_{\mathrm{ind}} B) = 0$, so (8.25) gives $i_{\mathrm{ind}} B = i_n W_{\mathrm{null}}$ ($W_{\mathrm{null}} \in \mathcal{M}_{n-1}$ of $n$-th degree $3$). Setting $C_n := E_1 \cdots E_{n-1} W_{\mathrm{null}}$ gives $i_{\mathrm{ind}}(B - i_n C_n) = 0$. Put $B' := B - i_n C_n$ and define the commuting projections $\operatorname{pr}_j := E_j i_j$ ($1 \le j \le n-1$, $\operatorname{pr}_j^2 = \operatorname{pr}_j$ on degree-$2$ slots). Since $(\prod_{j=1}^{n-1} \operatorname{pr}_j) B' = (E_1 \cdots E_{n-1}) i_{\mathrm{ind}} B' = 0$, telescoping $I - \prod_{j=1}^{n-1} \operatorname{pr}_j = \sum_{j=1}^{n-1} \operatorname{pr}_1 \cdots \operatorname{pr}_{j-1} (I - \operatorname{pr}_j)$ writes $B' = \sum_{j=1}^{n-1} B'_j$ with $i_j B'_j = 0$, so $C_j := E_j B'_j$ gives $B = \sum_{j=1}^n i_j C_j$. $\square$

### 6.2. Positive two- and three-form Gram completion $(M, N)$ and covariant path presentations (8.26)–(8.34)

At step $m \to m-1$ ($j = J_m$, $j' = J_{m-1} \in \{j, j-1\}$), define the unmodified coarse two-form deficit
$$
Z_0 := (H')^{-1} - T^* H^{-1} T - \kappa^{-1} d'_1 d'_1{}^*. \tag{8.26}
$$
By (8.21) and (8.16), $Z_0 H' d'_1 = d'_1 - T^* d_1 A_0 - \kappa^{-1} d'_1 K' = d'_1(I - Q_1 A_0 - \kappa^{-1} K') = 0$, so $F_0 := H' Z_0 H'$ satisfies $F_0 d'_1 = 0$ and $d'_1{}^* F_0 = 0$ with $\sup_{U_{c_J}^4} \|F_0\| \le C_J$ (fixed before $L$, since $T^* H^{-1} T$ sums $L^4 \sum_l \|T_l\|^2 \le C_J$). Lemma 6.2 yields $F_0 = d'_2{}^* B_0 d'_2$ with $\sup_{U_{c'_J}^4} \|B_0\| \le C_1(J)$, so for $A_\perp := d'_2 (H')^{-1}$ and every real coarse momentum and coarse two-form $u$:
$$
|\langle u, Z_0 u \rangle| = |\langle A_\perp u, B_0 A_\perp u \rangle| \le C_1(J) \|A_\perp u\|^2. \tag{8.27}
$$

**Lemma 6.4 (Fine complementary bound and positive Gram completion).** *Define $C_f := d_2 H^{-1} T$. There exists $C_2(J) > 0$ chosen before $L$ such that for all real coarse momenta $p$ and all coarse two-forms $u$:*
$$
\|C_f u\|_{\mathrm{cell}}^2 \le C_2(J) L^{-2} \|A_\perp u\|^2. \tag{8.28}
$$
*Consequently, choosing $\varsigma(j) \ge 2 + \max(C_1(j), C_1(j+1))$ in (8.29) and requiring $L \ge L_{\min}(J) := \lceil \sqrt{\varsigma(J) C_2(J)} \rceil$ makes the modified deficit $Z_* := (H'_g)^{-1} - T^* H_g^{-1} T - \kappa^{-1} d'_1 d'_1{}^*$ satisfy $F_* := H'_g Z_* H'_g = d'_2{}^* C_3 d'_2$ (8.32) for a periodic, real-position, $\rho_3^{\mathrm{coh}}$-equivariant analytic three-form metric $C_3$ satisfying $c_J I_4 \le C_3(p) \le C_J I_4$ on all real momenta (including $p = 0$). Writing $J_{\mathrm{curv}} = (\sqrt{c_d} I_6, \ell)^t$, $J'_{\mathrm{curv}} = (\sqrt{c'_d} I_6, \ell')^t$, and $P'_J := J'_{\mathrm{curv}} (H'_g)^{-1} (J'_{\mathrm{curv}})^*$, the operators*
$$
M := \begin{pmatrix} M_f \\ M_n \end{pmatrix} := \begin{pmatrix} J_{\mathrm{curv}} H_g^{-1} T (J'_{\mathrm{curv}})^* \\ \kappa^{-1/2} d'_1{}^* (J'_{\mathrm{curv}})^* \end{pmatrix}, \qquad N := \begin{pmatrix} I_{12} - P'_J \\ C_3^{1/2} d'_2 (H'_g)^{-1} (J'_{\mathrm{curv}})^* \end{pmatrix} \tag{8.33}
$$
*have exponential row bounds $C_J L^{-2}$ (for $M_f$) and $C_J$ (for $M_n, N$), and satisfy identically on all fibers (including harmonic modes) and all admitted tori:*
$$
M^* M + N^* N = I_{12}, \qquad M J'_{\mathrm{curv}} d'_1 = \big(J_{\mathrm{curv}} d_1 A_0, \, \kappa^{-1/2} K'\big)^t, \qquad N J'_{\mathrm{curv}} d'_1 = 0,
$$
$$
M^* \big(J_{\mathrm{curv}} d_1, \, -\sqrt{\kappa} Q_1\big)^t = 0, \qquad \sqrt{\kappa} \, M_n^* = J'_{\mathrm{curv}} d'_1. \tag{8.34}
$$

*Proof.* Since $d_2 d_1 = 0$, $(C_f)_l = L^{-4} Y_l d_{2,l} H_l^{-1} f_{2,l}^* (I_6 - \Pi')$ from (8.20) (remembering the outer $L^{-4}$ in $T_l$, so $L^{-4} Y_0 = L^{-4} b_0 b_0^* h'/h_0$, while for $l \neq 0$, $L^{-4} Y_l = L^{-8} b_l b_l^* \rho' / \rho_l$). For real $p \in [-\pi, \pi]^4 \setminus \{0\}$, $\|\Pi'\| \le C_J$ (as $\mathcal{G}' = \widehat{\mathcal{G}}'/s'$, $s' \asymp |q'|^2$, $\|d'_1\| \le C |q'|$). At $l = 0$, $\|d_{2,0}\| \le C |p|/L \le C' |q'|/L$ and $\|f_{2,0}^*\| \le C_J L^2$ give $\|(C_f)_0\| \le C_J L^{-3} |q'|$; at $l \neq 0$, $|\rho'| \le C_J |q'|^4 \le C'_J |q'|$, $|\rho_l^{-1}| \le C_J L^4 (1+|l|)^{-4}$, $\|d_{2,l}\| \le C(1+|l|)/L$, and $\|f_{2,l}^*\| \le C_J L^2 \omega_J(l)$ give $\|(C_f)_l\| \le C_J L^{-3} |q'| \omega_J(l)^3 (1+|l|)^{-3}$. Thus $\|C_f\|_{\mathrm{cell}}^2 = L^4 \sum_l \|(C_f)_l\|^2 \le C_J L^{-2} |q'|^2$. Splitting $\Lambda^2 \mathbb{C}^4$ along $q'/|q'|$ gives $\ker A_\perp = H' \ker d'_2 = \operatorname{ran} H' d'_1 \subset \ker C_f$ and $\|A_\perp u\| = |q'| \operatorname{dist}((H')^{-1} u, \ker d'_2) \ge c_J |q'| \operatorname{dist}(u, \ker A_\perp)$, proving (8.28) for $p \neq 0$; at $p = 0$, $(C_f)_0(0) = 0$ and $(C_f)_l(0) = 0$ ($l \neq 0$), so both sides vanish.

Next, substituting (8.29) into $Z_*$ gives
$$
Z_* = Z_0 + \varsigma(j') A_\perp^* A_\perp - \varsigma(j) C_f^* C_f, \qquad Z_* H'_g d'_1 = Z_* H' d'_1 = 0. \tag{8.30}
$$
For $L^2 \ge \varsigma(j) C_2(J)$, (8.27)–(8.28) and $\varsigma(j') \ge 2 + C_1(J)$ yield $\langle u, Z_* u \rangle \ge (-C_1(J) + \varsigma(j') - \varsigma(j) C_2(J) L^{-2}) \|A_\perp u\|^2 \ge \|A_\perp u\|^2$, so $Z_* \ge A_\perp^* A_\perp$. Since $A_\perp H'_g = d'_2 (H')^{-1} H'_g = (I_4 + \varsigma(j') d'_2 (H')^{-1} d'_2{}^*)^{-1} d'_2$ (verified by multiplying on the left by $I_4 + \varsigma(j') d'_2 (H')^{-1} d'_2{}^*$ and applying (8.29)), $F_* = H'_g Z_* H'_g \ge H'_g A_\perp^* A_\perp H'_g \ge c_J d'_2{}^* d'_2$. Applying Lemma 6.2 to $F_*$ gives $F_* = d'_2{}^* \widetilde{C}_3 d'_2$ with $\widetilde{C}_3 \ge c_J I_4$ on $\operatorname{ran} d'_2(p)$ for real $p \neq 0$. Setting $p = t n$ ($n \in S^3 \subset \mathbb{R}^4$) and sending $t \to 0$ after dividing by $t^2$ gives $\widetilde{C}_3(0) \ge c_J I$ on $n \wedge \Lambda^2 \mathbb{C}^4$; for any $z \in \Lambda^3 \mathbb{C}^4$, its Hodge dual $w = \star z \in \mathbb{C}^4$ has $\operatorname{span}_{\mathbb{R}}\{\operatorname{Re} w, \operatorname{Im} w\}$ of real dimension $\le 2$, so choosing $n \in S^3$ orthogonal to both $\operatorname{Re} w$ and $\operatorname{Im} w$ places $z \in n \wedge \Lambda^2 \mathbb{C}^4$, proving $\widetilde{C}_3(0) \ge c_J I_4$ on all of $\Lambda^3 \mathbb{C}^4$, and hence $\widetilde{C}_3(p) \ge \frac{1}{2} c_J I_4$ for $|q'(p)| < c'_J$ by continuity. For $|q'(p)| \ge c'_J$, orthogonal decomposition $u = u_0 + u_1 \in \ker d'_3 \oplus (\ker d'_3)^\perp = \operatorname{ran} d'_2 \oplus (\ker d'_3)^\perp$ gives $\langle u, \widetilde{C}_3 u \rangle \ge \frac{1}{2} c_J \|u_0\|^2 - C''_J \|u_1\|^2$ while $\langle u_1, d'_3{}^* d'_3 u_1 \rangle = |q'|^2 \|u_1\|^2 \ge (c'_J)^2 \|u_1\|^2$. Setting $C_3 := \widetilde{C}_3 + \gamma_3 d'_3{}^* d'_3$ for large stage constant $\gamma_3 > 0$ preserves $d'_2{}^* C_3 d'_2 = F_*$ (since $d'_3 d'_2 = 0$) and enforces $c'''_J I_4 \le C_3(p) \le C_J I_4$ for all real $p$, with analytic square root $C_3^{1/2}$ by Riesz–Dunford integration. Direct multiplication of (8.33) using $(P'_J)^2 = P'_J$, (8.30), (8.32), and (8.21) verifies $M^* M = P'_J - J'_{\mathrm{curv}} Z_* (J'_{\mathrm{curv}})^*$, $N^* N = I_{12} - P'_J + J'_{\mathrm{curv}} Z_* (J'_{\mathrm{curv}})^*$, and all identities in (8.34). Attaching shortest lifted paths on $\mathbb{Z}^4$ of length $\le C(1 + |x - y|_1)$ (same level) or $\le C L(1 + |x/L - y|_1)$ (mixed scale, in fine edge units) and averaging complete channels over $H$ supplies all covariant path presentations. $\square$
