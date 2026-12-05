# A resonant exterior after integrating one fine link at zero mass

Issue #305, C14. Li Botao, operator. OpenAI Codex, derivation. Input main 5a620493a0e5f4989ec6ce00855f7a285c111afc. On the original $N=32b$ thermal torus, $V=N^4$, take identity links except for the fundamental temporal seam $i\sigma_1$, with $\sigma_1$ the first Pauli matrix. Retain the separate antiperiodic spin sign. Freeze all links except one positive spatial link in direction $i$. Let $Z_{\rm top}^{e}$ and $Z_0^e$ be the resulting one-link integrals of the full terminal top word and the ordinary zero-mass vacuum. Both use the original Haar measure and all original gauge weights. Along any $\beta=\beta_N\to\infty$ as $N\to\infty$, including the running family, the ratio has a strictly positive finite limit after division by $N^{12}\beta^2$.

More explicitly let $\mathcal Q$ map continuum square-integrable spin-colour fields on the unit torus to the fixed $32^4$ terminal grid, by integration against its cell indicators multiplied by $32^2$. The continuum derivative $\partial_\mu$ uses the flat twists just specified; the two reversed colours are periodic and the remaining colour is thermal. The superscript $+$ denotes the inverse on the complement of the kernel, extended by zero on the kernel. With $r=12\cdot32^4$ and the original four Euclidean Clifford matrices,
$$
 \lim_{N\to\infty}\frac{Z_{\rm top}^{e}}{Z_0^e\,N^{12}\beta^2}
 =12\,2^{-r/2}64^4\,
 \left|\det_{\rm terminal}
 \left[1+64\,\mathcal Q(\gamma^\mu\partial_\mu/2)^+\mathcal Q^*\right]\right|^{1/2}.
                                                                            \tag{1}
$$
The determinant is on the ordinary finite-dimensional terminal space. A fixed positive fraction of the ratio at this exterior persists on an open set of exteriors at each sufficiently large finite cutoff. The probability of those sets may depend on the cutoff.

## The eight constant zero modes

At the flat exterior with the variable link also identity, write $D_*,H_*,Q_*$ for the physical overlap, the Hermitian Wilson kernel and the averaging map. The adjoint action of the seam reverses the colour plane of $\sigma_2,\sigma_3$ and fixes the $\sigma_1$ axis. The kernel $K$ consists of all eight constant spinors in the reversed plane; its orthogonal complement has singular gap at least $c/N$ by the [flat thermal symbol](in_range_thermal_zero_modes.md). Each normalized constant has site amplitude $V^{-1/2}$. The Wilson kernel preserves $K$ and equals minus chirality there. Inside a terminal cell all the tree links are identity. The projection $Q_*^*Q_*$ fixes $K$, so it also preserves its orthogonal complement. Write $p'_*=|\det' D_*|^{1/2}$ for the product with the eight kernel slots removed.

For the single variable link take $U=\exp(i x\cdot\boldsymbol\sigma)$ in the principal fundamental chart, with real three-vector $x$. On the closed gauge support $|x|\le2\arcsin(1/240)$: all six changed faces are conjugates of the varied link or its inverse, since the base is flat. This includes a link adjacent to the seam. Remove constant factors from the gauge density. It defines a radial probability on this chart with weight
$$
 e^{-6\beta(1-\cos|x|)} w(U)^6
 \left(\frac{\sin|x|}{|x|}\right)^2\,d^3x ,
$$
normalized by its integral. The smooth positive-type collar $w$ is central and strictly positive near identity. Write $\mathbb E_{\beta,e}$ for this probability.

## The vacuum on this whole fiber

Let $B$ be $\sqrt V$ on $K$ and $|D_*|^{-1/2}$ on its orthogonal complement. Then $BD_*B$ is zero on $K$ and unitary on its complement. Uniformly on the positive Wilson contour $\Gamma$ of the [directional comparison](directional_massless_source_moments.md), the marked matrices $B(z-H_*)^{-1}P_e$ have bounded Hilbert–Schmidt norm. Indeed the kernel contribution to the squared norm is bounded by $C V/V$ per endpoint column, using the constant spinors and invariance of $K$. On the complement the squared bound is $C V^{-1}\sum_{p:\sigma(p)>0}1/\sigma(p)$ over the thermal and periodic grids counted with colour and spin. It is uniformly bounded by dyadic momentum shells, since the free singular value is at least $c$ times momentum distance near zero and a shell of radius $2^j/N$ contains at most $C2^{4j}$ modes. The same arguments give a uniform bound for the complementary sum with $1/\sigma^2$. These sums use the respective free momentum bases in the seam frames. Chirality commutes with $B$.

The double reference-resolvent formula then gives $\|B[D(U)-D_*]B\|_1\le C|x|$ over the entire supported fiber and under complex radial continuation in a fixed small disc about $x=0$, with uniform constants. Its first-order Taylor remainder in this weighted trace norm is at most $C|x|^2$: expand the two link hops once, use their fixed endpoint rank and the bilateral contour formula; the middle term $\Delta H(z-H(U))^{-1}\Delta H$ is quadratic. For real fills this bounds $|\det(BD(U)B)|$ by $e^{C|x|}$, since the baseline matrix is a contraction and $s_j(T+Y)\le1+s_j(Y)$ when $\|T\|\le1$.

On $K$ the Wilson operator before taking its polar factor is minus identity. The compressed first derivative of its polar part at that point is the anti-Hermitian part of the compressed Wilson derivative. To see this, differentiate the inverse square root of the positive Wilson square: on the reducing block $K$ its value is one and its derivative is minus one half the compressed derivative of the square, by the resolvent formula. The factor $1/2$ in the physical overlap is retained. The single forward shift derivative compressed to constants is $\operatorname{ad}(i x\cdot\boldsymbol\sigma)/V$ compressed to the reversed colour plane; the backward derivative is its negative. Thus the Wilson Laplacian derivative there vanishes and the first-order kernel block of $BD(U)B$ is
$$
 \frac12\gamma_i\,
       \operatorname{ad}(i x_1\sigma_1)\big|_{\mathrm{reversed\ plane}} .
$$
Here $\operatorname{ad}(X)Y=[X,Y]$. The other two components take the plane to its orthogonal complement. The eight singular values of this block are all $|x_1|$, since the adjoint commutator with $i\sigma_1$ has two singular values equal to two on that plane.

For sufficiently small $|x|$ the complementary block of $BD(U)B$ is invertible, with inverse norm bounded by two and absolute determinant between $\exp(-C|x|)$ and $\exp(C|x|)$ by the weighted trace estimate. The two off-diagonal blocks have norm at most $C|x|$, so the eight-dimensional Schur complement differs from its displayed linear part by at most $C|x|^2$. Each singular value therefore lies between $(|x_1|-C|x|^2)_+$ and $|x_1|+C|x|^2$. Taking the square root of their product gives an error at most $C|x|^5$ from $|x_1|^4$, also when $x_1=0$. Since $|\det B|=V^4/p'_*$ and the original Pfaffian is nonnegative,
$$
 \left|\frac{V^4 p(U)}{p'_*}-|x_1|^4\right|\le C|x|^5
 \quad (|x|\le c),\qquad
 0\le\frac{V^4 p(U)}{p'_*}\le C\quad\text{on the fiber}.             \tag{2}
$$
All constants in (2) are independent of $N$. This also proves strict positivity of the conditional vacuum integral for large $N$ by testing a small cone about the first axis.

With $y=\sqrt\beta x$, the local exponent tends to $-3|y|^2$ and the smooth radial density divided by its value at identity tends to one. A common Gaussian majorant follows from $1-\cos|x|\ge c|x|^2$ on the collar; its normalizer is bounded below by $c\beta^{-3/2}$. Therefore $\lim\beta^2\mathbb E_{\beta,e}|x_1|^4=3(1/6)^2=1/12$, and $\mathbb E_{\beta,e}|x|^5\le C\beta^{-5/2}$. The probability outside the small fixed Taylor chart is exponentially small in $\beta$. The global bound in (2) controls that tail **with the same $V^{-4}$ prefactor**, so that
$$
 \lim_{N\to\infty}\frac{V^4\beta^2}{p'_*}\mathbb E_{\beta,e}p(U)
 =\frac1{12}.                                                         \tag{3}
$$

## The terminal word with the same varied link

Let $L_*=D_*+tQ_*^*Q_*$ and $T_*=c_b^{r/2}|\det L_*|^{1/2}$. On $K$, $L_*=t$; on the complement the positive rank perturbation has inverse norm at most $CN$. Indeed the inverse formula uses $D_{*,\perp}^{-1}$ of norm at most $CN$, $t\le C/N$, and the inverse of $1+tQ_* D_*^+ Q_*^*$ of norm at most one by accretivity of $D_*^+$. More specifically, on complementary columns $L_*^{-1}=(1-tD_*^+Q_*^*(1+tQ_*D_*^+Q_*^*)^{-1}Q_*)D_*^+$ there, so its action on marked Wilson columns is bounded by the complementary $1/\sigma^2$ sum above. The kernel columns cost only $C/(t\sqrt V)\le C$. This proves the full marked bound for $L_*^{-1}$.

For arbitrary real admitted $x$, the one-sided marked determinant comparison yields $T_b(U)/T_*\le C_r$. The $D$ term costs $C|x|$ and the terminal source perturbation has trace norm after preconditioning at most $C_r |x|$: each tree path traverses the varied edge at most once, giving $\|Q_b(U)-Q_*\|\le C|x|$, and $t\|L_*^{-1}\|\le C$. For small $|x|$ the relative perturbation has norm less than $1/2$, whence $|\log(T_b(U)/T_*)|\le C_r|x|$. The same radial concentration gives $\mathbb E_{\beta,e}T_b(U)/T_*\to1$. These endpoint bounds include tree and non-tree spatial edges.

Finally the exact splitting at the reference gives
$$
 \frac{T_*}{p'_*}
 =c_b^{r/2} t^4\,|\det_{\rm terminal}(1+tQ_*D_*^+Q_*^*)|^{1/2}.
$$
The eight lifted slots account for the fourth power. With $N=32b$, $Nt\to64$, and $c_b\to1/2$. The matrix $N^{-1}Q_*D_*^+Q_*^*$ converges in norm to $\mathcal Q(\gamma^\mu\partial_\mu/2)^+\mathcal Q^*$. Indeed truncate to continuum Fourier momenta of length at most a fixed $K_0$, with integer or half-integer temporal mode labels for the corresponding seam colours. The complementary lattice operator after division by $N$ has norm at most $C/K_0$ by the free symbol bound, uniformly for large $N$, and both averaging maps have norm one. On the finite set of kept modes $N D_*$ converges to $i\gamma^\mu k_\mu/2$ and the zero modes are deleted on both sides. The terminal coefficient of each normalized lattice wave is $b^{-2}N^{-2}$ times its cell sum, a Riemann sum converging to $32^2$ times its continuum cell integral. The continuum high tail also has norm at most $C/K_0$. This proves matrix convergence by increasing $K_0$. The limiting compressed inverse is skew-Hermitian, hence the determinant in (1) has modulus at least one. Equations (2)–(3) and the shared gauge normalizer give (1).

For each fixed cutoff the two conditional integrals are continuous in all unvaried links near the reference. The link integration is compact, the gauge factors are continuous with a closed collar on which the Wilson sign is gapped, and the densities extend continuously as zero where the gauge weight vanishes. Both conditional integrals are positive at the indicated exterior. Their ratio is therefore at least half its value on a nonempty open set receiving positive ordinary vacuum marginal and terminal marginal. These open sets show why a bound uniform in **every** exterior fails even after one original Haar integration. Their probabilities in the unconditioned hierarchy are the outstanding issue.
