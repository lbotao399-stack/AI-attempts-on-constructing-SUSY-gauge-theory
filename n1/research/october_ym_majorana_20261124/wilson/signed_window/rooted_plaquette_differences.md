# The microscopic Wilson curvature at physical logarithmic running

OpenAI Codex for Li Botao. Take the original signed thermal adjoint Wilson measure on the cubic four-torus, $g^2=K/\log N$, $K>0$, $\beta=4/g^2$ and $-d_0(\beta)/2\le m\le1/2592$ as in the [local Pfaffian derivative bound](local_pfaffian_force.md). Positions in this calculation are fixed in fine lattice units. Transport each positively oriented plaquette to a common vertex using a fixed finite edge path from that vertex to its base. Write the transported holonomy as $qI-i\sigma_j v^j$ in the original fundamental Pauli matrices, with $q=\operatorname{tr}_{\bf2} U_P/2$. Thus $q^2+|v|^2=1$. The measured variable is $\sqrt\beta\,v$. This is exactly the coefficient of $(U_P-U_P^\dagger)/(2g)$ in the source generators $-i\sigma_j/2$, since $\sqrt\beta=2/g$.

For a finite real color test $b$ on oriented plaquettes of $\mathbb Z^4$, write $X_N(b)$ for its lattice counting inner product with these scaled vectors in the common frame. Let $d$ be the oriented lattice coboundary, $\delta$ its adjoint for the counting inner product, and $\Pi$ the orthogonal projection of square-summable two-cochains onto the closure of the range of $d$ from one-cochains, separately in each color. If the sum over translations of $b$ vanishes in each color and plane, then
$$
 \lim_{N\to\infty}\langle e^{i X_N(b)}\rangle_m
       =\exp[-\|\Pi b\|_2^2/2].                                      \tag{1}
$$
Linear combinations give the joint law for all such differences, including electric and magnetic clover differences. For unrestricted finite tests, every subsequential law is a centered lattice Maxwell curvature of covariance $\Pi$ plus an independent spatially constant (all four axes) random color two-form. Its distribution can depend on the subsequence. Simultaneous conjugation at the root acts on every color vector by the same rotation. Color-contracted tests are gauge invariant.

**Local tightness and the cube identity.** Write $|\nu_m|$ for the absolute variation of the signed normalized vacuum. The [partition comparison](sign.md) bounds its negative part by $C\varepsilon$ with $\beta\varepsilon\to0$. The [spatial](physical_running_pressure.md) and [temporal](physical_running_force.md) plaquette estimates give
$$
 \int\beta\|I-U_P\|_{\rm op}^2\,d|\nu_m|
   =2\beta\int(1-q)\,d|\nu_m|\le C_K .
                                                                    \tag{2}
$$
The normalized absolute law differs from the signed law by vanishing variation. Countably many fixed plaquettes therefore admit a joint subsequential limit, with uniformly bounded component second moments by truncation. Denote its evaluation on $b$ by $X(b)$. The same bound for every prescribed finite contractible loop, with a filling-dependent constant, follows by writing the loop as a product of conjugated elementary plaquettes and applying the chord triangle inequality. Two paths to the same base differ by such a loop. Changing the path in a scaled imaginary plaquette vector costs in mean at most $C\sqrt\beta\int\|I-U_{\rm loop}\|\|I-U_P\|\,d|\nu_m|$, which tends to zero by (2).

The six signed faces of a unit cube, coherently transported through the cube to one base point, multiply to identity in a suitable order. This follows, for example, by sweeping one tiled disk around the cube boundary onto the complementary disk and cancelling the interior edges. Inversion negates the imaginary quaternion vector. Expanding the product at identity, its linear imaginary part is the oriented sum of face vectors. The remainder is bounded by a fixed constant times the sum of squared face chords, since all factors are unitary and there are six. Replacing its paths by the prescribed paths also costs a vanishing mean after scaling. Thus $X(\delta c)=0$ almost surely for each finitely supported three-cochain $c$.

**The link equation.** For a finite real color one-cochain $a$ vary a positive edge $e$ by left multiplication with generator $-i\sigma_j a_e^j$ transported from the common vertex back to the initial endpoint. This is twice the source generator with the same coefficient. Let $V_a$ be the resulting smooth vector field on the original link product. Its Haar divergence is bounded by a finite constant depending on the paths and $a$, since it differentiates only finitely many unitary transports. This observation also covers paths containing the link being varied. Write $E$ for the original Wilson energy so that the exponent is $-\beta E$.

In a face with the edge in positive orientation, differentiation of the trace defect gives the color scalar product of the transported $a_e$ and the imaginary face vector in the cyclic frame at that edge. For a backwards edge the sign reverses and the path includes the edge. This follows directly from $-\operatorname{tr}[(-i\sigma_j)(qI-i\sigma_l v^l)]/2=v^j$. Bringing the two frames to the same root changes the result by at most a constant times the product of the face chord and the intervening closed-loop chord. With the incidence signs of $d$, (2) gives
$$
 \int\big|\sqrt\beta\,V_a E-X_N(da)\big|\,d|\nu_m|
       \le C_{a}/\sqrt\beta .                                      \tag{3}
$$
For the imaginary part of each face, a derivative in one of its own edges gives the same signed transported generator at identity. The difference is bounded by a constant times the face chord plus the intervening loop chord. Differentiating the transport to the root contributes a commutator with the imaginary part, bounded by a constant times its face chord. Consequently
$$
 \int\big|\beta^{-1/2}V_a X_N(b)-(da,b)\big|\,d|\nu_m|
       \le C_{a,b}/\sqrt\beta .
$$
Here and below the inner products sum once over positive cells and the three real color components with the supplied Euclidean color metric. Integration of the Haar divergence of $e^{-\beta E}P_m e^{iX_N(b)}V_a$ is zero. After division by $\sqrt\beta Z_m$, the derivative of the unnormalized Pfaffian costs at most $C_a/\sqrt\beta$ by the [polynomial-minor bound](local_pfaffian_force.md), even when a Pfaffian vanishes. The divergence has the same bound. The first moments in (3) are uniformly integrable by (2). Passing to the limit gives
$$
 \mathbb E[X(da)e^{iX(b)}]=i(da,b)\,\mathbb E[e^{iX(b)}].
$$
For the limiting characteristic functional $\phi(b)=\mathbb E e^{iX(b)}$, integration along $b+s\,da$, $0\le s\le1$, yields
$$
 \phi(b+da)=\phi(b)\exp[-(b,da)-\|da\|_2^2/2].                    \tag{4}
$$
All these identities extend to absolutely summable inputs by truncation: the evaluation $X$ is bounded from $\ell^1$ to $L^2$ by (2), and $d,\delta$ are bounded on $\ell^1$.

**Determination of the nonconstant part.** The discrete Hodge Laplacian $\Delta=d\delta+\delta d$ on each component equals the sum of the four scalar nearest-neighbor second differences with positive sign. Commutativity of translations cancels the mixed differences. Let $b_t=e^{-t\Delta}b$ and $h_t=\int_0^t e^{-s\Delta}b\,ds$. Then $b-b_t=d\delta h_t+\delta d h_t$ on $\ell^1$. The cube identity annihilates the last term. In Fourier space the symbol of $d$ is exterior multiplication by $(e^{ip_\mu}-1)_\mu$ and that of $\delta$ is its Hermitian adjoint. Hence $d\delta h_t=\Pi(b-b_t)$ and $\|b_t\|_2\to0$ by dominated convergence. Applying (4) to $a=\delta h_t$ gives
$$
 \phi(b)=\phi(b_t)\exp[-(b_t,\Pi(b-b_t))-\|\Pi(b-b_t)\|_2^2/2].
$$
For zero translation sums, $\|b_t\|_1\to0$. Indeed a finite zero-sum scalar test is a sum of differences of unit point masses. For each coordinate translate the one-dimensional continuous-time symmetric nearest-neighbor heat law can be coupled to the law started one site away by running independently up to meeting and together thereafter. The difference walk is recurrent and hits zero, so their variation distance tends to zero. Couple the other three coordinates identically. Density extends the conclusion to summable zero-sum tests. This proves (1) for every subsequential limit.

For general $b$ the variables $X(b_t)$ are Cauchy in $L^2$ as $t\to\infty$: $b_t-b_s$ has zero sums, so (1) gives $\|X(b_t-b_s)\|_{L^2}=\|\Pi(b_t-b_s)\|_2\to0$. Their limit depends only on the plane and color totals by the same argument. It is therefore evaluation on a random constant two-form. Joint Gaussianity of the remaining variables follows by taking limits of $X(b-b_t)$, whose covariances tend to $(\Pi b,\Pi b')$. For independence, apply (4) with base test $b'_s$ and direction $d\delta h_t$, replacing $X(d\delta h_t)$ by $X(b-b_t)$ by the cube identity. First take $s\to\infty$; the cross term vanishes since $\|b'_s\|_2\to0$. Then take $t\to\infty$. All joint characteristic functions factor.

**A scalar consequence in the original normalization.** On a single plane the diagonal color variance of the Maxwell part is $1/2$. In Fourier space the diagonal of $\Pi$ for plane $\mu\nu$ is $(|e^{ip_\mu}-1|^2+|e^{ip_\nu}-1|^2)/\sum_{\rho\;{\rm axes}} |e^{ip_\rho}-1|^2$ almost everywhere. The four terms have equal integrals by permutation symmetry and their sum is one. Conditional on the constant part, a single plaquette vector has a three-dimensional normal law of this covariance shifted by the constant. Its squared norm has expectation at least $3/2$. Since $\beta(1-q)\ge\beta|v|^2/2$ at every field, truncation and the bound $\beta\varepsilon\to0$ restore the original signed normalization and give
$$
 \liminf_{N\to\infty}\beta\langle1-\operatorname{tr}_{\bf2}U_P/2\rangle_m
   \ge 3/4.                                                        \tag{5}
$$
The [pure-gauge free-energy calculation of Chatterjee](https://arxiv.org/abs/1602.01222) provides the lattice Maxwell comparison for $U(n)$ in its own setting. Equations (1)–(5) use the original adjoint Pfaffian and its derivative. The constant two-form, macroscopic spacetime correlations, and the interacting critical mass require additional estimates.
