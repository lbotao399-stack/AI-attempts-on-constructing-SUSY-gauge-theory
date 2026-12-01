# Joint temporal plaquette prices at their physical scale in the Ward current

Task 27, Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex, calculation on `af4e5e767a3503e27326bf364e36b9318147061a`. Use the original [current columns and physical slab placements](current_static_strip.md) at $u=N/3,N/3\pm1$, on the fixed positive endpoint or strict running negative strip considered there. The normalized matrices below use the original Gram at $u$. For distinct temporal faces $P$ on the selected slab write $q_P=\operatorname{tr}_{\bf2} U_P/2$. For any positive integer powers $k_P$, in either temporal spin,
$$
 \left\|G_\sigma(u)^{-1/2}G_{\sigma,\prod_P[\beta(1-q_P)]^{k_P}}(u)
                                  G_\sigma(u)^{-1/2}\right\|
 \le C^{\#\{P\}+1}\prod_{P\;\mathrm{marked\ faces}}4^{k_P}k_P!.
 \tag{1}
$$
The constant is independent of the positions, powers, and number of marked faces. It holds for either ordering at the integer cut. These are signed moments in the physical current. The absolute gauge-field integrals have different weights.

**Complex one-link charge.** Write $k_x=e^{-x(1-\cos\theta)}$ for the Wilson class kernel with complex stiffness $x$, and use normalized Haar measure. Take $|z|\le\beta/4$, $s=\beta/2+z$ and $\beta\ge4$. In normalized characters write $k_s=\sum_{d\;\mathrm{irreps}}c_d\chi_d/d$ with $c_d=d\int k_s\chi_d$. Uniformly on this disk,
$$
 \sum_{d\;\mathrm{irreps}} |c_d|\le C.
$$
Indeed $\operatorname{Re}s\ge\beta/4$, $|s|\le3\beta/4$. The Haar density of $y=1-\cos\theta$ on $[0,2]$ is bounded by $C\sqrt y$. Thus $\|k_s\|_2\le C\beta^{-3/4}$. The radial Laplacian on the unit quaternion sphere gives $\Delta k_s=[-3s\cos\theta+s^2\sin^2\theta]k_s$, whence $\|\Delta k_s\|_2\le C\beta^{1/4}$ by $\sin^2\theta\le2y$. Up to dimension $\sqrt\beta$, Cauchy–Schwarz and Haar Parseval cost $C\beta^{3/4}\|k_s\|_2$. Above it the same bound is $[\sum_{d>\sqrt\beta} d^2/(d^2-1)^2]^{1/2}\|\Delta k_s\|_2\le C\beta^{-1/4}\|\Delta k_s\|_2$. The eigenvalue $-(d^2-1)$ follows by applying $(\sin^2\theta)^{-1}\partial_\theta(\sin^2\theta\,\partial_\theta)$ to $\sin(d\theta)/\sin\theta$. This proves the claimed bound and absolute uniform convergence.

**Comparison on the thermal slab.** Factor $k_{\beta+z}=k_{\beta/2} k_s$ pointwise. Each Fourier convolution eigenvalue of $k_{\beta/2}$ is nonnegative and bounded above by $2^{3/2}$ times that of $k_\beta$ by the [reduced electric kernel inequality](../signed_window/temporal_plaquette_transfer.md). Multiplication of class functions by $\chi_d/d$ preserves character-coefficient order by the nonnegative tensor multiplicities. Since the Fourier eigenvalue at dimension $h$ is its character coefficient divided by $h$, the absolute value of each multiplier for $k_{\beta+z}$ is bounded by the corresponding multiplier for the positive convolution with class kernel
$$
 2^{3/2}k_\beta\sum_{d\;\mathrm{irreps}} |c_d|\,\chi_d/d .
$$
At each marked face take an independent complex perturbation $z_P$ in this disk. The tensor product of the displayed majorants dominates the absolute value of the slab Fourier operator on all labels. Its expectation after the two electric square roots have entered the centered current columns is at most $C^{\#\{P\}}(1+o(1))$ in their own Gram units, by the number- and dimension-uniform upper estimate for products of one-slab normalized characters. In making this comparison the Fourier multipliers are divided by those of the original convolution, or equivalently the comparison can be taken before splitting its square roots. The mixed pairing at $u=N/3$ obeys Cauchy–Schwarz with that same positive majorant on both sides, using the two centered columns at $u+1,u-1$. Their unit-lag ratios give only a constant cost.

The resulting normalized matrix with mark $\exp[-\sum_P z_P(1-q_P)]$ is therefore bounded by $C^{\#\{P\}+1}$ throughout the closed polydisk. It is entire at finite cutoff, since the original finite compact integral has bounded plaquette prices. Cauchy's integral on circles of radius $\beta/4$ gives (1), including arbitrary repeated derivatives on one face. The fundamental squared chord is $2(1-q_P)$, so its $k$th power in the signed current costs at most $C^2(8/\beta)^k k!$. For the adjoint squared operator chord use $4(1-q_P^2)=8(1-q_P)-4(1-q_P)^2$. No differentiations of the source, external states, or running mass were made.

**The actual joint price moments.** For a fixed set $X$ of the faces above, let $C_X$ be the restriction of the four-dimensional Maxwell exact-curl projection to these faces, with its [explicit Fourier kernel](positive_current_electric_casimir.md). For independent complex parameters $h_P$ with $|\operatorname{Re}h_P|<1/4$, the actual normalized matrices obey
$$
 G_\sigma(u)^{-1/2}G_{\sigma,\exp(\sum_{P\in X} h_P\beta(1-q_P))}(u)
                      G_\sigma(u)^{-1/2}
 \longrightarrow \det(I-C_X\operatorname{diag}(h_P))^{-3/2} I .
 \tag{2}
$$
The branch is continued from one at the origin. Convergence is locally uniform, with every fixed mixed derivative. In particular the one-plaquette first and second scaled moments converge to $3/4$ and $15/16$, in each of the signed current matrices. These coefficients measure curvature in units of the current itself.

For real $0<h_P<1/96$ the marked product is a bounded relative electric convolution: replace the selected stiffnesses by $(1-h_P)\beta$. On the compact range $d_P/\sqrt\beta\le A$ each exact ratio converges uniformly to $(1-h_P)^{-3/2}\exp[-h_P d_P^2/(2(1-h_P)\beta)]$ by the cosine integral. The [current electric distribution and adjacent pairing](positive_current_electric_casimir.md) gives the limit of the product, since the ratios are bounded on all dimensions and the tails are tight. Its covariance is $I-C_X$ in each of three independent colors. Evaluating the Gaussian Laplace transform and multiplying by the scalar prefactors gives (2) on that real box.

For arbitrary imaginary parts repeat the coefficient bound above with $s=\beta(1/2-h_P)$. On $|\operatorname{Re}h_P|<1/4$ the same argument costs at most $C(1+|\operatorname{Im}h_P|)^2$ per face, since $\Delta$ differentiates twice. This gives local boundedness of the matrix functions on the entire product of strips. Every analytic subsequential limit agrees with (2) on the real open box. Applying the one-variable identity theorem successively fixes it throughout the strips. The determinant has the required analytic branch there: the Hermitian real part of $I-C_X^{1/2}\operatorname{diag}(h_P)C_X^{1/2}$ is at least $3I/4$. Cauchy's formula also gives convergence of the derivatives. Equivalently all joint price moments tend to those of half the squared lengths of three independent color components of a centered Gaussian array with one-color covariance $C_X$. For one face the transform is $(1-h/2)^{-3/2}$, which gives the two displayed values. For distinct faces $P,Q$ the limiting centered price covariance is $3(C_X)_{PQ}^2/2$.

The same limit holds for every Schwartz test of the scaled prices by Fourier inversion. On the imaginary axes the Fourier matrix norm is bounded by the product of $C(1+|\operatorname{Im}h_P|)^2$, irrespective of $N$, while the test transform decreases faster than every power. This conclusion treats the signed physical insertion directly.
