# Independent check of the first density correction and directional cumulants

Issue 149, Wilson–Majorana B08.3. OpenAI Codex, separate transfer-review worker for Li Botao, checking the parent calculation on `af4e5e767a3503e27326bf364e36b9318147061a`. Use the exact matrix Fourier observable $C(\theta)$ of the [unsmoothed physical force](physical_force_fourier_tail.md). Its value at zero is the identity in the two current planes. The Fourier transform uses $e^{i\theta\cdot x}$. Both neighboring cuts and both mixed orderings are included.

For $\tau=|\theta|^2/\beta$, removing the scalar $e^{-6\beta(1-\sqrt{1-\tau})}$ from $C(\theta)$ leaves the matrix $H(\tau)$, the physical pairing of the finite matter multiplier times the six stiffness ratios. On the complex disk $|\tau|\le1/3$ the principal root obeys
$$
 |1-\sqrt{1-\tau}|=|\tau|/|1+\sqrt{1-\tau}|
 \le 1-\sqrt{2/3}<1/4 .
$$
Indeed $\operatorname{Re}\sqrt{1-\tau}\ge\sqrt{1-|\tau|}$. Hence the [positive electric majorant for complex stiffness](current_temporal_price_moments.md) applies to all six faces. The finite color-spin rational factors $a_j(\sqrt\tau)$ are uniformly bounded on the disk, with their possible pole at one. Their projectors commute with the positive majorant. This gives $\|H\|\le C$ uniformly also in the mixed pairings by the two unit-lag Gram ratios. On compact subdisks one can use the same positive character majorant for dominated convergence of the electric sums: alternatively analytic finite spectral truncations are uniformly bounded on the disk and converge at real $\tau$ by the positive majorants there, so Vitali gives their analytic limit locally uniformly. Each truncated original charge sector uses the same estimate since its projection commutes with the positive majorants.

Since $H(0)=I$, the matrix logarithm at the identity is analytic and bounded on a smaller fixed disk. The logarithm of a scalar unit-direction pairing also works when its value at zero is one. An off-diagonal matrix element of value zero has no normalized scalar cumulants. For a real unit Fourier direction the cumulant of order $2k$ is $(-1)^k$ times the $(2k)$th derivative at zero of the matrix logarithm of its characteristic, or of the logarithm of the normalized scalar characteristic as appropriate. The scalar exponential commutes with $H$. Expanding its logarithm and applying Cauchy to $\log H$ gives, for any fixed integer $k\ge1$,
$$
 6(-1)^{k+1}(2k)!\left|\binom{1/2}{k}\right|\beta^{1-k} I+O_k(\beta^{-k}).
$$
The scalar formulation omits the identity matrix. Odd cumulants vanish by root-color invariance. The first four leading coefficients are $6,-18,270,-9450$.

Let $A_N=H'(0)$. Root-color invariance implies the second moment in a single unit direction equals one third of the force-square moment. Differentiating the Fourier identity twice therefore gives
$$
 A_N=\tfrac16\beta\left(18I-G_\sigma(u)^{-1/2}
 G_{\sigma,|\nabla_e S|^2/\beta}(u)G_\sigma(u)^{-1/2}\right).
$$
In particular $A_N$ is bounded. Set $r=|\theta|$ and $h=3r^4/[\beta(1+\sqrt{1-\tau})^2]$. The exact characteristic is $e^{-3r^2}e^{-h}H(\tau)$. Use a smooth cutoff equal to one for $r\le\sqrt\beta/2$, zero for $r\ge 11\sqrt\beta/20$. On this support $\tau\le121/400<1/3$. There $H(\tau)=I+A_N\tau+\tau^2 B(\tau)$, where $B$ and its first two derivatives are bounded by Cauchy's formula. Also $h-3r^4/(4\beta)$ is $r^6/\beta^2$ times a function of $\tau$ with two bounded derivatives on the same support. For real $h\ge0$ use
$$
 e^{-h}=1-h+h^2\int_0^1(1-s)e^{-s h}\,ds.
$$
The integral and its first two $h$-derivatives are bounded by one. The product rule thus bounds the difference between $C$ and $e^{-3r^2}[I+(A_N r^2-3r^4 I/4)/\beta]$, with its first two Fourier derivatives, by $C(1+r)^C e^{-3r^2}/\beta^2$. Two derivatives and Plancherel control the integrated density error by $C/\beta^2$ using $(1+|x|^2)^{-1}\in L^2(\mathbb R^3)$.

For the complementary frequencies, equation (6) of the [tail proof](physical_force_fourier_tail.md) with $D=N$ gives exponentially small integrated density error for the projected force when $K<16/9$. The comparison polynomial times Gaussian has the same property. Equation (7) of that proof controls the variation of the remaining *unsmoothed*, unprojected measure by every inverse power of $\beta$. The high-pass operator is the identity minus convolution with the rescaled inverse transform of the fixed cutoff, whose $L^1$ norm is independent of $\beta$. The discarded sector therefore makes the same negligible high-frequency contribution. In particular at $K=1$ the first density correction in the original current is
$$
 \frac{-A_N\Delta\gamma-(3/4)I\Delta^2\gamma}{\beta},\qquad
 \gamma(x)=(12\pi)^{-3/2}e^{-|x|^2/12},
$$
where $\Delta$ is the ordinary three-dimensional Laplacian; the integrated operator norm of the remainder is $O(\beta^{-2})$. The correction integrates to zero. Its directional second and fourth moments before the factor $1/\beta$ are $-2A_N$ and $-72A_N-18I$, respectively. Directly integrating the displayed Gaussian polynomials verifies these signs in the [exact check](check_physical_force_correction.py). This calculation leaves the source-plane Ward orientation at the two original clovers open.
