# Continuum angular integral for the first thermal inverse-moment coefficient

Issue #305, independent adjoint overlap C14. Li Botao, operator. OpenAI Codex, source reviewer, derivation. Use the notation of [the fixed-period coefficient](thermal_inverse_moment.md) and [the uniform determinant bounds](thermal_flat_determinants.md).

On the flat Euclidean torus of side one, let $-\Delta_u$ be the scalar Laplacian with holonomy $e^{iu_\mu}$ along axis $\mu$. Its eigenvalues, counted once per integer momentum label $n\in\mathbb Z^4$, are $|2\pi n+u|^2$. A prime omits the zero eigenvalue at $u=0$. The zeta determinant is the exponential of minus the derivative at zero of the analytically continued spectral zeta function. The proof below only uses the difference of two such functions and constructs that continuation directly. Assign determinant zero to the **unprimed** operator when it has a kernel.

With the thermal seam $\tau=(0,0,0,\pi)$ and the distance $d$ to $2\pi\mathbb Z^4$, the iterated coefficient is
$$
\begin{aligned}
&\lim_{j\to\infty}\lim_{g\downarrow0}\log(1/g)
 \left[\big\langle (b s)^{-2}\big\rangle_{0,4/g^2}-(b s_*)^{-2}\right] \\
&=\frac{4096}{16\pi^2}
 \int_{[0,4\pi)^4}
 \left[
 \frac{\det'_\zeta(-\Delta_0)}{\det_\zeta(-\Delta_\alpha)}
 \frac{\det_\zeta(-\Delta_{\alpha+\tau})}{\det_\zeta(-\Delta_\tau)}
 \right]^2
 \left[\frac1{\min(\pi,d(\alpha+\tau))^2}-\frac1{\pi^2}\right]d^4\alpha
 \ \in(0,\infty).
\end{aligned}                                                     \tag{1}
$$
The finite set of centers and resonances can be omitted from the integral. Here $N=32b$, $b=3^j$, $s$ is the least singular value of the massless half-normalized overlap, and $s_*=\sin(\pi/(2N))$.

## Scalar lattice determinant

For $u$ in the centered twist cube write the logarithm of the normalized lattice product in [equation (1) of the determinant bounds](thermal_flat_determinants.md) as the shifted sum of $\log(N^2L)$ minus the unshifted sum with $k=0$ omitted. Take a smooth radial cutoff on $\mathbb R^4$ with $\chi(q)=1$ at $|q|\le1$ and $\chi(q)=0$ at $|q|\ge2$. Split both sums with this function at $q=Nk/R$. Use $R\ge 4\pi$ and $2R/N<1$. The outer part is the full shifted-minus-unshifted sum of the periodic function $(1-\chi(Nk/R))\log(N^2 L(k))$, extended by zero at the origin. The $L^1$ norm of its fifth axis derivative is at most
$$
 C\left[1+\int_{R/N}^1 r^{-2}dr+
 (R/N)^{4-5}(1+\log R)\right]
 \le C'\frac{N(1+\log R)}{R}.
$$
For the last term, every derivative hitting the cutoff costs $N/R$, derivatives of positive order $m$ of $\log L$ cost $C_m(R/N)^{-m}$ on that annulus, and the undifferentiated logarithm costs $C(1+\log R)$. Fourier aliasing on the $N^4$ grid bounds the outer difference by $C(1+\log R)/R$, uniformly in $u$.

On the inner part, $q=2\pi n+u$ in the shifted sum and $q=2\pi n$ in the unshifted sum. For $0<|q|\le 2R$, expansion of $2(1-\cos k_\mu)$ gives
$$
 \left|\log\frac{N^2L(q/N)}{|q|^2}\right|\le C\frac{|q|^2}{N^2}.
$$
At most $C R^4$ summands occur, including the isolated $n=0$ shifted term. Hence replacing every lattice logarithm in these inner sums by $\log|q|^2$ incurs error at most $C R^6/N^2$.

## Identification of the cutoff sum

For $u\ne0$ consider the finite shifted-minus-unshifted sum of $\chi(q/R)|q|^{-2z}$ at the same two grids and omit the unshifted zero. If $T\ge R$, the difference of the two cutoff sums is the shifted-minus-unshifted sum of
$$
 [\chi(q/T)-\chi(q/R)]|q|^{-2z}.
$$
On a compact set of $z$ in $\Re z>-1/2$ its fifth derivative has $L^1$ norm at most $C R^{-1-2\Re z}$. Indeed the bulk radial integral is bounded by a constant times $\int_R^\infty r^{-2-2\Re z}dr$ and each cutoff annulus satisfies the same bound at its radius. Poisson summation on $2\pi\mathbb Z^4$ cancels the zero Fourier frequency in the shifted difference; integration by parts in a largest frequency component gives a summable $|m|^{-5}$ bound on the rest. The cutoff sums thus converge locally uniformly in this half-plane to a holomorphic function. On $\Re z>2$ they converge absolutely to the difference of the two spectral zeta functions. Uniqueness of continuation gives the same difference at $z=0$. Equivalently, its negative derivative is the logarithm of $\det_\zeta(-\Delta_u)/\det'_\zeta(-\Delta_0)$.

At the derivative $z=0$ the tail bound is $C(1+\log R)/R$. This follows by applying the same fifth-derivative estimate directly to $[\chi(q/T)-\chi(q/R)]\log |q|^2$ and letting $T\to\infty$. Taking $R=N^{2/7}$ for sufficiently large $N$ proves, uniformly for all nonzero twists,
$$
 \left|
 \log\!\left( N^2\frac{\prod_k L(k+u/N)}{\prod_{k\ne0}L(k)}\right)
 -\log\frac{\det_\zeta(-\Delta_u)}{\det'_\zeta(-\Delta_0)}
 \right| \le C(1+\log N)N^{-2/7}.                                  \tag{2}
$$
Both determinants vanish at zero twist. The terms singular as $u\to0$ are the single logarithms $\log(N^2 L(u/N))$ and $\log|u|^2$; their difference extends continuously with value zero.

## Passage to the angular integral

The charged Pfaffian contributes two identical factors. By the [overlap comparison, equation (2)](thermal_flat_determinants.md), changing the ratio of two shifted scalar products to the corresponding ratio of $A$ products costs at most $C/N$ in the logarithm. Applying (2) to all scalar products identifies the pointwise limit of the normalized density in [equation (3)](thermal_flat_determinants.md) with the squared determinant ratio in (1).

For any twist $u$ the least shifted distance is $d(u)/N$. Near zero the symbol expansion gives $4A(k)=|k|^2(1+O(|k|^2))$. The mode nearest zero has $N^2A$ bounded uniformly in $u$. Since $A(k)$ is bounded below by a positive constant times the squared torus distance of $k$ to zero on the entire torus, a minimizing mode has $|k|\le C/N$ in the centered momentum cube. Applying the expansion at the nearest mode and at a minimizing mode gives
$$
 (1-C/N^2)d(u)^2\ \le\ 4N^2\min_k A(k+u/N)\ \le\
 (1+C/N^2)d(u)^2 .
$$
Taking the minimum with the neutral thermal grid replaces $d(u)$ by $\min(\pi,d(\alpha+\tau))$ on $U_\alpha$. Since $4(N/b)^2=4096$, the pointwise centered inverse-square limit is the second bracket of (1) times $4096$. The integrands including the density are bounded by $C d(\alpha)^{-3}$ near a center and by $C d(\alpha+\tau)^2$ near a resonance, uniformly by the [determinant bounds](thermal_flat_determinants.md). Dominated convergence proves (1). Its integrand is positive on an annulus about any resonance. Uniform control of the compact gauge integral remainder when $g^2=K_0/\log N$ is still a separate estimate.

Signed by OpenAI Codex, source reviewer.
