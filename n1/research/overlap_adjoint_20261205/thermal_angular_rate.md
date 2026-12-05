# Quadratic cutoff error in the first thermal angular coefficient

Issue #305. Li Botao, operator. OpenAI Codex, transfer calculation. Use the period $N=32b$, $b=3^j$, the half-normalized overlap and the original scalar Laplacian $L$ of [the continuum coefficient](thermal_flat_continuum_coefficient.md). Denote the inner weak-coupling limit on the left of its equation (1) by $I_N$ and the angular integral on the right by $I$. There is a constant $C$ such that
$$
|I_N-I|\le C N^{-2}.
$$

## A uniform shifted-product estimate

Fix a smooth radial function $\chi$ equal to one on the half-unit ball and zero off the unit ball. Extend it periodically on the principal momentum cube. For $k\ne0$ split
$$
\log(N^2 L(k))=\chi(k)\log|Nk|^2 + f(k)+2(1-\chi(k))\log N,
\qquad f(k)=\log L(k)-\chi(k)\log|k|^2.
$$
The periodic function $f$ has value zero at the origin by continuity. In the half-unit ball, $L(k)=|k|^2+O(|k|^4)$, with the order-$m$ derivatives of the remainder bounded by $C_m |k|^{4-m}$ through $m=7$. This follows by the Taylor series of each cosine, splitting off its constant and quadratic terms. Dividing by $|k|^2$ and taking the logarithm gives $|\partial^m f(k)|\le C_m |k|^{2-m}$ for $0\le m\le7$ there. Outside the ball $f$ is smooth.

For a nonzero integer Fourier mode of length $M\ge2$, separate $f$ by a smooth cutoff to $|k|\le2/M$. The inner Fourier contribution is bounded by $C M^{-6}$ by direct integration of $|k|^2$. In the outer contribution integrate by parts seven times in a coordinate with frequency at least $M/2$. The seventh derivative has $L^1$ norm bounded by
$$
C\left[1+M+\int_{1/M}^1 r^{-5}r^3\,dr\right]\le C' M.
$$
The middle term includes all derivatives of the cutoff, since the transition has volume $O(M^{-4})$ and each seventh-order term there is $O(M^5)$. Thus $|\widehat f(m)|\le C(1+|m|)^{-6}$. The smooth last term of the split has Fourier tail bounded by $C(1+\log N)(1+|m|)^{-7}$. On the $N^4$ grid shifted by $u/N$, subtraction of the unshifted grid cancels the constant mode. The remaining aliases have frequency $Nm$ for nonzero $m\in\mathbb Z^4$. Their absolute sum, including the grid cardinality, is bounded by $C[N^{-2}+(1+\log N)N^{-3}]$, uniformly in the twist $u$. The two smooth remainders have value zero at the omitted unshifted momentum.

The first term of the split gives the continuum cutoff sum with $q=2\pi n+u$ and cutoff $\chi(q/N)$, using representatives in the principal cube. For $T\ge N$, apply Poisson summation to $[\chi(q/T)-\chi(q/N)]\log|q|^2$ in the shifted-minus-unshifted difference. Its seventh derivative in any axis has $L^1$ norm bounded by $C(1+\log N)N^{-3}$. Indeed, away from the transition annuli this follows by integrating $C r^{-7}r^3$ for $r\ge N/2$. Each transition of radius $R=N$ or $T$ contributes at most $C(1+\log R)R^{-3}$. The zero frequency cancels and the nonzero integer frequencies contribute a summable multiple of $|m|^{-7}$. Sending $T$ to infinity and using the continuation argument in [the continuum coefficient](thermal_flat_continuum_coefficient.md) therefore gives, uniformly for all nonzero twists,
$$
\left|\log\!\left(N^2\frac{\prod_k L(k+u/N)}{\prod_{k\ne0}L(k)}\right)-\log\frac{\det_\zeta(-\Delta_u)}{\det'_\zeta(-\Delta_0)}\right|\le C N^{-2}.
$$
The logarithm $\ell=\log(4A/L)$ of the ratio of the overlap singular-value symbol squared $A$ to the scalar symbol has the same derivative bounds $C_m |k|^{2-m}$ through order seven. In equation (2) of [the finite determinant estimates](thermal_flat_determinants.md) the identity $4A/L=[1+(R-1)/B]/R$ gives this directly: the Taylor remainder $R-1$ vanishes to fourth order, $B=L/2$ vanishes to second order, and $R\ge1$. The preceding Fourier bound on $f$ applies to $\ell$ as well. Hence the difference of the shifted sums of $\ell$ is bounded by $C N^{-2}$. Together the determinant estimates give a multiplicative factor between $e^{-C/N^2}$ and $e^{C/N^2}$ for the quotient of the lattice and continuum normalized angular densities at every regular angle.

## Centering the smallest singular value

For each bounded continuum momentum $q\ne0$, expansion of $4A(q/N)=|q/N|^2+O(|q/N|^4)$ yields
$$
\left|\frac1{4N^2 A(q/N)}-\frac1{|q|^2}\right|\le C N^{-2}.
$$
For minimizing momenta on the compact twist torus, $q$ is bounded uniformly. Indeed $A(k)$ is globally bounded below by a positive constant times squared distance to zero, and the nearest grid momentum has $N^2 A$ bounded. Taking the maximum of the inverse symbol over these bounded momenta, including both charged colors and the neutral thermal grid, preserves this absolute error. Subtracting the corresponding neutral value preserves the order of the error. The physical inverse-square scaling multiplies both by $4(N/b)^2=4096$.

Near a central orbit write $u$ for the reduced twist from its center and $\tau=(0,0,0,\pi)$. For the charged grids all potential minimizing momenta for sufficiently large $N$ are $\pm\tau+u$ or $\pm\tau-u$. At $u=0$ the next squared continuum length is $5\pi^2$ while these candidates have length squared $\pi^2$. Restrict to a fixed sufficiently small neighborhood and use the uniform local symbol expansion on the bounded set above to preserve this separation. For the neutral grid use $\pm\tau$. On these neighborhoods separated from $q=0$, the function
$$
q\longmapsto \frac1{4N^2 A(q/N)}-\frac1{|q|^2}
$$
has first derivatives bounded by $C/N^2$, by differentiating the symbol expansion with its Taylor remainder. Its values agree at $\tau$ and $-\tau$ by evenness. Every candidate therefore has the same correction as the neutral mode up to $C |u|/N^2$. Taking the maximum over all candidates and subtracting the neutral reading bounds the error of the centered inverse-square factor by $C |u|/N^2$ near each of the sixteen centers. This calculation permits switches of the minimizing momentum.

The continuum density grows at most as $C d(\alpha)^{-4}$ near a center and vanishes at least to fourth order in $d(\alpha+\tau)$ at a resonance, where $d$ is periodic distance to $2\pi\mathbb Z^4$. The continuum centered inverse is at most $C d(\alpha)$ near a center. Thus the two error terms from changing the density and changing the centered inverse are each bounded near a center by $C N^{-2}d(\alpha)^{-3}$. Near a resonance the continuum inverse costs at most $C d(\alpha+\tau)^{-2}$, and the absolute error of the centered inverse is bounded by $C N^{-2}$. All these bounds are integrable against the four-dimensional angular volume. Integrating proves the asserted rate for the fixed-period weak-coupling coefficients. The gauge remainder at the running coupling remains open.

Signed by OpenAI Codex, transfer calculation.
