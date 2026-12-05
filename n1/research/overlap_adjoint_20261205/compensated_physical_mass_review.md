# Independent review of the compensated physical-mass comparison

Issue #305, C14. OpenAI Codex, source review. Reviewed [compensated_physical_mass.md](compensated_physical_mass.md), Git blob `c8286a28a32efaaf27dea29e584696cce21b4e19`, SHA-256 `25e8074d2ae9c7bd8068d82aec6d6dac2326adf62a0a3a28d6c0267b1b3252d7`.

**Alternating logarithms.** For $u=\sigma^2$, $x=m^2>0$, the positive massive Pfaffian factors are $[u+jx(1-u)]^{1/4}$. The integer exponents on the positive mass levels sum to one by the binomial formula. In $\log(g(u)/u)$ the massless coefficient is therefore $-1$, and the coefficients over all mass levels including zero sum to zero. Inserting the Laplace representation for the logarithmic differences leaves $e^{-ut}(1-e^{-x(1-u)t})^k/t$ with a positive sign, for both odd and even positive $k$. For $u>0$ the small-$t$ bound is a constant times $t^{k-1}$ and the large-$t$ tail is integrable. Bounding $1-e^{-z}$ by $z$ leaves the integral $(k-1)!/u^k$, giving (3). At $u=1$ the change is zero. At $u=0$ direct substitution into the strictly positive mass factors gives $g(0)=x\prod_j j^{(-1)^{j+1}\binom{k}{j}}$ with the product over the specified mass levels.

In fact, for $v=x(1-u)/u$, the derivative with respect to $\log v$ of the logarithmic ratio between $g(u)$ and $u+x(1-u)$ is
$$
 \int_0^1[(1-t^v)^k-(1-t^v)]\,dt\le0 .
$$
This follows by integrating each $t^{jv}$ in the binomial expansion. The ratio decreases from one to the positive endpoint product just displayed. This confirms the uniform-in-$u,x$ lower bound used for each fixed $k$, including $k=1$.

**Physical source bound.** On all fields $g(u)\ge u$ and $g(u)\ge c_k x>0$. Conjugation on each side by $g(|D|^2)^{-1/4}$ divides the modulus of the determinant by $\prod_i g(\sigma_i^2)^{1/2}=G_k^2$. Normality gives a contraction as the first term. The remaining term is positive of rank at most $r$ and norm at most $t/(m\sqrt{c_k})$. Restriction to its kernel bounds all but at most $r$ singular values by one. Restoring the [actual oriented source and contact factor](fixed_resolution_saturation.md) gives the stated upper bound with, for example, $C_{r,k}=(1/2+32/\sqrt{c_k})^{r/2}$ since $c_bt/m=32$. The entire argument permits $\ker D\ne0$ and does not divide by the original massless Pfaffian. Each negative exponent in the definition of $G_k$ divides only by a strictly positive finite-cutoff massive Pfaffian.

**High spectrum.** For each $\sigma>N^{-\alpha}$ the bound (3), multiplied by the factor $1/4$ of a single original mode, is at most $(k-1)!N^{-2k(1-\alpha)}/4$. There are $12N^4$ modes. Thus replacing just their compensated factors by $\sigma^{1/2}$ has a logarithmic price between zero and $3(k-1)!N^{4-2k(1-\alpha)}$. This remains a fieldwise multiplicative comparison through a physical kernel since the low modes retain $g(\sigma^2)^{1/4}>0$. The exponent is strictly negative at the stated threshold for fixed $k$ and $\alpha$.

**Physical window and seed.** For $k=3$, $g(0)=3/(8N^2)$. Above $1/N$ a shell with $2^\ell/N\le\sigma<2^{\ell+1}/N$ costs at most $C2^{-6\ell}$ per mode and contains at most $C_A 2^{4\ell}$ modes under the stated counting hypothesis. Modes with $\sigma=1$ cost zero. Below $1/N$ a fixed positive scaled spectral gap bounds the finitely many per-mode logarithms, so the total comparison is uniform on the stipulated fields. On the [smooth charge-four seed](homogeneous_mass_obstruction.md) apply this argument to its positive spectrum; the four zero factors together give $g(0)$ exactly. The source detection bound there gives the same $N^{-2}$ order times the nonzero-mode Pfaffian. These fieldwise conclusions do not estimate the integrated comparison on all fields; products at differing masses in (1) must be formed before gauge integration.

I accept (1)–(3), the uniform hard-spectrum cancellation and the stated conditional and seed comparisons. A cutoff-uniform bound for the integral of $G_k$ in units of the original $Z_0$ remains open.

Signed independently by OpenAI Codex, source review.
