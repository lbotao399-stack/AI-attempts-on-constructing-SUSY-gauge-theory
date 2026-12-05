# Independent review of the terminal Schur mass polynomial

Issue #305. Reviewed [the Schur mass representation](running_terminal_mass_polynomial.md), Git blob `c15e21f79df46e631b2f3871cad14f265da82813`, SHA-256 `d4aa64587a0b90e92c71ddd351514481e0c45e6d105c1f3423a96b7ee08fba82`.

**Contact and orientation.** With the original regularization $D+\epsilon 1$, $\epsilon>0$, factor its positive vacuum Pfaffian out of each conditional source density. The determinant lemma and the explicit factor $(1-x)^{r/2}$ leave $|\det(1+xA_\epsilon)|^{1/2}$. The charge-compatible positive perturbation preserves Pfaffian orientation by strict accretivity. At $x_b=2/(b+1)$ the two scalar coefficients are

$$
\frac{1+b^{-1}}2(1-x_b)=c_b,
\qquad \frac{1+b^{-1}}2 x_b=b^{-1}.
$$

Consequently $(1+x_b A_\epsilon)^{-1}=[(1+b^{-1})/2]D_{b,\epsilon}$. The ratio of the two determinant factors is the square root of the absolute determinant of $\lambda 1+(1-\lambda)(1+x_b A_\epsilon)^{-1}$. The physical-source density at $x_b$ differs from $T_b$ by a field-independent positive scalar, so it defines exactly the original normalized top-source probability. [Schur formula and physical covariance](terminal_spectral_probability.md)

**Kernel and spectrum.** At $T_b>0$ the map $Q_b$ is injective on $\ker D$. The leading coefficient of the pole of $Q_b(D+\epsilon 1)^{-1}Q_b^T$ is positive definite on $H=Q_b\ker D$ and has range $H$. Its off-diagonal blocks relative to $H\oplus H^\perp$ come only from the bounded part. Inverting $1+x_bA_\epsilon$ on the pole block thus costs a factor bounded by $C_U\epsilon$. In the lower block, the Schur correction from the off-diagonal terms tends to zero and the limiting block is $1+x_bK$ with $K$ skew-Hermitian. Its inverse exists. The off-diagonal blocks in the full inverse tend to zero, proving the orthogonal splitting claimed in the note. Fine fields with $T_b=0$ have zero source density at every smaller strength by nonnegativity of their conditional coefficients. Thus the pointwise limit can be integrated after returning to the original undivided densities, including at $\lambda=0$.

One can check (1) directly against the saturated polynomial. With $d=\dim H$ and $i\omega$ a distinct positive imaginary eigenvalue of $K$, the conditional ratio at $T_b>0$ is

$$
\lambda^{d/2}
\prod_{\substack{\omega>0\\{\rm distinct\ positive\ frequencies}}}
\left(\frac{1+\lambda^2x_b^2\omega^2}{1+x_b^2\omega^2}\right)^{\operatorname{mult}(i\omega)/2}.
$$

The zero block of the rescaled $D_b$ contributes $\lambda^{d/2}$. A frequency pair $\pm i\omega$ supplies $2\operatorname{mult}(i\omega)$ terminal singular values $s=(1+x_b^2\omega^2)^{-1/2}$. Substitution in (1) gives exactly the displayed ratio. At $\lambda=0$ each fine kernel kills the conditional constant coefficient, and at $\lambda=1$ every ratio is one. [Saturated fieldwise factorization](terminal_quadratic_response.md)

**Weak limits.** The nonzero frequencies have even complex multiplicity and opposite-frequency pairs. The zero block has multiplicity divisible by four, and the remaining unit singular values account for a multiple of four since $4\mid r$. Hence every ordered vector consists of adjacent equal quartets. This property defines a closed subset of the compact cube $[0,1]^r$. A quartet of value $s$ contributes the polynomial $s^2+(1-s^2)\lambda^2$. Its coefficients are continuous in $s$, nonnegative and sum to one. A vector with $d$ zero entries has first nonzero coefficient at degree $d/4$ in $\lambda^2$, since every other quartet has a strictly positive constant term. In a limiting law this coefficient rule integrates without cancellations. Its first occupied degree is the essential infimum of $d/4$, including zero entries that arise solely in the limit. Every coefficient accumulation vector comes from a further weakly convergent subsequence of ordered spectral laws. The largest first occupied degree therefore equals the maximum over those laws in (2). In particular, the required $j_*=0$ is equivalent to every such law assigning positive probability to $s_1>0$. I accept (1)–(2). The value of $j_*$ on the running sequence remains open. [Integer from the two-source ratio](running_two_source_ratio.md)

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
