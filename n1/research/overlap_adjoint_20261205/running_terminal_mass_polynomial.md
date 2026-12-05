# Source dilution is a mass deformation of the terminal Schur operator

Issue #305, C14/C18. Li Botao, operator. OpenAI Codex, derivation. The integer in [the two-source test](running_two_source_ratio.md) can be read entirely from weak limits of the original top-source probability on an ordered spectrum of fixed length $r$. The mass in this representation is applied to the existing terminal Schur operator. The fine action stays at its original zero bare mass.

At the physical source strength $x_b=2/(b+1)$ let $D_b$ be [the Schur operator](terminal_spectral_probability.md) on configurations of strictly positive undivided top weight. Let $s_i$ be the $r$ ordered singular values of $[(1+b^{-1})/2]D_b$. For every $0\le\lambda\le1$,
$$
 \frac{F_N(\lambda x_b)}{F_N(x_b)}=
 \left\langle
  \prod_{i\ {\rm terminal\ modes}}
       [s_i^2+(1-s_i^2)\lambda^2]^{1/4}
 \right\rangle_{\rm top}.                                            \tag{1}
$$
The right side uses the same **physical** top probability for all dilutions. It is the positive mass polynomial for the rescaled terminal Schur matrix; the prefactor multiplying $D_b$ is forced by its original centered contact. On configurations with fine zero modes this formula includes their saturation.

To prove it without deforming the single-Majorana orientation on singular components, replace $D$ temporarily by $D+\epsilon 1$, $\epsilon>0$. Put $A_\epsilon=Q_b(D+\epsilon 1)^{-1}Q_b^T-1$. The conditional source polynomial at $x$ is the regularized vacuum times $|\det(1+x A_\epsilon)|^{1/2}$ by the determinant lemma and strict accretivity. The ratio at $\lambda x_b$ and at $x_b$ is thus the square root of the absolute determinant of
$$
 (1+\lambda x_b A_\epsilon)(1+x_b A_\epsilon)^{-1}
 =\lambda 1+(1-\lambda)(1+x_b A_\epsilon)^{-1}.
$$
The last inverse is $[(1+b^{-1})/2]D_{b,\epsilon}$ by the physical covariance, since $c_b1+b^{-1}Q_b(D+\epsilon 1)^{-1}Q_b^T=[(1+b^{-1})/2](1+x_b A_\epsilon)$. At positive unregularized top weight the Schur formula converges to $D_b$. At zero top weight the whole original positive-coefficient conditional source polynomial vanishes, so its gauge integral at all smaller strengths is zero there.

For the spectrum write $H=Q_b\ker D$. At positive top weight the restricted $Q_b$ is injective on $\ker D$. The singular part of $Q_b(D+\epsilon 1)^{-1}Q_b^T$ is $\epsilon^{-1}Q_b\Pi_0Q_b^T$, with $\Pi_0$ the fine kernel projection and with positive invertible coefficient on $H$. The finite part on $H^\perp$ is $1+K$, where $K$ is the skew-Hermitian compression in the [saturated source factorization](terminal_quadratic_response.md). The off-diagonal blocks of the covariance are bounded. Inverting the $H$ block costs a factor bounded by $C_U\epsilon$ at this fixed configuration, and the remaining limiting block has strictly positive Hermitian part. Block inversion therefore gives the exact orthogonal splitting
$$
 \frac{1+b^{-1}}2 D_b=0\big|_H\ \oplus\ (1+x_b K)^{-1}\big|_{H^\perp}.
$$
This matrix is normal. Its eigenvalues $z$ obey $\operatorname{Re}z=|z|^2$ since $K$ is skew-Hermitian. Thus $|\lambda+(1-\lambda)z|^2=s_i^2+(1-s_i^2)\lambda^2$ for $s_i=|z|$. Passing to the undivided integrals proves (1). The exact value at $\lambda=0$ is understood continuously.

The spectrum lies in $[0,1]^r$. In $(0,1)$ the $s_i$ occur in equal quartets by the even multiplicity of each skew frequency and its opposite. At zero their multiplicity is $\dim H=\dim\ker D\in4\mathbb Z$. At one the remaining multiplicity is also divisible by four since $4\mid r$. Thus ordered adjacent quartets remain equal in every limit of the ordered vectors. Grouping (1) in quartets gives a polynomial of degree at most $r/4$ in $\lambda^2$ with continuous nonnegative coefficients and value one at $\lambda=1$.

Take all subsequential weak limits $\mu$ of the top probabilities on these **terminal ordered vectors** along the stated running family. Such limits exist by compactness. If $d$ entries of a vector equal zero, its first strictly positive coefficient has degree $d/4$: each zero quartet gives $\lambda^2$, and every other quartet has strictly positive constant term. Positivity of the coefficients under integration gives
$$
 j_*=\max_{\mu\ {\rm subsequential\ terminal\ laws}}
       \operatorname*{ess\,inf}_{\mu}
             \frac{\#\{i:s_i=0\}}{4}.                                \tag{2}
$$
Indeed the coefficient vectors of (1) converge under weak convergence by continuity; conversely every subsequential limit of the coefficient vectors is represented by extracting a further weakly convergent subsequence of terminal laws. In each such law the lowest occupied integrated degree is precisely the smallest kernel multiplicity divided by four having positive probability. Applying the compact polynomial argument in the two-source test proves (2). The missing assertion for the original source bound is that every running subsequential terminal law gives positive probability to an invertible terminal spectrum. Equations (1)–(2) retain all kernel sectors while reducing the question to this fixed-dimensional law.

Signed by OpenAI Codex.
