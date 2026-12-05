# A bounded source derivative equivalent to terminal normalization

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. The following test is on the **actual** averaged block $Q_b$, including source saturation on all admitted gauge fields. It asks for a bound below one on a single nonnegative expectation at a fixed dilution of the physical source strength.

Let $P=Q_b^TQ_b$ have the fixed terminal rank $r=12\cdot32^4$. The source strength $0<x<1$ and its physical value $x_b=2/(b+1)$ are those of [the exact source polynomial](terminal_quadratic_response.md). Write
$$
 F_N(x)=\int dU\,\prod_\square W_\beta(U_\square)
                 (1-x)^{r/2}\operatorname{Pf}(C[D+xP/(1-x)]) .
$$
The cited factorization gives a polynomial $F_N(x)=\sum_{j=0}^{r/4}a_j x^{2j}$ over source degrees, with $a_j\ge0$ and $a_0=Z_0>0$. At $x_b$, the physical terminal ratio equals $[(1+b^{-1})/2]^{r/2} F_N(x_b)/Z_0$ because $c_b/(1-x_b)=(1+b^{-1})/2$. Hence boundedness of $F_N(x_b)/Z_0$ is the exact original fixed-resolution criterion.

Give degree $j$ probability $a_j x^{2j}/F_N(x)$. Its mean and its logarithmic derivative are
$$
 \frac{xF_N'(x)}{2F_N(x)}=\langle j\rangle_x,\qquad
 x\,\partial_x\langle j\rangle_x
 =2\big(\langle j^2\rangle_x-\langle j\rangle_x^2\big).
$$
Along the running bare family at this fixed terminal resolution, the full terminal bound holds **if and only if** there exist fixed $0<\lambda\le1/\sqrt2$ and $\delta>0$ such that
$$
 \sup_N\frac{\lambda x_b F_N'(\lambda x_b)}{2F_N(\lambda x_b)}
 \le 1-\delta .                                                      \tag{1}
$$
Indeed if $H=\sup_N F_N(x_b)/Z_0<\infty$, $j\lambda^{2j}\le\lambda^2$ for integers $j\ge1$ and $\lambda^2\le1/2$. The mean at $\lambda x_b$ is at most $\lambda^2(H-1)$, which can be made at most $1/2$. Conversely the probability of $j=0$ at $\lambda x_b$ is at least $1-\langle j\rangle_{\lambda x_b}\ge\delta$, because every nonzero integer degree contributes at least one. The maximum degree is $r/4$, so
$$
 \frac{F_N(x_b)}{Z_0}\le
 \lambda^{-r/2}\frac{F_N(\lambda x_b)}{Z_0}
 \le\lambda^{-r/2}/\delta .
$$
The change of strength is only in the test: the conclusion bounds the same terminal source at $x_b$ with its original contact and physical scaling.

For a direct gauge observable set $t=x/(1-x)$ and give fields probability proportional to the integrand of $F_N(x)$. Where that weight is positive, the tilted matrix $D+tP$ is invertible. Its log Pfaffian derivative is half the real trace of $(D+tP)^{-1}P$. On the complementary zero set the source polynomial vanishes identically for positive $x$ by its positive coefficients or its kernel criterion, so its derivative vanishes as well. Differentiation of the finite polynomial gives exactly
$$
 \langle j\rangle_x=
 \frac1{4(1-x)}\left\langle
 t\,\operatorname{Re}\operatorname{Tr}\!\left[(D+tP)^{-1}P\right]-r x
                       \right\rangle_{F_N(x)} .                     \tag{2}
$$
This test has a fieldwise bound without a smallest-singular-value denominator. In fact at a field of positive tilted weight let $d=\dim\ker D$. Let $i\omega$, $\omega>0$, run over the distinct eigenvalues on the positive imaginary axis of the compressed skew covariance on the orthogonal complement of $Q_b\ker D$, with multiplicity as in [the source factorization, equation (2)](terminal_quadratic_response.md). The conditional mean of the degree is
$$
 \frac d4+
 \sum_{\substack{\omega>0\\{\rm distinct\ positive\ frequencies}}}
 \frac{\operatorname{mult}(i\omega)}2
                 \frac{x^2\omega^2}{1+x^2\omega^2}
 \ \in [0,r/4] .                                                     \tag{3}
$$
At a detected four-mode field the first summand equals one at every positive strength. Formula (3) makes explicit the contribution of exact kernels to (1). It also shows why merely bounding (2) by a fixed constant above one gives no proof of (1).

At fixed period the original compact weak-coupling comparison already gives a strict margin for a common choice of dilution. The densities of $F_N(x)$ and $xF_N'(x)$ after the original collar are continuous raw coefficients, with a positive central value for the denominator, so the logarithmic central residue reduces their ratio to that at the thermal center. There $d=0$ and $\omega\le\|D^{-1}-1\|=\sqrt{s_*^{-2}-1}\le N$, $s_*=\sin(\pi/(2N))\ge1/N$. Using $x_b\le2/b$ in (3) gives
$$
 \sup_N\lim_{\beta\to\infty}\langle j\rangle_{\lambda x_b}
 \le (r/4)\,(64\lambda)^2 .
$$
For example $\lambda=1/(64\sqrt r)$ gives an upper bound $1/4$. [Fixed-period compact residue](thermal_inverse_moment.md). The estimate still required is (1) at the running $\beta_N$, under the diluted positive source probability in (2). The matching of this criterion to the full fixed-resolution source ratio is exact.

Signed by OpenAI Codex.
