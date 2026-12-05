# The matrix of centered four-gluino coefficients in a physical spectral window

Issue #305, B02/C14. Li Botao (operator), OpenAI Codex (derivation, score agent). Use the [centered terminal sources and filter](chiral_spectral_window.md), the original positive massless vacuum integral $Z_0$, and the [thermal overlap Pfaffian identity](fixed_resolution_chiral_reflection.md). Fix the finite terminal row spaces of opposite chirality in the two time halves. The original gauge factor is $d\mu_\beta$ and the vacuum gauge probability is $d\mu_\beta\operatorname{Pf}(CD)/Z_0$. The block width is $b$.

### The raw contribution on every singular field

Let $\Pi_+$ and $\Pi_-$ project onto the positive and negative chirality zero modes of the fine operator $D$. At fixed fields with four zero modes, the centered mixed word can only receive a contribution with two mean rows of each chirality. It vanishes unless $\operatorname{rank}\Pi_+=\operatorname{rank}\Pi_-=2$. On this stratum write $B_\pm=Q_\pm\Pi_\pm Q_\pm^*$ for the positive terminal compressions by the two physical mean maps before their $b^{-1/2}$ factors. For terminal kernels $P,S$ on the positive and negative spaces respectively, the **undivided** coefficient on this stratum equals
$$
 \frac{\sqrt{|\det' D|}}{4b^2}
 \operatorname{Tr}(P B_+)\operatorname{Tr}(S B_-).
$$
Here $|\det' D|$ is the product of all nonzero singular values. Indeed, give each exact zero mode the small eigenvalue $\epsilon>0$ by adding $\epsilon(\Pi_++\Pi_-)$ to $D$. The original positive orientation extends along this regularization, for example by first adding a positive scalar on the whole space and then removing it on the invertible complement. Its vacuum is $\epsilon^2\sqrt{|\det' D|}$ on the four-mode stratum. The same-side centered traces in the two-parameter Pfaffian derivative each have leading term $(b\epsilon)^{-1}\operatorname{Tr}(P B_+)$ or $(b\epsilon)^{-1}\operatorname{Tr}(S B_-)$. Each trace enters with factor $1/2$. The opposite-chirality inverse has no pole since the zero-mode projection preserves chirality. After multiplying by the vacuum and taking $\epsilon\downarrow0$ only the displayed product survives. The positivity orientation also follows by continuity at fixed fields from the original mass regularization $D_m=m+(1-m)D$, whose vacuum divided by $m^2$ has the same limit. The spectral filter $h(b|D|)$ is exactly one on both null spaces. The formula holds unchanged under filtering. For more than four zero modes the raw degree is too low, and on this untwisted adjoint lattice each nonzero kernel dimension is a multiple of four.

### Positive coefficient form and its physical contractions

Use the Hilbert space of matrices $X$ mapping the positive terminal row space to the negative one, with inner product $\operatorname{Tr}(X^*Y)$. On an invertible field put $A=b^{-1}Q_-D^{-1}Q_+^*$ and $A^{(h)}=b^{-1}Q_-h^2D^{-1}Q_+^*$. Define the positive operator $\Gamma$ on this matrix space by its quadratic form
$$
 \begin{aligned}
 \langle X,\Gamma X\rangle={}&
 \int_{D\ {\rm invertible}}
 \frac{d\mu_\beta\operatorname{Pf}(CD)}{2Z_0}
 \left|\operatorname{Tr}(X^* A)\right|^2 \\
 &+\int_{\operatorname{rank}\Pi_+=\operatorname{rank}\Pi_-=2}
 \frac{d\mu_\beta\sqrt{|\det' D|}}{4 b^2 Z_0}
 \left\| B_-^{1/2}X B_+^{1/2}\right\|_{\rm HS}^2 .
 \end{aligned}
$$
Here $\|Y\|_{\rm HS}^2=\operatorname{Tr}(Y^*Y)$. Replace $A$ by $A^{(h)}$ to obtain $\Gamma^{(h)}$. The finite-dimensional form is finite since its trace is the normalized raw reading for identity kernels on both spaces, as follows. For the map $X\mapsto SXP$, its operator trace against $\Gamma$ equals the original centered mixed reading for fixed charge-compatible kernels $P,S$. On invertible fields this trace gives $\operatorname{Tr}(S A P A^*)/2$ times the vacuum density. On the singular stratum the trace of the composite $X\mapsto S B_-X B_+P$ factors as $\operatorname{Tr}(S B_-)\operatorname{Tr}(B_+P)$. The full formula extends linearly from Hermitian charge-compatible kernels to complex linear combinations. Field-dependent physical kernels enter the same traces **before** gauge integration. The reflection pairing on a dictionary of physical operators is obtained by inserting its actual reflected kernels in these contractions. Its positivity requires a separate estimate.

### Arbitrary polarized tests at once

For the linear ramp of [PR #329](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e28de02a/n1/research/overlap_adjoint_20261205/terminal_spectral_window.md), write $y=b|z|/M$ for an eigenvalue $z$ of $D$. The dimensionless multiplier $M(1-h(b|z|)^2)/(b|z|)$ is zero below $y=1$, equals $4-y-3/y$ on $[1,2]$, and is $1/y$ above $2$. The maximum on the middle interval is $4-2\sqrt3$ at $y=\sqrt3$, greater than $1/2$. Normality of $D$ and the two row-map contractions therefore give
$$
 \|A-A^{(h)}\|\le (4-2\sqrt3)/M .
$$
The square root of $\langle X,\Gamma X\rangle$ is a direct-sum norm: take the scalar function $\operatorname{Tr}(X^*A)/\sqrt2$ in the vacuum probability space and the singular matrix function in the second integral with its stated weight. The singular coordinate is identical after filtering. By the reverse triangle inequality and trace duality,
$$
 \boxed{\displaystyle
 \left|\sqrt{\langle X,\Gamma X\rangle}
        -\sqrt{\langle X,\Gamma^{(h)}X\rangle}\right|
 \le \frac{4-2\sqrt3}{\sqrt2 M}\,\|X\|_1 .}
$$
The trace norm $\|X\|_1$ is the sum of the singular values. This also bounds field-dependent matrix tests with their supremum trace norm and with both quadratic forms evaluated before integration. It allows arbitrary complex, possibly non-factorized tests on these four-leg coefficients. A fixed trace-norm bound makes the estimate independent of the number of rows.

For signed physical readings on this complete finite pair of row spaces write $E=(4-2\sqrt3)\sqrt{\min(\operatorname{rank}1_+,\operatorname{rank}1_-)}/(\sqrt2 M)$, where $1_\pm$ are their identity operators. On the invertible fields integrate the trace norm of the difference of the rank-one operators formed from $A/\sqrt2$ and $A^{(h)}/\sqrt2$ in matrix space. The rank-one trace norm is the product of the two vector norms. Expanding the difference using its two outer factors, then using Cauchy–Schwarz and $\|A-A^{(h)}\|_{\rm HS}/\sqrt2\le E$, gives
$$
 \|\Gamma-\Gamma^{(h)}\|_1
 \le E\big(\sqrt{\operatorname{Tr}\Gamma}
             +\sqrt{\operatorname{Tr}\Gamma^{(h)}}\big)
 \le E\big(2\sqrt{\operatorname{Tr}\Gamma}+E\big).
$$
The last inequality is the triangle inequality in the direct sum for the identity kernels, with the common square root of their singular trace as an extra coordinate. For bounded field-dependent kernels the same integrated trace-norm proof bounds the absolute change of any physical mixed reading by the last right side times $\sup_U\|P(U)\|\|S(U)\|$. Thus one scalar identity-probe upper bound controls the high-energy error of every signed four-gluino reading on these row spaces. The corresponding uniform interacting infrared bound and reflection positivity for general physical dictionaries remain open.

Signed by OpenAI Codex, score agent, under Li Botao.
