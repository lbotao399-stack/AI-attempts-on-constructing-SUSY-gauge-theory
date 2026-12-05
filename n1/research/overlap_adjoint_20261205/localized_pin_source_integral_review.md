# Independent review of gauge integration with local positive pins

Issue #305, C14. Input main `29ecb7cb6d831372c48e16f5044e3528880ffa21`. Li Botao, operator. OpenAI Codex, phase_review. Reviewed [the summed source integral](localized_pin_source_integral.md), Git blob `38b9bad14dc3a78da2fb44a5bb607bba8ddbf2e1`, using [the endpoint comparison](localized_pin_comparison.md), Git blob `ede1928ab73b6b5d34694ee23eb671a7af759677`.

### The determinant and the gauge integral

Write $L=D+tP$, $L'=D'+tP$ for the two physical terminal lifts on a link replacement retaining $P=Q_b^*Q_b$. Here $t=1/(bc_b)$, $c_b=(1-b^{-1})/2$ and the fixed terminal rank is $r=12\cdot32^4$. For a nonempty selection $I$ of marked cubes let $W_I=\sum_{j\in I}W_j$ with $W_j(x)=\exp[-2s d_N(x,S_j)]$ times the identity in spin and color. The sets $S_j$ are the uniformly bounded modified bond endpoints. For $\lambda>0$ put $M=L+\lambda W_I$. Its Hermitian part is positive definite since $\operatorname{Re}D=D^*D$, $P\ge0$, and the site multiplier $W_I$ is strictly positive at every finite cutoff. The matrices $CP$ and $CW_I$ are skew. The antiunitary spin reality of the fine matrices is preserved by these real spin-diagonal additions. Nonreal determinant eigenvalues pair under conjugation, and real eigenvalues of $M$ are positive. Thus $\det M>0$. On the straight interpolation from the identity to $M$ these arguments give a real nonzero Pfaffian, positive by the identity endpoint and its original orientation. Consequently $T_{b,\lambda W_I}=c_b^{r/2}\operatorname{Pf}(CM)>0$, including fields with zero unpinned density.

Let $X=W_I^{-1/2}(D'-D)W_I^{-1/2}$ and $Y=\lambda^{-1}W_I^{-1/2}LW_I^{-1/2}$. Accretivity of $Y$ gives $\|(1+Y)u\|^2\ge\|u\|^2+\|Yu\|^2$, hence both $K=(1+Y)^{-1}$ and $1-K$ are contractions. Congruence by $W_I^{-1/2}$ yields the exact determinant ratios
$$
 \det L'/\det M=\det(1-K+\lambda^{-1}KX),\qquad
 \det(L'+\lambda W_I)/\det M=\det(1+\lambda^{-1}KX).
$$
For either ratio singular-value min–max bounds the $i$th singular value by $1+\lambda^{-1}\sigma_i(X)$. The [weighted Wilson-difference proof](localized_pin_comparison_review.md) gives $\sigma_i(X)\le C e^{-c i/|I|}$ on the two admitted endpoints. Summing the logarithms to $C|I|(1+|\log\lambda|)$ and bounding the remaining geometric tail gives $C|I|(1+|\log\lambda|)^2$. The same pin is used on both endpoints in the pin-to-pin comparison, so reversal proves its reciprocal bound. The outgoing source-to-pin inequality is one-sided, valid also when $T_b(U')=0$.

Under the [Haar-preserving replacements](blocked_sparse_source_exclusion.md), the simultaneous gauge-weight ratio is at most $(C e^{-a\beta})^{|I|}$ on the eligible inputs, and the retained data are unchanged. Sum over both signs, change Haar variables, and extend each positive integral to all incoming fields. For any nonnegative bounded retained-data function $f$, the outgoing source integral on the union is at most
$$
 \sum_{I\ne\varnothing}\zeta^{|I|}\int f\,T_{b,\lambda W_I}\,d\mu_\beta,
 \qquad \zeta=C\exp[-a\beta+C'(1+|\log\lambda|)^2].
$$
Here $d\mu_\beta$ contains the original gauge plaquette weight. Under its integral the sum is equivalently $c_b^{r/2}$ times the ordered Berezin integral of $e^{\chi^T CL\chi/2}$ multiplied by $\prod_j[1+\zeta e^{\lambda\chi^TCW_j\chi/2}]-1$. The bilinears are even and commute. Its coefficient after integration over $\chi$ is nonnegative term by term. For $\lambda=\exp(-\eta\sqrt\beta)$ with sufficiently small fixed $\eta>0$, $\zeta V\to0$ whenever $a\liminf(\beta/\log N)>4$, since $V=N^4$. A uniform bound $\int f T_{b,\lambda W_I}\,d\mu_\beta\le C_0 C_1^{|I|}\int f T_b\,d\mu_\beta$ would then give a vanishing relative excess by the binomial theorem. The needed integrated upper bound may also be sought directly for the positive sum.

### Absolute contribution of large selections

I obtained the following bound on this sum without any massless Green estimate. Denote by $Z_0$ the unrestricted original massless vacuum integral, by $Z_1$ the pure gauge integral and by $p(1)$ the identity-link massless Pfaffian. Suppose the number of available cubes is at most $C V$. For $0<\lambda\le1$ and $\zeta\le e^{-\kappa\beta}$ with $\kappa>0$ fixed, there are constants $B,c>0$ such that
$$
 \frac1{Z_0}
 \sum_{\substack{I\\ |I|\ge B V\beta^{-1-1/40}}}
     \zeta^{|I|}\int f T_{b,\lambda W_I}\,d\mu_\beta
 \le e^{-c V\beta^{-1/40}},\qquad 0\le f\le1 .                     \tag{1}
$$
The sum is over subsets of the specified array. This holds for every selection of centers and for the whole admitted gauge support on the original logarithmic coupling trajectory.

To prove it, take the energy shell $\beta E\le A_0 V$ with fixed $A_0$, where $E=S_W/4$. At $\delta=\beta^{-1/30}$, equation (4) of [the massless relative-pressure proof](massless_relative_pressure.md) bounds $\tfrac12\sum_i\log\max(\sigma_i(D),\delta)$ there by $\log p(1)+C_{A_0}V\beta^{-2/15}$. The singular-value trace inequality $\sum_i|\sigma_i(A)-\sigma_i(B)|\le\|A-B\|_1$ and the $\delta^{-1}$-Lipschitz bound for the clipped logarithm control the change on adding $tP+\lambda W_I$. Each scalar site pin has trace bounded by a constant including its twelve spin-color components, because its kernel decays exponentially from a fixed-size set in four lattice dimensions. Thus the change is at most $C\beta^{1/30}(r/N+\lambda |I|)$. The actual log determinant is bounded above by the clipped one. On the complementary shell, contraction of $D$ gives
$$
 T_{b,\lambda W_I}\le\exp[(rt+\lambda\operatorname{Tr}W_I)/2]
        \le C_r\exp(C\lambda |I|).
$$
Indeed each singular value of $D+tP+\lambda W_I$ is at most one plus the corresponding singular value of $tP+\lambda W_I$.

The same pressure proof gives $Z_0\ge p(1) Z_1\exp[-CV\beta^{-1/40}]$ and a pure-gauge probability at most $e^{-c_0V}$ for the complementary shell, with arbitrarily large fixed $c_0$ by increasing $A_0$. Use $p(1)\ge2^{-12V}$ and $|I|\le CV$ to absorb the complementary-shell bound with a single fixed $A_0$. Integrating the two estimates yields constants uniform over $I$:
$$
 \frac1{Z_0}\int T_{b,\lambda W_I}\,d\mu_\beta
 \le\exp[C V\beta^{-1/40}+C\lambda\beta^{1/30}|I|].
$$
The estimate for the empty set means the original terminal top coefficient. For all sufficiently large $N$, insert a count tilt $e^{\kappa\beta |I|/2}$. Its weighted sum in these same units is bounded by
$$
 e^{C V\beta^{-1/40}}
        [1+\exp(-\kappa\beta/2+C\lambda\beta^{1/30})]^{C V}
 \le e^{C' V\beta^{-1/40}} .
$$
On the restricted sum in (1), removing the tilt costs at most $e^{-\kappa B V\beta^{-1/40}/2}$. Take $B>2(C'+1)/\kappa$. The terms are nonnegative so the bound extends to every $0\le f\le1$. The denominator here is the unrestricted $Z_0$. Dividing by a potentially small retained-data probability would require further information. The remaining positive sum with fewer pins still requires control in original vacuum units.

I accept the source-integral bound (1), its ordered positive-exponent identity (2), the activity choice, and the stated scope of the unresolved estimate (3) in the reviewed note. Equation (1) of this review controls the indicated large subsets in unrestricted vacuum units. Signed by OpenAI Codex, independent reviewer phase_review.
