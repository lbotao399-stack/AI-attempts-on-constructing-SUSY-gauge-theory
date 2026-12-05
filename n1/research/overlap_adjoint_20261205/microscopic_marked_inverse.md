# Cubic growth of the marked inverse on the actual charged massless source

Issue #305, C14. Li Botao, operator. OpenAI Codex, derivation and check of the [replica factorization](microscopic_defect_contact_factorization.md) by phase_review. Input main `29ecb7cb6d831372c48e16f5044e3528880ffa21`. Use a single microscopic charge on one of the [incoming thermal Green patches](microscopic_defect_zero_modes.md). Write $D'$ for its outgoing massless overlap, $Q'$ for its actual terminal average, and $L'=D'+tQ'^*Q'$ for the physical terminal lift, with $t=(bc_b)^{-1}$ and $b=N/32$. On almost every field of this image the kernel has exactly four detected modes, $T_b'>0$, and $L'$ is invertible by [analytic detection](microscopic_defect_detection.md) and accretivity.

Let $P_S$ project onto all endpoint coordinates of the changed bonds. On the same fixed contour $\Gamma$ around the positive Wilson band as in [the sparse-source estimate](blocked_sparse_source_exclusion.md) write $R'(z)=(z-H(U'))^{-1}$. For the orthonormal site-spin-color coordinates $e_i$ in the marked range set $y_i(z)=\mathrm{chir}\,R'(z)e_i$. Then
$$
 \mathcal S=\int_\Gamma\sum_{\substack{i\\\mathrm{marked\ coordinates}}}
      \operatorname{Re}\langle y_i(z),L'^{-1}y_i(z)\rangle\,|dz|
      \ge cN^3 ,\qquad
 \frac{T_b'\mathcal S}{p_0}\le C N^{-3}.                             \tag{1}
$$
Here $p_0$ is the positive incoming massless Pfaffian. The marked Hilbert–Schmidt price used in the earlier conditional theorem, evaluated at the outgoing field, is at least $c'N^3$ by Cauchy–Schwarz and the fixed contour length, rank and Wilson resolvent bounds. The estimates concern the charge-carrying neighborhood itself, where inverse prices cannot obey a logarithmic bound.

### Lower bound on the marked coordinates

Fix a unit zero mode $v$. Localization gives $\|Q'v\|\le C/N$ and a fixed-size core around $S$ carrying at least half of its norm. The incoming inverse bound gives $\|P_{\rm core}D_0^{-*}\|\le C$ by square summability of each of its finitely many rows. Thus $\|D_0^*v\|\ge c$, using $P_{\rm core} v=P_{\rm core}D_0^{-*}D_0^*v$. Normality gives $D'^*v=0$. Take the adjoint of the Riesz formula for $D'-D_0$ with $R'(z)$ on the left of the Wilson difference and $R_0(z)$ on its right. The middle stencil is supported on $P_S$ and uniformly bounded. By Cauchy–Schwarz on the fixed contour,
$$
 c\le\|(D'-D_0)^*v\|^2
 \le C\int_\Gamma\|P_S R'(z)^*\mathrm{chir}\,v\|^2\,|dz| .
$$
For any marked column $y=y_i(z)$, $\langle v,y\rangle=t\langle Q'v,Q'L'^{-1}y\rangle$ because $v$ is a left zero mode. With $w=L'^{-1}y$ the Ginsparg–Wilson identity gives
$$
 \operatorname{Re}\langle y,L'^{-1}y\rangle
 =\|D'w\|^2+t\|Q'w\|^2
 \ge \frac{|\langle v,y\rangle|^2}{t\|Q'v\|^2}
 \ge c N^3 |\langle v,y\rangle|^2 .
$$
Sum and integrate to obtain the lower bound in (1).

### Raw marked numerator

At fixed $y_i(z)$, put the ordered linear forms $y_i(z)^*\chi_1$ and $(C y_i(z))^T\chi_1$ in copy one of [the two-copy Wick calculation](microscopic_defect_contact_factorization.md). At copy parameter one their signed product, with the terminal insertion and the original factor $c_b^{r/2}$, has absolute value $T_b'|\langle y_i(z),L'^{-1}y_i(z)\rangle|/p_0$. The minus sign in the covariance is the one from the original positive Berezin exponent.

Generate the product by taking the linear coefficient of a scalar multiplying that bilinear in the first exponential. Both marked rows have uniformly bounded exponential envelopes about $S$ by the gapped Wilson resolvent; adjoining the corresponding rank-two skew matrix, with scalar of modulus at most one, preserves the trace-class estimate on the sandwiched local perturbation. In the replica determinant the diagonal blocks consequently have trace norm bounded by a fixed constant, and the two off-diagonal blocks by $C|w|N^{-3/2}$, where $w$ is the complex cross covariance parameter. The localized row estimate uses the same four-dimensional Green kernel and the $b^{-2}$ weights in $Q'$. Thus the generated coefficient is bounded on $|w|=N^{3/2}$ by Cauchy's integral in the scalar variable. This bound is uniform on $\Gamma$.

In the representation $\chi_2=w\chi_1+\eta$ with independent covariance $(1-w^2)[-(CD_0)^{-1}]$ for $\eta$, the two fine probes can supply at most two generators to the radical of $CD'$. For an outgoing kernel of dimension $d\ge4$, at least $d-2$ further generators from the terminal rows are required. Each carries a factor $w$. The measured polynomial is therefore divisible by $w^{d-2}$. The maximum modulus bound yields $C N^{-3(d-2)/2}$ at one, which proves (1) after the fixed sum and integral. This argument also defines the undivided observable at exceptional fields through its Grassmann coefficients.

Summing over all single placement images and both signs, with the original Wilson cost $a$ as in [the position estimate](microscopic_defect_position_sum.md), bounds the sum of the marked integrals divided by the **incoming patch vacuum** by $C N e^{-a\beta}$. It tends to zero for $a\liminf(\beta/\log N)>1$. This statement weights the marked numerator with the full terminal source and does not extend by itself to unrelated large inverses on the complementary gauge fields.

Signed by OpenAI Codex.
