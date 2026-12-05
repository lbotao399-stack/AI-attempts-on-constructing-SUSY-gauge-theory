# Eliminating the high one-sided singular block in the original terminal Pfaffian

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap C14. Input main `5e0e6f2e`. Li Botao, operator. OpenAI Codex `/root/phase_review`, derivation. Use the [retained event $G_N$](physical_covariant_laplacian.md), the original thermal half-overlap $D$, real symmetric positive Laplacian $L$, unitary spin charge matrix $C$, physical coisometry $Q_b$, fixed terminal rank $r$, original contact $c_b=(1-b^{-1})/2$ and $t=(bc_b)^{-1}$. At $N=32b$ the original positive top density is $T_b=c_b^{r/2}\operatorname{Pf}(C[D+t Q_b^*Q_b])$ in its physical orientation. Below we take absolute determinants and their positive square roots.

At each field in $G_N$ take the ordinary singular-value decomposition $F=CDL^{-1/2}=U\Sigma V^*$. Here $U$ and $V$ are independent left and right unitary matrices, with blocks $U_-,V_-,\Sigma_-$ for singular values strictly below a threshold $0<\theta\le1/\sqrt{28}$, including all zeros, and blocks $U_+,V_+,\Sigma_+$ for their complement. The determinant of an empty matrix equals one. On the same fine field define
$$
 c_b^{r/2}\det(L)^{1/4}\det(\Sigma_+)^{1/2}
 \left|\det\!\left(\Sigma_-+t U_-^* C Q_b^* Q_b L^{-1/2}V_-\right)\right|^{1/2}.                         \tag{1}
$$
For fixed $\theta=1/\sqrt{28}$, (1) lies between $e^{-C_r(\log N)^{-3/4}}T_b$ and $e^{C_r(\log N)^{-3/4}}T_b$ on **all** of $G_N$. More generally its relative log-error wherever $T_b>0$ is at most $C_r(\log N)^{-3/4}/\theta$ if this quantity tends to zero. Both densities vanish at exactly the same fields in the retained event. The low determinant in (1) has dimension bounded by a constant times the original Wilson energy $E=S_W/4$. The high product and the positive Jacobian in (1) remain in the original normalization.

### Low dimension from the Wilson form

On the low right singular subspace, change a trial vector $v$ to $L^{-1/2}v$. The inequality $\|Fv\|^2\le\theta^2\|v\|^2$ and the [Wilson comparison](plaquette_low_mode_count.md) $L\le14D^*D+W$ imply $L/2\le W$ as forms on this transformed subspace. The event gives $N^2L\ge c\sqrt{\log N}$, so for sufficiently large $N$ also $L+N^{-2}\le2L$ everywhere. The dimension in question is bounded by the count of nonpositive eigenvalues of $L+N^{-2}-4W$. The heat-kernel/Birman–Schwinger proof in the linked comparison bounds that count by $3072\sum_{x\,{\rm sites}}(4W(x))^2\le C E$. One can replace a vanishing $W(x)$ by $W(x)+\varepsilon$ before taking $\varepsilon\downarrow0$ in the upper bound. Intersecting $G_N$ with the [retained action range](massless_source_action_range.md) gives dimension at most $C V/\beta$ with exponentially small omitted absolute weight in original vacuum units, including for the physical top. No uniform upper bound on that dimension is needed in the relative error below.

### Exact high determinant and Schur complement

Right multiplication of $C[D+tQ_b^*Q_b]$ by $L^{-1/2}$ changes its determinant by $\det(L)^{-1/2}$. The resulting rank-at-most-$r$ perturbation of $F$ is $t C Q_b^* Q_b L^{-1/2}$. The two independent singular bases change determinant phase only. Define the following $r$-dimensional matrix, setting it to zero for an empty high block:
$$
 H=t Q_b L^{-1/2} V_+\Sigma_+^{-1} U_+^* C Q_b^*.
$$
The projected massless Laplacian estimate gives $\|Q_b L^{-1/2}\|\le CN(\log N)^{-3/4}$, and $tN$ is bounded since $N=32b$. Thus $\|H\|$ and the norm of the perturbation of the fine high block relative to $\Sigma_+$ are at most $C(\log N)^{-3/4}/\theta$. Suppose this is below $1/2$. Sylvester's determinant identity makes the determinant of the high block $\det(\Sigma_+)\det(1+H)$. The matrix inverse identity for the high block gives the exact low Schur complement
$$
 \Sigma_-+t U_-^* C Q_b^*(1+H)^{-1}Q_b L^{-1/2}V_- .                   \tag{2}
$$
Thus the product $c_b^{r/2}\det(L)^{1/4}\det(\Sigma_+)^{1/2}|\det(1+H)\det(\text{matrix in (2)})|^{1/2}$ equals the original $T_b$ exactly on $G_N$, including every zero sector. Only the high block was inverted. This computation acts on the squared absolute Pfaffian. An independent row and column basis change of a one-sided singular-value decomposition need not act by Grassmann congruence on one Majorana field.

### Removing the high matrix even from the low insertion

First take $D$ invertible. The full normalized terminal determinant contains the $r$-dimensional update $tQ_bD^{-1}Q_b^*$. Its Hermitian part is nonnegative because $\operatorname{Re}D=D^*D$, hence $\|(1+tQ_bD^{-1}Q_b^*)^{-1}\|\le1$. By Sylvester's identity the square of (1) divided by $T_b^2$ is exactly
$$
 \frac{|\det(1+tQ_bD^{-1}Q_b^*-H)|}{|\det(1+tQ_bD^{-1}Q_b^*)|}
 =\left|\det[1-H(1+tQ_bD^{-1}Q_b^*)^{-1}]\right|.                    \tag{3}
$$
Indeed $L^{-1/2}V\Sigma^{-1}U^* C=D^{-1}$, and removing the high terms leaves precisely the update from the low singular coordinates. All singular values of the last matrix in (3) lie between $1-\|H\|$ and $1+\|H\|$. Taking the square root bounds the log ratio by $C_r\|H\|$, independently of every small singular value and of the growing low-block dimension.

At a singular field regularize the *original* $D$ by $D_m=m+(1-m)D$, $0<m\le1$, keeping the rest of the measure, contact and sources fixed for this algebraic limit. It is invertible and accretive. At fixed finite field and cutoff, continue the whole high cluster of $CD_mL^{-1/2}$ having at $m=0$ the prescribed high singular values, including every degeneracy at $\theta$. There is a positive gap between the finite low set and this high cluster. Hence its two singular projections are continuous and its least singular value is at least $\theta/2$ near zero mass. The empty-low and empty-high cases use the full or zero projections throughout. The preceding argument with $\theta/2$ gives mass-independent relative upper and lower factors as $m\downarrow0$. The high product is continuous on this cluster. For the low determinant modulus take continuous orthonormal frames for the orthogonal complements of the high left and right spaces, separately. The matrix in these frames is the compression of $C[D_m+t Q_b^*Q_b]L^{-1/2}$ between those two complements. Its absolute determinant equals that in singular frames even if eigenvectors rotate or the nullity changes. It is therefore continuous at $m=0$. The original Pfaffian is likewise continuous. Passing to the limit in the two multiplicative inequalities covers exact topological and accidental kernels, including undetected kernels where $T_b=0$. No inverse of the low block or quotient by a zero Pfaffian enters that limit.

### Original absolute normalization and ordered words

Integrate (1) on $G_N$ with the original gauge weight $d\mu_\beta$. For fixed $\theta$ its absolute difference there from $T_b$ costs at most $C_r(\log N)^{-3/4}\int T_b\,d\mu_\beta$. The discarded *original* top integral costs at most $C_r e^{-2V} Z_0$, with $Z_0$ the unrestricted massless vacuum partition. Since $\int T_b\,d\mu_\beta\ge2^{-r/2}Z_0$, the quotient of the integral of (1) on $G_N$ by the unrestricted top integral tends to one. Uniform boundedness of its integral in $Z_0$ units is equivalent to boundedness of every original terminal word at fixed resolution by [the top-word criterion](terminal_normalization_equivalence.md).

There is also a direct ordered-source version. On $G_N$ subtract from the physical terminal covariance the ordinary-transpose skew part of $b^{-1} Q_b L^{-1/2}V_+\Sigma_+^{-1}U_+^* Q_b^T$. Its norm is at most $C(\log N)^{-3/4}/\theta$. Equivalently multiply the original undivided polynomial by the [source exponential](terminal_spectral_sources.md) with minus this skew covariance and the original factor $1/2$ in the exponent. On invertible fields the remaining mean covariance is precisely the skew part from the low singular pairs and the noise contact is unchanged. The same continuous massive limit at a fixed singular field defines the polynomial through every null sector. The exponential has constant coefficient one, hence retains the first nonzero kernel-saturating coefficient exactly. Expanding its other terms and applying the [pointwise top envelope](terminal_normalization_equivalence.md) bounds every fixed word's absolute replacement error by $C_r(\log N)^{-3/4}T_b/\theta$ on $G_N$. This word construction and (1) each compare to their original physical readings; (1) only claims the stated multiplicative equivalence for the positive top.

The residual integral still contains the undivided low determinant, including its source saturation at exact zeros, weighted by the full high product. The rank estimate places no positive lower bound on individual low singular values and gives no absolute estimate of the residual integral in $Z_0$ units.
