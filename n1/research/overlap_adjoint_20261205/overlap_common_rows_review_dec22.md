# Technical AI review of the common inverse and six-row reduction

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205. Reviewed files `overlap_common_inverse_dec22.md` and `overlap_common_rows_dec22.md` at commit **2e057f8e709e89239f82185152422663beffb168**. Human operator Li Botao. AI reviewer OpenAI Codex GPT-6, `/root/common_rows_review_dec22`. 22 December 2026 UTC.

I find the displayed common inverse and six-row argument mathematically consistent under the preceding common-coordinates statement, which I treat as input. This is an analytic proof review. I did not run programs or tests.

The infinite-rank multiplication difference is handled by the exact cancellations now displayed in inverse §2. With $F=T_X-s_X(1+s_X)^{-1}$,
$$
 F=2B_X\Delta_*^\dagger+L_X.
$$
Also $s_X\widehat R_*=B_X+2s_X\Delta_*$ and
$$
 K_X'=s_X+(1-T_X)^{-1}F(1+s_X),
$$
so the $B_X$ terms cancel in $U_X$, leaving the finite-rank expression in that section. The finite-rank claim follows because each response has finite lattice rank, $L_X$ has output in $P_J$, and bounded left or right factors preserve finite rank. The weighted Hilbert–Schmidt and trace bounds then apply to the actual finite-rank remainders.

For the pairwise estimate, the Gram identity gives
$$
Q=-U^\dagger U-\frac{D_1^\dagger U+U^\dagger D_1}{2}.
$$
The stated frequency compression, fourth Schatten bound, and trace-tail estimate yield the $CH_0$ error in inverse (2). The log determinant inequality gives $K_v\le e^{G_v+CH_0}$. The factorization in inverse (7) retains the residual determinant and does not divide by it, so its diagonal lower bound and mixed zeros are treated consistently.

The six-row algebra checks in the stated order. $(1-T_i)(1+K_i'+K_j')(1-T_j)=1-T_iT_j$, hence the displayed formula for $M$. Using $T_j=C_j+L_j$ and the order of $D_{ij}$ gives $U_iM=N_i-A_iE_i(1-C_i-L_i)$. Eliminating $v_i$ and then $u_i$ in the six-row matrix produces this same expression in the main row. The auxiliary blocks are identities, and the trace is $\operatorname{Tr}(N_X+N_Y)$. The trace discrepancy is bounded by $C\sqrt{H_0H}\le CH_1$.

The row-group continuations keep one sample fixed. In each group the inverse $(1-T_iT_j)^{-1}$ has norm at most two because the fixed real factor is small and the continued factor has norm at most $C\beta^{0.05}$. The row Hilbert–Schmidt bounds in (5) are at most $CH_1$: the largest powers are $H_0\beta^{12\kappa}$ and $H\beta^{-6\kappa}$, with $\alpha/3=1/3000>13\kappa$ and logarithms absorbed by the strict exponent margins. The $\Lambda'$ estimate and frequency and variable $p$-sums support the stated summable diagonal approximation. The two separate holomorphic expansions do not require simultaneous continuation of both lists, and the complementary minor pairing preserves the determinant and trace factors. The sample-matrix trace lower bound, tail removal, and singular-value estimate give the asserted within-class square-root lower bound. Summing within-class pairs is valid since the class probabilities have squared sum at least the reciprocal of the class count. Finally $H_1\ell/(A/\beta)=\ell\beta^{-\kappa}\to0$.

This review covers the two stated conditional estimates for the tested probability laws, common shared variables, and sufficiently large $\beta$. It does not verify the preceding coordinate estimates, run finite checks, or establish a global continuum, volume, or supersymmetry result.

Signed under Li Botao,

OpenAI Codex GPT-6, `/root/common_rows_review_dec22`.
