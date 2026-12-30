# Independent sign and derivative check of the corrected rows

Issue #1655, human operator Renko6626. OpenAI Codex `/root/gf2` supplied this same-model AI mathematical check. It uses the [pinned #907 source, lines 93–104 and 176–220](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L176-L220), [thermal rows §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_thermal_rows_series_dec23.md#L17-L57) and the local `actual_pf_client` at `e3e62d0e2ee696eaca6c353433b8f178c23ff52a`. The proof here uses translation of the odd variables, independently of an implementation by row recursion.

## An identity at singular matrices

Fix the links. Keep one Majorana field in increasing site, spin, color order on the equal even four-torus with four AP seams. Put $2n=12N^4$, $D=(1+\Gamma\operatorname{sign}H_W)/2$, $D_m=D+m(1-D)$, $A_m=CD_m$ and $C=\mathrm{spinJ}^{-1}\Gamma$ in the real color frame. We use $A_m^T=-A_m$ and $C^T=-C$. Transport the charge form by congruence and all rows by the same coordinate change when using the port basis. Let $V_e,V_o$ stack the prescribed covectors, including their physical profile weights. Write
$$
 F=a^{-1/2}V_e,\quad O=a^{1/2}V_o,\quad X=FC^{-1},\quad
 E=XA_m=FD_m,\quad H=XE^T=-XA_mX^T=FD_m C^{-1}F^T,
 \quad M=XO^T=V_e C^{-1} V_o^T.
$$
All transposes are bilinear. Put odd sources on the left, equations $\xi$ first and ordinary sources $\eta$ second. With $[\lambda_{\rm top}]$ extracting the increasing full word, the corrected polynomial is
$$
 \mathcal Z_m=[\lambda_{\rm top}]
 \exp\!\left(\tfrac12\lambda^T A_m\lambda+\xi^T E\lambda+
 \eta^T O\lambda-\tfrac12\xi^T H\xi\right).
$$
Set $\lambda'=\lambda+X^T\xi$. The quadratic in $\lambda'$ produces the original quadratic, the equation term, and exactly the **negative** contact because $XA_mX^T=-H$. The remaining term is $\eta^T O\lambda'+\xi^T M\eta$, with a plus from interchanging odd variables. Translation leaves the top coefficient unchanged since replacing any field by a source lowers field degree. Therefore
$$
 \mathcal Z_m=e^{\xi^T M\eta}\mathcal Z_{{\rm ord},m}.
$$
This proves (16) by a finite polynomial substitution, valid even over the dual numbers. Only the fixed charge was inverted.

## Every ordered coefficient

Renumber a selected sublist in its inherited order, with $k$ equations and $l$ ordinary rows. For $J=\{j_1<\cdots<j_k\}\subseteq\{1,\ldots,l\}$ let $R_m(J^c)$ be the ordinary **source** coefficient on the complement. Then the corrected source coefficient is
$$
 B_m(k,l)=\sum_{|J|=k}
 (-1)^{\binom k2+\sum_s(j_s-s)}\det M_{:,J}\ R_m(J^c).
$$
Moving the interleaved ordinary sources past the equation sources costs $\binom k2$ exchanges. Reordering the selected ordinary labels gives the determinant and merging them with the remainder costs $\sum_s(j_s-s)$ more exchanges. Equivalently, for $k>0$ pairing equation one with ordinary $j$ has sign $(-1)^{k+j-2}$, with indices starting at one. Equation surplus and odd total degree give zero. Field order multiplies the whole answer by $(-1)^{\binom{k+l}2}$, agreeing with `Actual1655.source_conversion`. Thus at balance the source is $(-1)^{\binom k2}\det M\,p_m$ and field order gives $(-1)^{\binom k2}\det(-M)\,p_m$, with $p_m=\operatorname{Pf}A_m$.

At surplus $l-k=2r$, apply the earlier `Physical.adjoint_client` with `left=true` to **only** the remaining rows and $d=n-r$. Its fixed-row polynomial is $R_m=\sum_{j=0}^d L_j m^j(1-m)^{d-j}$. If $r>n$ the remainder vanishes. There is no such dimension test on $k+l$ after including contacts. At $m=0$ every surviving remainder supplies all $q=\dim\ker D$ kernel coordinates. This follows in a basis adapted to the kernel since the quadratic supplies none. Equivalently the [paired expansion (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_clover_bands_dec23.md#L38-L77) has sign and scale $(-a)^r$ and requires all zero pairs among its selected columns. With $q=2$ the ordinary two-row source block at zero is $+([m]p_m)\,O P_0 C^{-1}O^T$, using the orthogonal kernel projector $P_0$ as in [#907 (18)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L250-L304). Field order reverses that sign.

## Matching the reversed equation stack

In `Contacts.lean`, `stack` takes the last equation first. Write $u$ for creation and $a_x$ for contraction. The field gate $u(E_i)-a_{X_i}$ anticommutes past another contraction up to $X_k E_i^T$. Top extraction kills the final outer contraction. Expanding the last gate by `subtract_contacts`, the term pairing that equation $k$ to earlier $i$ has scalar
$$
 -(-1)^{k-i-1}X_k E_i^T=(-1)^{k-i-1}H_{ik}.
$$
In the correction exponential the same term has source scalar $-H_{ik}(-1)^{i+k-3}$ by merging the two removed labels back into the list. Switching between degrees $b$ and $b-2$ in field order changes the sign once, giving the same scalar. The term leaving the last equation unpaired prepends its raw row to the fields. Induction therefore identifies this stack with the actual exponential subtraction, including all partial pairings. When acting on the ordinary rows, the innermost gate anticommutes through them with scalar $-M_{kj}$ and kills the vacuum wave by `Actual1655.annihilate`. Pairing the **last** equation to ordinary $j$ thus uses $-(-1)^{j-1}$ in field order. This accounts for `pair es.reverse os` and the single final sign in `identity16`.

## The moving derivative

For a first variation, differentiate **all** entries before specialization. For the raw left-source coefficient $R_A(T)$ with an arbitrary ordered row stack $T$ this gives
$$
 \dot R_A(T)=\sum_i R_A(T_{i\gets\dot T_i})
 -\sum_{u<v}\dot A_{uv} R_A(T,e_u^T,e_v^T).
$$
Here $e_u^T$ denotes a coordinate covector. The quadratic derivative inserts two fields with a plus in field order. The displayed minus follows since $\binom{b+2}2-\binom b2=2b+1$ for $b$ original rows. For the raw polynomial $\mathcal R$ take $T=(E,O)$, including $\dot E=\dot X A+X\dot A$. Then
$$
 \dot{\mathcal Z}=e^{-\xi^T H\xi/2}
 (\dot{\mathcal R}-\tfrac12\xi^T\dot H\xi\,\mathcal R)
 =e^{\xi^T M\eta}
 (\dot{\mathcal Z}_{\rm ord}+\xi^T\dot M\eta\,\mathcal Z_{\rm ord}),
$$
where $\dot H=\dot X E^T+X\dot E^T$, $\dot M=\dot X O^T+X\dot O^T$. For the D11 mass derivative at fixed links and profiles, $\dot A=C(1-D)$, $\dot E=F(1-D)$, $\dot H=F(1-D)C^{-1}F^T$ and $\dot M=0$. Consequently $[m]B_m$ uses precisely the same signed minors with each $R_m$ replaced by $L_1-dL_0$, taking $L_1=0$ if $d=0$. A quadratic derivative can supply at most two missing kernel coordinates. Thus the derivative still vanishes when $2r+2<q$.

A sign check uses the algebraic two-slot fixture $C=J$ skew, $J_{12}=1=-J_{21}$, $D=0$. With $F=e_1^T,O=e_2^T$, the balanced source is $-m$. Freezing $E$ at zero loses its derivative. With $F=O=1_2$, the raw four-row insertion vanishes, but the correction contributes $m$ times the ordinary pair $-1$. Freezing $H$ at zero again loses the derivative. This fixture makes no gauge-realization claim.

These formulas commute with integration of the fixed-mass coefficients against the original $\prod_p W_\beta((-1)^{B_p}U_p)$ times product Haar for the prescribed integrable rows. In odd parity the balanced constant vanishes. Any first-coefficient ratio uses the integrated $[m]Z_{B,m}$ only when nonzero. Saturated constant numerators remain separate. This proof supplies no differentiability of arbitrary gauge-dependent tag choices at rank loss and no spectral projection or relative-norm estimate such as #907 (20)–(21).
