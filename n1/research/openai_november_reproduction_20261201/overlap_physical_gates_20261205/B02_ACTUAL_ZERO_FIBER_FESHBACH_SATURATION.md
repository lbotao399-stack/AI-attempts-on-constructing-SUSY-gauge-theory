# B02: split null saturation from the deep dressed contact on the true zero fibers

Use the actual original AP overlap \(D\), same gauge field, and scalar positive patch anchor \(W=J^2\) from the cut Gram comparison. The literal selected source projection \(P\) has a fixed chirality and the same quaternionic compatibility as before. Let \(K=\ker D\) and \(H_1=K^\perp\). Normal overlap makes both spaces reducing; \(\Gamma\) and the antiunitary structure preserve them. Write \(\dim_\mathbb C K=2k\), \(D_1=D|_{H_1}\), with \(D_1\) invertible. Use \(\det_{\mathbb H}\) below only for positive compatible matrices, meaning the nonnegative square root of their complex determinant.

## Exact zero-fiber partition, with no quotient by a zero Pfaffian

For any strictly positive compatible contact \(C\) let \(C_{ij}\) denote its two-by-two operator blocks relative to \(K\oplus H_1\), and \(S_C=C_{11}-C_{10}C_{00}^{-1}C_{01}\). Schur complement gives \(0\preceq S_C\preceq C_{11}\), and
\[
 \operatorname{Pf}(\mathcal C[D+C])=
 \det_{\mathbb H}(C_{00})\,p_1(D_1+S_C),
 \qquad p_1(A)=|\det_{\mathbb C}A|^{1/2}.
\]
Here \(\mathcal C\) is the original charge-conjugation matrix in the fixed positive orientation. The skew-compatible homotopy \((1-s)D+sI+C\) is strictly accretive throughout and connects to the positive-contact orientation at \(I+C\). Thus no sign changes along the homotopy. Complex determinants verify the resulting nonnegative Pfaffian, not a replacement absolute-value weight for a signed operator. It works also for \(C=W+tP\), \(t\ge0\), since \(W\) is strictly positive on every finite torus. The uniform \(\operatorname{Tr}S_C\le\operatorname{Tr}C\) and the GW identity \(\Re D_1^{-1}=I\) permit the same hard/deep factorization on \(H_1\), with
\[
 p_1(D_1+S_C)
 \le p_1(D_1)\,\exp\!\big[\,\operatorname{Tr}C/(2\epsilon)\,\big]\,
 \det\!\left(1+|S_C^{1/2}D_1^{-1}
            {\bf1}_{|D_1|<\epsilon} S_C^{1/2}|\right)^{1/2}.
\]
The exponential is \(N^{o(1)}\) at \(\epsilon\asymp\beta^{-1/8}\) whenever \(\operatorname{Tr}C\) is cutoff-uniform (the fixed patch and actual fixed-rank source). This is an estimate on **raw positive Haar numerators**, with the reduced \(p_1\), not an expectation under the full massless vacuum. In particular it does not discard the exact-zero sector. The null factor is bounded by \(\left(\operatorname{Tr}_K C_{00}/(2k)\right)^k\) if \(k>0\).

## Original quartic coefficient, separated by the number of saturated null pairs

Now set \(C=W\), \(A_W=D+W\), and define the actual compressed row \(T=P A_W^{-1}P\) on the original selected source space. Let \(U=P|_K\) and
\[
 V=P|_{H_1}-U W_{00}^{-1} W_{01}.
\]
Block inversion at the same field is exact:
\[
 T=X+Y,\qquad X=U W_{00}^{-1}U^\dagger,\qquad
 Y=V(D_1+S_W)^{-1}V^\dagger .
\]
The block contacts commute with chirality, so \(V^\dagger\) maps the chosen chirality into that chirality of \(H_1\); therefore \(Y\) is Hermitian by \(\Gamma\)-Hermiticity and positive by inverse accretivity. Both terms are quaternionic PSD. This does not assert norm localization for the actual dressed row \(V\).

The exact raw coefficient equals
\[
 [t^2]\operatorname{Pf}(\mathcal C[D+W+tP])
 =\det_{\mathbb H}(W_{00}) p_1(D_1+S_W)
 \big[e_2(X)+\operatorname{tr}_{\mathbb H}X\operatorname{tr}_{\mathbb H}Y
       -\operatorname{tr}_{\mathbb H}(XY)+e_2(Y)\big].
\]
Here traces are half the corresponding complex traces, and \(e_r\) counts eigenvalues per quaternionic pair. The mixed term is nonnegative: on an eigenbasis of \(X\), it is the sum \(x_iY_{jj}\) over distinct quaternionic lines. Thus no cancellation between the zero-, one-, and two-null-pair contributions is hidden by this decomposition. The mixed term is at most \(\operatorname{tr}_{\mathbb H}X\,\operatorname{tr}_{\mathbb H}Y\).

For \(r=0,1,2\) and \(0\le r\le k\), min-max applied to \(W_{00}^{-1/2}U^\dagger U W_{00}^{-1/2}\) gives
\[
 \det_{\mathbb H}(W_{00})\,e_r(X)
 \le e_{k-r}(W_{00})\,\|P|_K\|^{2r}.
\]
Indeed the nonzero spectrum equals that of \(X\); the comparison eigenvalues are those of \(\|U\|^2 W_{00}^{-1}\), and multiplication by the product of the \(k\) eigenvalues of \(W_{00}\) interchanges inverse degree \(r\) with ordinary degree \(k-r\). When \(r>k\) the term vanishes. At exactly four complex zero modes, \(k=2\), the two-null-pair coefficient is particularly sharp:
\[
 \det_{\mathbb H}(W_{00})\,e_2(X)=\det_{\mathbb H}(U^\dagger U)
 \le \left({\operatorname{Tr}_{\mathbb C}(P\,P_K)\over 4}\right)^2 .
\]
The equality is just the complex determinant identity on the full kernel, taken to its nonnegative half-root. Thus the leading saturated factor is exactly the unanchored original source Gram; a small geometric anchor cannot suppress it by itself. When the source misses the kernel, these exact terms vanish, rather than acquiring an artificial contact mass signal.

**Remaining estimate.** This separates three positive source budgets in the original raw zero-fiber integral. The null-saturated term needs actual kernel visibility in the reduced-Pf law; the other two need the actual dressed-row deep bound. A vacuum-only Weyl estimate cannot see a positive-bare-measure exact-zero component and does not bound these quantities. No B02 closure or score credit.

A useful independent comparison is available on the same fields to the canonical physical mass \(D_m=mI+(1-m)D\), \(0<m<1\). Normality and the GW circle give \(|D_m|^2=m^2I+(1-m^2)|D|^2\succeq|D|^2\). Exactly \(2k\) original null dimensions contribute \(m^k\) to the Pfaffian magnitude. Consequently \(p_1(D_1)\le m^{-k}p_m\) pointwise with **no bulk determinant penalty**. For the exactly four-null, two-saturated term, its unshifted raw Haar integral over a set \(\mathcal E\) is therefore bounded by
\[
 m^{-2}\,{Z_m\over Z_0}\,N^{o(1)}\,
 \mathbb E_{\nu_m}\!\left[
 {\bf1}_{\mathcal E\cap\{\dim K=4\}}
 \left(\tfrac14\operatorname{Tr}_{\mathbb C}P P_K\right)^2
 \det\!\left(1+|S_W^{1/2}D_1^{-1}
 {\bf1}_{|D_1|<\epsilon}S_W^{1/2}|\right)^{1/2}\right].
\]
The original normalization is still \(Z_0\). The ratio \(Z_m/Z_0\) and the displayed same-history marked expectation cannot be dropped; there is no estimate asserted that the massive law describes the massless vacuum. This inequality only concerns \(k=2\), with the other terms still priced by their exact decomposition above.

The algebra replay used 67,500 exact integer identities and inequalities for the full two-null saturation, mixed coefficient and inverse-elementary comparison. No sampling assumption underlies the algebra.
