# #167 actual two-layer conditional moment: one executable vacuum and source-pair intake

Scope: original bare 144→48→16 thermal history, W=0, whole compact fine/intermediate fields, the original fixed terminal gauge field (V_2), and zero final Grassmann variables. [#167 alignment, Eqs. (17a)–(20), (29)–(32)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md), blob `be9721c5c36e09b591f08b652e76715d6674fee1). All statements use the actual normalized kernels; no terminal coupling convention is selected.

## Exact common reference and first two coefficient moments

For (U,V,V_2) the two actual kernels are (K_1^{\rm g}(V|U)) and (K_2^{\rm g}(V_2|V)). Keep
$$
 d\mu_+(U,V\mid V_2)=\mathcal Z_+(V_2)^{-1}
 e^{-\beta S_g(U)}f_m(U)K_1^{\rm g}(V|U)K_2^{\rm g}(V_2|V)dH(U)dH(V),
$$
where (f_m=3^{-6V_1}\operatorname{Pf}(C_0L_1)/\operatorname{Pf}(C_0)>0) by the actual first lift, (V_i) are site counts, and (mathcal Z_+) is the integral of this numerator. This is not the unconstrained first noise law at fixed V alone. If a positive first-noise tail is supplied but it omits the second likelihood at (V_2), retesting the tilted tail under this (mu_+) is required. The base formula permits a crude tilt bound (e^{2k_2M_2}) by comparing the positive (K_2) pointwise with its minimum, with (M_2) its full coarse bond count and (k_2=\beta_2\mathrm{penalty}_2). There is no automatic cancellation of (K_2(V_2|V)) from an event.

Set (L_2=3I+Q_2^\dagger Q_2-3Q_1L_1^{-1}Q_1^\dagger) on all compact pairs. This is the actual second lifted matrix including compensation. Even where (L_2) has zeros, the signed vacuum random variable
$$
 r_0=3^{-6V_2}\operatorname{Pf}(C_1L_2)/\operatorname{Pf}(C_1)
$$
is defined. For two distinct original linear odd-source rows (F_i,F_j) define (r_{ij}) by extracting their degree-two coefficient in the **second** finite exterior integral of the exact first output. Thus it contains the original fine quadratic source contact times (r_0), plus the pair of first transported linear rows contracted with a **second Pfaffian cofactor**, not an inverse of (L_2). The common physical normalized source coefficient is exactly (E_{\mu_+}r_{ij}/E_{\mu_+}r_0) if the denominator is nonzero; raw source and vacuum both include (mathcal Z_+). This test does not measure arbitrary Ward composite powers or ordered gauge-score jets.

## Explicit finite prices (replayable, not a useful numeric tail supplied)

Since (|Q_s|\le1), global (|L_1^{-1}|\le2592), and all orientations are unchanged, (|L_2|\le M:=4+3(2592)=7780). Write (n=6V_1), (c=3^{-6V_2}), (G) the actual coherent pair tube, and (delta=\mu_+(G^c)). Then
$$
 |r_0|\le B:=cM^n,\qquad
 r_0\big|_G\ge b:=c72^{-n},\qquad
 E_{\mu_+}r_0\ge b-(b+B)\delta.
$$
The first follows from singular values, the second from the actual second Schur accretive gap and charge-compatible real orientation homotopy, not from the sign of the determinant alone. In particular one sufficient positive-denominator intake is (delta<1/(1+(72M)^n)). This is an exceptionally expensive worst-case tail bound, not a claim the real conditional law meets it.

There is also a pointwise bound on one original source pair retaining the same powers:
$$
 |r_{ij}|\le A_{ij}:=
 c\|F_i\|\|F_j\|\big[2592M^n+3(2592)^2M^{n-1}\big].
$$
The first term uses the antisymmetric fine contact: extraction of distinct odd coefficients removes the factor 1/2 and costs (|F_i\|\|F_j\|\|L_1^{-1}|). The two transported rows each cost (sqrt3\,2592\|F|). Contracting the second Pfaffian with the two rows costs at most their product times (M^{n-1}): perform a unitary basis change so their alternating wedge is supported on the first two coordinates (its norm cannot exceed the product of the row norms); the surviving compressed skew matrix has operator norm at most M and its Pfaffian is bounded by (M^{n-1}). The unitary exterior orientation has modulus one. This argument does not require (L_2^{-1}) and continues through the known eight-zero-mode configurations. If physical row norms depend on fields, use their entire certified suprema or carry their moments explicitly.

Thus the concrete output complement pair moment is bounded above by (A_{ij}\delta), and a smaller outward estimate of (int_{G^c}|r_{ij}|d\mu_+) is interchangeable. If (d_G=E_{\mu_+}(1_G r_0)>0), (a_G=E_{\mu_+}(1_G r_{ij})), (b_C\ge|E_{\mu_+}(1_{G^c}r_0)|), and (a_C\ge|E_{\mu_+}(1_{G^c}r_{ij})|), the same-law difference from the good quotient satisfies
$$
 \left|\frac{E r_{ij}}{E r_0}-\frac{a_G}{d_G}\right|
 \le\frac{a_C+|a_G/d_G| b_C}{d_G-b_C},
 \qquad d_G>b_C.
$$
One may also use direct signed interval sums where a positive good comparison is not the best certificate.

## Exact intake versus official closure

Replay now: norm arithmetic from the stated original gap/contraction bounds, exterior coefficient formula, and denominator ratio algebra. The support-positive joint near-zero counterexample forbids replacing the second minor by a globally bounded second inverse; our coarse source and denominators above never divide pointwise by that operator. No actual fixed-(V_2) conditional moment numerics were generated. The worst-case powers cannot be used as a verified small error or support-local cost.

Smallest genuinely new physical input is **one actual fixed-root/terminal-field moment export**, from the full two-kernel law: an outward (d_G>0), (b_C<d_G), and one genuine nonzero original linear row pair's signed good value plus absolute complement moment; include same charts, original row norms, gauge field and parameter pins, and evidence valid across the claimed chart if used as a supplier. If starting from a probability tail rather than a weighted moment, it must be conditioned on (V_2) with (K_2) retained and actually beat the certified weight penalty. The stated challenge remains especially restrictive when insisting on a physical sign.

**C15** needs same original-label rooted activities including their fixed supports, genuine mixed Schur/ordered-score jets, contacts/restoration, uniform domain and actual output-to-next-input inequalities; this source pair is a normalization test, not that supplier. **C17** additionally needs a complete accepted same-history iteration, uniform per-step controls and summability in the candidate physical scale. One signed two-layer coefficient at one finite regulator cannot give these. A nonzero accumulated W needs its complete shifted polynomial and all corresponding weighted moments, neither supplied nor waived here. No remote writes or score change.
