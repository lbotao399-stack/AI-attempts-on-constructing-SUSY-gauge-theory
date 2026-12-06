# Collective staple-orbit transport retains the actual Wilson and literal raw AP normalization

Fix the original massive AP overlap, actual C14 terminal, ordered separated odd source and positive top \(q\). Write \(n=qR\) for its literal raw coefficient, \(W\) for the original Wilson/collar, \(Z_{\rm top}=\int Wq\), \(Z_{\rm abs}=\int W|n|\), and \(I=\int Wn\). No factor of \(q\) or normalized signed cancellation is discarded. The new input is an exact collective directional Haar proposal and its raw contact transport estimate, not a signed lower for ambient X3.

## Gauge-covariant simultaneous local rotations, with exact Wilson weight

Select a set \(S\) of native links no two of which share a plaquette; choose labels independently of the links to be varied (e.g. uniformly translate a fixed sparse geometry). For a pivot \(e=(x,y)\), its pure Wilson staple sum is a quaternion \(a_e=s_e A_e\), \(s_e\ge0,\ A_e\in SU(2)\) if \(s_e>0\), formed from the six oriented staples of its actual frozen exterior. They are unaffected by any other pivot. Write \(g_e=A_e^{-1}U_e\). Its affected deficit sum is exactly \(E_e=6-s_e{\rm Re}\,g_e\). At each active pivot replace
\[
 U_e\ \longmapsto\ A_e\,h_e g_e h_e^{-1}
\]
with independent conjugation-invariant increment laws \(h_e\stackrel d=h_e^{-1}\) (for derivative estimates write \(h_e=\exp(Y_e)\), \(\|Y_e\|\le r_e\)). If \(E_e>d\), freeze the pivot. The active indicator is invariant under its own orbit and all other moves; for \(d<1\), an active pivot has \(s_e\ge6-d\) and \(\|g_e-I\|\le C\sqrt{E_e}\). Each orbit preserves \(E_e\) exactly. All individual affected deficits are nonnegative and therefore at most \(d\) throughout the orbit, ensuring the original hard collar, or the actual smooth factor on a prescribed fixed inner plateau, is unchanged there. All other faces remain unchanged. If a non-plateau smooth collar is prescribed, its relative change has to be retained; exact invariance below is only on the stated hard or actual plateau case.

Conditionally on the frozen exterior the Haar law in each pivot variable is preserved (left translation and conjugation), as is its Wilson factor. Each elementary operator \(K_e\) is a reversible Markov operator for \(W\,d{\rm Haar}\), not for \(W|n|\) unless run with its Metropolis acceptance. The \(K_e\) commute as they do not alter each other's staples/activation. For gauge covariance, \(A_e\) transforms endpoint-to-endpoint and \(g_e\) by conjugation in the far-end frame; isotropic \(h_e\) absorbs this conjugation. Sampling all orientations therefore gives one actual symmetric Haar proposal \(K=\prod_e K_e\) with \(W(U')=W(U)\) exactly. It is not a replacing comparison ensemble.

## Collective actual raw contact, first order and centered second order

For the single active rotation \(U_e(s)=A_e e^{sY_e}g_e e^{-sY_e}\), its first and second derivatives are \(O(r_e\sqrt{E_e})\) and \(O(r_e^2\sqrt{E_e})\) because the commutators with identity vanish. The first/second gapped donor derivatives have the same bounds in a fixed exponentially localized trace-norm attachment (the second resolvent also carries the square of the first hop derivative); the true terminal derivatives add their finite-rank path attachments. Keep exact source paths; for labels whose literal rows are fixed use [the ordered raw four/six-pin first-contact theorem](X3_RAW_PAIRED_FIRST_CONTACT_TRANSPORT.md). With their fixed norm product \(a=\|u\|\|v\|\), write \(D_{\sigma}=q_{\sigma}-q\) for the genuine positive augmented contact on the traveled field. Then along each pivot ray
\[
 |\dot n|\le C r_e\,a\,\sigma^{-2}\sqrt{E_e}\,D_\sigma,
 \qquad
 |\ddot n|\le C r_e^2\,a
   (\sigma^{-2}\sqrt{E_e}+\sigma^{-3}E_e)\,D_\sigma .
\]
The \(\sqrt{E_e}\) in the second derivative comes from the actual angular acceleration; it must not be replaced by \(E_e\). The \(E_e\) term is the product of two first derivatives. Include actual differentiated literal row contacts on any label that can move them.

Define \(B_1\) as the sum of the integrals of the first upper bounds over the actual \(W\,d{\rm Haar}\), increments and unit pivot time, with the field and attachments carried along each genuine ray. Equivalently pull each ray back by its exact Haar/W-preserving rotation. For realized collective pairs,
\[
 \int W(U)|n(U')-n(U)|\,d{\rm Haar}(U)K(U,dU')\le B_1 .
\]
Telescope in pivot order; intermediate moves preserve **actual** \(W\,d{\rm Haar}\), so each summand reduces to the one-pivot integral with unchanged local geometry. This avoids any \(e^{C|S|}\) traveling likelihood. No product-law assumption on the literal source is used.

For the conditionally *averaged* signed raw reader use independent symmetric increments and the exact operator identity \(\prod K_e-I=\sum_e K_{<e}(K_e-I)\). Positivity and stationarity of each \(K_{<e}\) give
\[
 \int W|K n-n|\,d{\rm Haar}\le B_2 ,
\]
where \(B_2\) integrates the displayed second-derivative upper bounds with the actual central-difference kernel \(1-s\) (and the two \(\pm\) rays). This is a sum of single-pivot accelerations, with no mixed second derivatives of the fully interacting determinant/source. It is not a claim that individual Metropolis rejection is second order. The radial \(E_e\) factors are preserved exactly along each active move and can be kept in the real contact moment; they are not replaced by absolute-ensemble expectations inside that moment.

## Accepted pairs and the original signed normalization

For the true absolute-mark target, the actual Metropolis acceptance for this \(W\)-invariant proposal is \(\min(1,|n'|/|n|)\). Detailed balance gives exact normalized rejection
\[
 \frac{1}{2Z_{\rm abs}}\int W\,\big||n'|-|n|\big|\,d{\rm Haar}\,K
 \le \frac{B_1}{2Z_{\rm abs}}.
\]
The accepted phase-flip probability over both directions is also at most \(B_1/(2Z_{\rm abs})\), because on a crossing \(\min(|n'|,|n|)\le |n'-n|/2\). These are actual source-weighted probabilities, not pure-gauge conductance.

For a genuine top acceptance use the unnormalized symmetric accepted weight \(W\min(q,q')d{\rm Haar}\,K\). Put
\[
 P_{\rm top}=\int W|n(U)|[1-\min(1,q'/q)]\,d{\rm Haar}\,K .
\]
The literal propagated contact satisfies the finite pointwise inequality
\[
 \min(q,q')|R'-R|
 \le |n'-n|+|n_{\rm hi}|(1-q_{\rm lo}/q_{\rm hi}),
\]
where the high label denotes the larger top Pfaffian, not the larger raw source. If \(q\le q'\), this is the triangle inequality for \(|qR'-n|=|n'-n-(1-q/q')n'|\); interchange labels otherwise. Integrated over the genuine symmetric proposal, the second term costs exactly \(2P_{\rm top}\), keeping the literal mixed Pf contact. Thus replacing the old reader by the true propagated reader on the accepted pair, and omitting rejected starts, incurs additive error at most \((B_1+3P_{\rm top})/Z_{\rm top}\) in the original signed physical expectation \(I/Z_{\rm top}\). A further proposed comparator on the partner field requires its actual extra accepted mixed difference; it is not absorbed into this algebra. If the claim is relative to the signed result, the denominator is \(|I|\), not \(Z_{\rm abs}\) or \(Z_{\rm top}\). Neither \(B_1\) at that scale nor \(P_{\rm top}\) is here certified small. The formula retains the actual Pf and source normalizers instead of asserting a favorable sign.

A finite exact control: choose rational unit quaternions \(A=(3,4,0,0)/5\), \(g=(999999,2000,0,0)/1000001\) and \(h=(0,0,1,0)\). Then \(hgh^{-1}=(999999,-2000,0,0)/1000001\), and the staple scalar before and after is exactly \(24999975/25000025\) even though the link changes. A four-state symmetric angular toy with true raw values \(2,-1,4,-3\) and uniform proposal has accepted raw absolute rejection \(10/40\), directed phase flow \(7/40\), and signed imbalance \(2/10\), by exact min-weight arithmetic; this only checks normalization and does not replace the native source. No ambient imbalance, mixing conclusion, or score follows.
### Direct signed-physical normalization under the actual absolute acceptance

One can avoid the separate top-Pf transport term if the propagated comparison is a **phase** reader. Let \(dA_{\rm abs}=W\min(|n|,|n'|)\,d{\rm Haar}\,K\) be the unnormalized true accepted pair measure. Symmetry gives
\[
 I=\int\operatorname{sgn}(n(U'))\,dA_{\rm abs}
      +(\text{signed rejected starting mass}),
 \qquad |\text{remainder}|\le B_1/2 .
\]
Divide by \(Z_{\rm top}\) to put this directly in the original physical signed expectation \(I/Z_{\rm top}\), or divide the error by \(|I|\) for relative control. To use a proposed directional classifier \(\chi(U')\) instead of the actual literal sign, add the exact mixed term \(\int|\operatorname{sgn}(n(U'))-\chi(U')|\,dA_{\rm abs}/Z_{\rm top}\). This identity never substitutes a pure-gauge or top conditional law for the accepted absolute source. It does not assert that a useful classifier or a small true contact budget exists.
## Actual smooth non-plateau collar: exact defect or collar-corrected rotor

Write \(W=W_{\mathrm W}C\), with the genuine pure Wilson factor and actual smooth collar product \(C\). The uncorrected staple rotation still preserves Haar and \(W_{\mathrm W}\), but it need not preserve \(C\). Do not assume any plateau from positive type or normalization. For its symmetric proposal the actual absolute-mark rejection is exactly
\[
 \frac{1}{2Z_{\rm abs}}\int W_{\mathrm W}
       \big|C'|n'|-C|n|\big|\,d{\rm Haar}\,K .
\]
The integrand is bounded by \(\min(C,C')\,|n'-n|+|C'-C|\,|n_{\rm hiC}|\), where the larger-side label refers to \(C\), not to the sign or size of the source. Pair symmetry turns the second term into twice the exact one-sided, literal absolute-source collar loss \(\int W|n|\,[1-\min(1,C'/C)]\,d{\rm Haar}\,K\). This exact decomposition remains valid for general nonnegative collar factors (interpret zeros in raw units). Centered telescope for uncorrected moves preserves only \(W_{\mathrm W}\), not the canonical smooth \(W\).

Alternatively, take the **collar-only corrected** elementary rotor \(K_e^C\): after proposing \(U'\) by the native symmetric staple kernel at that pivot, accept with \(a_C(U,U')=\min(1,C'/C)\), retaining the rest at \(U\). This kernel is exactly reversible for the full original \(W\,d{\rm Haar}\). For a per-face collar product and disjoint active stars the elementary corrected operators commute, because the moving collar factors depend only on their own pivot and frozen staples/links. Thus the collective product \(K^C\) is \(W\)-reversible. More generally an equally weighted composition and its reverse order is reversible if a nonlocal collar prevents commutation. A final Metropolis correction by \(\min(1,|n'|/|n|)\) then gives the exact original absolute-mark chain. All accepted raw/sign and top formulas above apply with \(K^C\). This is an actual nested correction, not replacing the collar by a constant on the proposal.

There is also a quantitative local variant on a fixed positive smooth interior of the actual per-face factors. On the active orbit, \(E_e\) is constant and each touched \(D_p\le E_e\). Since the differentiated \(SU(2)\) plaquette generator is traceless, its real trace derivative picks up \(P-I\), so \(|\dot D_p|\le C r_e\sqrt{E_eD_p}\le C r_e E_e\). Bounded local log derivatives give \(|\log(C(U_s)/C(U))|\le C r_e E_e\) and \(1-a_C\le C r_e E_e\). When every affected face has the same smooth positive class factor \(c(D)\), with bounded second derivative of \(g(D)=\log c(D)\), the exact conservation \(\sum_{p\sim e}\dot D_p=0\) cancels \(g'(0)\): \(\sum_p g'(D_p)\dot D_p=\sum_p[g'(D_p)-g'(0)]\dot D_p\). In this case both bounds improve to \(C r_e E_e^2\). If the actual smooth product has different factors with unequal first slopes, use the generic bound. If the uniformly selected active-pivot mean satisfies \(\mathbb E_{\rm abs} E_e=O(\beta^{-1})\) under the **original absolute law**, the expected collar-only rejection per pivot is \(O(r_e/\beta)\) generically, or \(O(r_e d/\beta)\) with the common second-derivative cancellation, since active \(E_e\le d\). These are actual initial-law statements, not unweighted stationary probabilities for a new law.

The corrected collective estimate remains first order for realized raw changes and second order for centered **averaging**, with explicit extra collar contact. For a single pivot,
\[
 (K_e^C-I)n=(K_e-I)n-K_e[(1-a_C)(n'-n)] .
\]
Along its uncorrected arc the true Wilson weight is invariant and the single collar ratio above costs at most \(\exp(Cr_e E_e)\). Thus the old uncorrected centered term can be integrated against the **actual** \(W\) by including this bounded one-arc ratio. In the new term, multiply the exact collar loss bound \(O(r_e E_e)\) by the raw first-contact difference \(O(r_e\sqrt{E_e})\) integrated over its true ray; this adds a genuine second-order \(C r_e^2 E_e^{3/2}\sigma^{-2}aD_\sigma\) moment to the centered estimate (or \(E_e^{5/2}\) with common log-slope cancellation). The realized first-order estimate only decreases under collar rejection apart from the same one-arc comparison. Previous corrected pivots preserve the full \(W\) exactly, so these single-arc ratio bounds do not multiply across the collective telescope. Without a verified positive interior log-derivative bound, keep the exact larger-side collar defect above rather than claiming a smallness or a second-order canonical telescope.