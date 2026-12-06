# X3 original marked BV pressure from signed high derivatives

## Exact Haar interpolation
Let \(F=Wn\) be the signed original raw full-source density, extended by zero through the collar boundary, and \(Z_{\rm abs}=\|F\|_1>0\). Let \(D=D_{\ell,a}\) be any one of the actual Haar directions selected at the literal endpoint. Use a unit normalization with its one-parameter subgroup of period \(2\pi\) (a fixed rescaling otherwise). Suppose \(D^kF\in L^1\), integer \(k\ge2\), with all derivatives meant on the full actual finite Haar space. Then for every \(M\ge1\),
\[
 \frac{\|D|F|\|_1}{Z_{\rm abs}}
 \le C M+C k^2 M^{1-k}\frac{\|D^k F\|_1}{Z_{\rm abs}}.
 \tag{1}
\]
Constants are absolute, independent of dimension, volume, source signs, beta and \(k\). In particular a fixed \(k\) gives \(C[1+(k^2\|D^kF\|_1/Z_{\rm abs})^{1/k}]\) by optimizing. The interpolation is applied to **signed \(F\)** before taking the modulus. Thus neither nodal derivatives of \(|n|\) at higher order, inverse powers of \(|n|\), nor differentiating the diagnostic Pfaffian in place of the physical mark is needed. Modulus contraction in \(W^{1,1}\) gives \(\|D|F|\|_1\le\|DF\|_1\); distributional version follows by circle smoothing.

Proof. Haar-preserving translations \(R_t\) along this link realize any circle convolution kernel \(K\) with \(L^1\) norm at most \(\|K\|_{L^1(\mathbb T)}\) by Fubini. Choose a fixed even \(C^2\) cutoff \(\chi=1\) on \([-1,1]\) and \(0\) outside \([-2,2]\). For any \(C^2\) compactly supported multiplier \(b\) with support in a fixed interval, the kernel of \(b(n/L)\), \(L\ge1\), has norm \(\lesssim\|b\|_\infty+\|b''\|_\infty\). Indeed \(\sum |b(n/L)|=O(L\|b\|_\infty)\); twice discrete summation by parts and the second-difference integral give \(\sum|\Delta^2 b(n/L)|\lesssim L^{-1}\|b''\|_\infty\). Thus the kernel is bounded pointwise by the minimum of these two bounds with a factor \(|1-e^{it}|^{-2}\) in the second; integrate split at \(1/L\). The low derivative multiplier \(in\,\chi(n/M)\) gives norm \(CM\). For the high derivative apply \(D^k\) first, using the symbol \((in)^{1-k}(1-\chi(n/M))\), with zero value at \(n=0\). Decompose it into dyadic blocks \(L=2^jM\); each equals \(L^{1-k} b_k(n/L)\), where \(b_k(t)=(it)^{1-k}[\chi(t/2)-\chi(t)]\). Support \(1\le|t|\le4\) gives \(\|b_k\|_\infty+\|b_k''\|_\infty\le C k^2\) (no exponential loss). Sum the geometric series to obtain (1); the resulting operator identity follows by equality of every circle Fourier coefficient, or first on trigonometric-polynomial orbit smoothings and then in \(L^1\). There is no use of a gauge-field quotient or an alternative measure.

## Quantitative all-order supplier and direct insertion into Haar jitter
If a true full-density derivative supplier satisfies \(\|D^kF\|_1\le A\,\Lambda^k(k!)^s\) for \(k\ge2\), \(s\ge1\), \(\Lambda\ge1\), take \(k=\max(2,\lceil\log_2(1+A/Z_{\rm abs})\rceil)\) and \(M=4\Lambda k^s\). Then \(k^2 4^{-k}A/Z_{\rm abs}=O(1)\). Consequently
\[
 J_i\le C\sum_{\ell,a\ {\rm at}\ i}\Lambda_{\ell a}\bigl[1+\log_+(A_{\ell a}/Z_{\rm abs})\bigr]^s.
 \tag{2}
\]
For a common supplier this gives one-frame bound \(C[a\,(\Lambda[1+\log_+(A/Z_{\rm abs})]^s)^4]^{1/5}\) (capped by 1, with fixed jitter radius constants included). Use the two such directional budgets in the prior two-frame formula. This exchanges the potentially large raw-to-absolute ratio for a logarithmic power when the supplier is genuinely all-orders. The finite-\(k\) bound is unconditional under the stated derivative regularity; do not infer Gevrey bounds from mere smoothness.

A native sufficient supplier uses the exact germs from the true terminal/Riesz contour: on a circle disk of radius \(\eta\) around each real point in the closed collar support, verify a positive envelope \(E(U)\ge\sup_{|z|\le\eta}|n(R_zU)|\), such as the genuine source-saturated \(q_\sigma B_{\rm src}\) with all terminal/row contacts. Existence of the donor gap alone is not this source-envelope verification. On admitted real configurations all unaffected collar factors are unchanged under this direction. Set \(\chi_\ell\) equal to the product of the affected actual collar factors, not a replacement cutoff. If its actual derivatives satisfy \(\sup|D^a\chi_\ell|\le C_\chi \Lambda_\chi^a(a!)^s\), then one may take
\[
 A=C\int_{\mathrm{supp}(W)} e^{-\beta S}\prod_{p\ {\rm unaffected}}\chi_p\ E(U)\,dU,\qquad
 \Lambda=C\max(\Lambda_\chi,\eta^{-1},1+\beta,1).
\]
The envelope may absorb a fixed constant relating the actual analytic chart and the circle parameter. On a disk of radius \(c/(1+\beta)\), bounded touched plaquette count and bounded Wilson first complex derivative give \(|e^{-\beta S(z)}|\le C e^{-\beta S(U)}\), with all unaffected plaquettes exact. Cauchy gives factorial derivative bounds for this Wilson term and the analytic mark. Leibniz with the actual smooth collar then gives the supplier: the multinomial times \((a!b!c!)^s\) is \(\le(k!)^s\), and the number of triples can be absorbed in \(C^k\). Derivatives vanish off the support; across a smooth collar zero edge the zero extension has no surface term when the analytic germ is available through the edge. The auxiliary \(A\) may omit affected collar factors, **only as an upper envelope over the original support**, and never replaces any denominator. For a merely smooth actual collar, use the same finite-order argument with its measured finite derivative constants and no claimed Gevrey exponent. No integrability across excluded configurations is required.

The remaining nonperturbative input is the actual envelope size or high derivative pressure at the required physical threshold and the native signed lower bound. Neither (1) nor (2) credits X3. Exact replay (130,580 checks) covers the dyadic partition, support and multiplier inequalities, plus factorial Leibniz bookkeeping; it does not evaluate the physical marked integrals.


## Refined thermal derivative scale via the integrated complex orbit

When the true raw mark admits a verified source-saturated continuation on the real \(r\)-neighborhood \(\mathcal K_r=\bigcup_{|t|\le r}R_t\mathrm{supp}(W)\) of the selected direction, there is an optional sharper supplier with \(\sqrt{1+\beta}\) replacing \(1+\beta\) in \(\Lambda\). Choose \(r=c\min(\eta,(1+\beta)^{-1/2})\). For \(z=a+ib\) on the Cauchy circle let \(V=R_a U\). The Wilson action is real on the real orbit, so the linear imaginary displacement \(ib DS(V)\) has zero real part, and bounded complex second derivatives on the fixed number of touched faces give
\[
 \big|\operatorname{Re}S(R_{ib}V)-S(V)\big|\le C b^2.
\]
Retain the unaffected collar factors, which are invariant along the selected direction. Cauchy for \(G=e^{-\beta S}n\), Haar substitution \(U\mapsto V=R_aU\) at each angle, and positive integration then give
\[
 \int_{\mathrm{supp}(W)}\!\!\!\!\prod_{p\,{\rm unaffected}}\chi_p\,|D^k G|\,dU
 \le C k!r^{-k}
   \int_{\mathcal K_r} \prod_{p\,{\rm unaffected}}\chi_p\, e^{-\beta S}E\,dU.
\]
Leibniz with the untouched **actual** affected-collar derivative bounds gives (2) with \(\Lambda=C\max(\Lambda_\chi,\eta^{-1},\sqrt{1+\beta},1)\) and this enlarged envelope in \(A\). It trades a verified analytic enlargement for the true thermal derivative scale. It is not a collar-lifted physical measure: only the upper envelope is enlarged, while \(F\), the circle derivative on the left, the jitter observable and \(Z_{\rm abs}\) are unchanged. Use the original-support estimate instead if the required source contour/envelope is not verified on the enlargement. Neither route assumes the marked law is concentrated on a cold action shell.
