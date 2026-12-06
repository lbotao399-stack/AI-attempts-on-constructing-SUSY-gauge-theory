# B08.5 filtered-Pf supplier for the original annealed separated mass coefficient

Keep the actual contacted massless operator \(A=D+\tau P,\ H=\Gamma A,\ \tau=2/(b-1)\) at \(b\asymp N\), with fixed-rank true terminal P, fixed Wilson donor locality on the admitted collar, and the previously derived exact fixed-terminal scalar raw second mass coefficient. Real bounded f,g are supported a distance at least cb apart; no overlap/source replacement and no spectral-count hypothesis will be used. The fine complex dimension is O(b⁴). Set any fixed integer k≥3, \(m=k-1,\ \mu=b^{-1}\), and for the actual skew Takagi singular pairs write \(s_1\le s_2\le\cdots\), \(p=|\mathrm{Pf}(CA)|=\prod_j s_j\). Define the original-history positive filtered budget
\[
 h_j=(s_j^{2k}+\mu^{2k})^{1/(2k)},\quad q_j=\mu^{2k}/h_j^{2k},\qquad
 \mathcal P_k=\prod_j h_j=\det(H^{2k}+\mu^{2k}I)^{1/(4k)}.
\]
This is a comparison observable, not a change of gauge law and not a prescription to assign mass to the actual fermion. In particular it is not the quadratic filter \(\prod\sqrt{s_j^2+\mu^2}\), whose UV price can grow exponentially in b². We prove the raw bound
\[
 \big|\partial_{st}\mathrm{Pf}(C\widetilde A_{sf+tg})|_0\big|
 \le C_{k,r}\, b^2\|f\|_\infty\|g\|_\infty\,\mathcal P_k .
\]

## Ordered resolvent words from the native separated cut

Choose a real scalar separator v equal to zero on supp f and one on supp g, with lattice Lipschitz constant O(1/b), and let \(\mathrm{ad}_v B=[v,B]\). For every h≤m, locality gives \(\|\mathrm{ad}_v^h(\Gamma D)\|\le C_h b^{-h}\) by multiplying the native kernels by \((v_x-v_y)^h\) and using the Schur test. For the true terminal \(\tau\Gamma P\), the same commutator has norm O(1/b) and rank ≤(h+1)r by its binomial expansion. The condition \(\mathrm{ad}_v^m B\) between the two supports reads exactly the block of B there up to sign.

The scalar filter is
\[
 F_k(H)=H^{2k-1}(H^{2k}+\mu^{2k})^{-1}
       ={1\over 2k}\sum_{\zeta^{2k}=-1}(H-\mu\zeta I)^{-1}.
\]
This is logarithmic differentiation of the polynomial in a scalar variable and then functional calculus; all poles have imaginary part of magnitude ≥µ sin(π/(2k)). Write \(R_\zeta=(H-\mu\zeta)^{-1}\), and \(Q_*=\sum_j q_j\). Then \(\|R_\zeta\|\le C_k b\) and \(\|R_\zeta\|_{2k}^{2k}\le C_k b^{2k} Q_*\), by the scalar bound \(|x-\zeta|^{-2k}\le C_k(1+|x|^{2k})^{-1}\) for real x and the real spectrum of H whose absolute magnitudes are the paired singular values.

Repeated commutators using \(\mathrm{ad}_v R=-R(\mathrm{ad}_v H)R\) yield a finite fixed linear combination of words \(R(\mathrm{ad}^{h_1}_v H)R\cdots(\mathrm{ad}^{h_\ell}_v H)R\) with \(h_i\ge1\), \(\sum_i h_i=m\). If at least one insertion uses the finite-rank terminal, bound by the product of all operator norms times square root of the rank O_k(r). Each of the \(\ell\) factors is O(1/b), so each such word costs O_k(b) in Hilbert–Schmidt. This explicitly prices nonlocal terminal insertions, including at high commutator order. If all insertions are fine, Hölder and finite-dimensional monotonicity between Schatten norms give
\[
 \|\text{word}\|_2
 \le C_k b^{-m}\|R\|_{2(\ell+1)}^{\ell+1}
 \le C_k b^{\ell+1-m+2(1-(\ell+1)/k)} Q_*^{(\ell+1)/(2k)}
 \le C_k b(1+\sqrt{Q_*}).
\]
The dimension factor is \( \mathrm{dim}^{(1-(\ell+1)/k)/2}\) with dimension O(b⁴), and the exponent is \(1-(k-\ell-1)(1-2/k)\le1\). Thus a separated block of \(F_k(H)\Gamma\) costs squared HS at most \(C_k b^2(1+Q_*)\).

## Soft remainder and Pf saturation

Delete one actual lowest skew Takagi inverse pair as before, so the retained inverse is \(S_R=(I-E)H^{-1}\Gamma\), with E the rank-two right singular projection, commuting with H²; no commutation with H is needed. Removing \(E F_k(H)\Gamma\) costs at most \(C_k b\) in HS. On \(|\lambda|\ge\mu\), \(|\lambda^{-1}-F_k(\lambda)|^2=q(\lambda)^2/\lambda^2\le b^2 q(\lambda)\). On the retained singular spectrum below µ let L be the number of original scalar pairs with \(s_j<\mu\). The remaining squared norm is at most \(2 L/s_2^2\) for L≥2, and is zero for L≤1. These estimates can be taken globally before restricting either separated block since the projection commutes with the spectral decomposition of H².

Now \(p/\mathcal P_k=\prod_j(1-q_j)^{1/(2k)}\le e^{-Q_*/(2k)}\). Therefore \(p(1+Q_*)\le C_k\mathcal P_k\). Likewise, if L≥2,
\[
 (p/s_2^2) L
 \le L\prod_{j\ge3}s_j
 \le L\,2^{-(L-2)/(2k)}\prod_{j\ge3}h_j
 \le C_k b^2\mathcal P_k ,
\]
because \(h_1h_2\ge\mu^2\). These two steps absorb arbitrarily many small modes without dividing the final estimate by the raw Pfaffian. The earlier rank-two raw cancellation bounds the other terms by \(C p/(s_1s_2)\) times the product of profile suprema, and \(p/(s_1s_2)\le\prod_{j\ge3}h_j\le b^2\mathcal P_k\). The remaining raw trace is bounded using the product of the two separated HS blocks, each now controlled after multiplication of its squared norm by p. This proves the inequality on regular fields. If there are at least three original kernel pairs, the raw second coefficient is zero by Grassmann exclusion. For one or two original kernel pairs the reducing-kernel regularization used by the exact scalar identity is uniformly finite rank; its additional commutator factors are O(ε) and finite rank, vanish at fixed cutoff as ε↓0, and all raw coefficients and \(\mathcal P_k\) are continuous. This gives the stated bound on original null fields.

## Pressure reduction on the unchanged history

With the original positive collar–Wilson exterior/fiber base factor \(w_{\rm nat}\), integrate the raw inequality on the same history. For broad physical profiles \(b\|f\|_\infty,b\|g\|_\infty=O(1)\), it is enough to prove \(\int w_{\rm nat}\mathcal P_k \le C\int w_{\rm nat} p\), or the corresponding single filtered supplier relative to the actual positive absolute-source denominator in the relevant conditional estimate. No product of expectations is substituted for an integrated derivative. The pointwise budget has a true UV price that can be eliminated without replacing the law: for \(s\ge b^{-1+2/k}\), the log of the ratio to the unfiltered product is at most
\[
 {1\over 2k}\sum_{s_j\ge b^{-1+2/k}}\log(1+(\mu/s_j)^{2k})\le C_k b^4 b^{-4}=C_k .
\]
Given fixed ε>0 take fixed k≥2/ε (and k≥3) to confine the unproved price to the near-soft window \(s\lesssim b^{-1+\epsilon}\). The constants can depend on k; this is not a k→∞ estimate. What is missing is the original weighted pressure of that window, including configurations with zeros, not a pathwise \(d<6\) spectrum bound for the entire ensemble or a quadratic Pauli–Villars UV estimate. This controls the original **raw, literal, separated scalar** coefficient conditionally on one annealed pressure. Integrated connected and complete higher marked matching and B08.5 remain open, with no score claim.

## Linear weighted alternative to the filtered product

One need not require the filtered pressure if direct weighted one-point spectral information is available. Before the product absorption, the exact estimate is
\[
 \big|\partial_{st}\mathrm{Pf}(C\widetilde A_{sf+tg})|_0\big|
 \le C_k b^2\|f\|_\infty\|g\|_\infty
       \big[p(1+Q_*)+D_2(A)(1+L)\big],\qquad
 D_2(A)=b^{-2}\prod_{j\ge3}s_j .
\]
For the very lowest retained modes this uses \(p\,L/s_2^2\le b^2D_2(A)L\); the estimate survives exact zeros, replacing the strict count below µ at the threshold if necessary, or using the continuous relaxation \(L\le2Q_*\). Thus a **linear** same-field moment \(\int w_{\rm nat}(p+D_2)(1+Q_*)\) in the original denominator units is an alternative that does not request any exponential moment of the soft count. Its normalized \(p\) and two-pair-deflated contributions must both be controlled in the actual law. No assertion that a scalar \(p\)-weighted count by itself bounds the \(D_2\)-weighted count is implied.
