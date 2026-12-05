# A derivative-complete reference law for native signed Pfaffian and cofactor scores

Use a finite dictionary of actual raw oriented Pfaffian/cofactor rows \(F_j(U)\), including the original signed vacuum. The selected source-disjoint Wilson link circles \(e\) have uniformly bounded trigonometric degree \(d\) for each row (finite fixed source degree suffices if marked circles are used; track their actual bound). In the **unchanged** positive Wilson–Haar law \(\pi_\beta\), the preceding local true-weight one-root estimate implies, fiber by fiber,
\[
 \int |\partial_e F_j|\,d\pi_\beta
 \le C_d\sqrt{1+\beta}\int |F_j|\,d\pi_\beta .
\]
Indeed condition on the circle base and exterior; the conditional \(L^1\) estimate of \(F'_j/F_j\) against \(e^{\kappa\cos}|F_j|\) applies to each nonzero trigonometric row, and zero rows have zero derivatives on their identically zero fibers. Therefore the result holds for the full field after exactly restoring every original row phase. It assumes no stochastic independence among different links under the true Pf law. For complex physical rows use real and imaginary components separately as a fixed raw dictionary.

Let \(M\) be the number of selected circles, \(A_0=\sum_j |F_j|\), \(\lambda_\beta=\sqrt{1+\beta}\), and form a **reference law only**
\[
 A_1=A_0+\frac{1}{M\lambda_\beta}\sum_{e,j}|\partial_eF_j|,
 \qquad Z_1=\int A_1\,d\pi_\beta,\quad d\nu_1=A_1\,d\pi_\beta/Z_1 .
\]
The exact cost is \(1\le Z_1/\int A_0 \le1+C_d\), with no exponential dependence on \(M\), volume or \(\beta\). This comparison was proved by local true-weight integration, not by assuming each row's derivative divided by the vacuum lies in \(L^2\). In particular near a simple Pfaffian root, some derivative terms can still carry reference mass while \(A_0\) for the vacuum alone is zero.

For any row \(j\) and real circle weights \(|b_e|\le B\), set \(T_j=\frac1M\sum_e b_e\,\partial_e F_j\). Then
\[
 \left|F_j/A_1\right|\le1,\qquad |T_j/A_1|\le B\lambda_\beta .
\]
Both are finite-variance exact signed observables in the same reference, with division by zero only on a set where every encoded numerator is zero. All physical means are recovered as \(Z_1\int (\,\cdot\,/A_1)d\nu_1\). In particular the original normalized signed derivative-to-vacuum ratio is the ratio of two signed expectations under this same \(\nu_1\); its actual denominator must still be bounded, and \(Z_1\) is not used as a substitute. A single nonaveraged tag can instead be chosen with \(M=1\); this statement does not give uniform bounds for every independent full \(M\)-component vector at once. If a link integration by parts supplies an additional Wilson logarithmic derivative, it is the original bounded local Wilson tangent and must be restored separately or included as another marked row with its scale. Products needed for Ward Wronskians still use independent complete original histories, not arbitrary sharing of the newly introduced reference.

This explicit reference replaces a mathematically impossible \(L^2\) log-Pf conditioning step on signed simple-root fibers by a provably comparable exact raw scheme. It controls the local/averaged angular derivative variance, not the physical signed partition cancellation, between-scale contact, or the integrated sign at \(\beta_N=4\log N\). No ambient score gate is claimed.

## Ordered derivative hierarchy with one exact reference

The same argument applies to any finite list of ordered native link derivatives when the original raw source polynomials have a fixed local representation degree. Differentiating along a fixed left/right fundamental circle rotates the link matrix in the same finite-dimensional polynomial coordinate space; it does not increase its representation degree. Thus every \(\partial_{e_r}\cdots\partial_{e_1}F_j\) is still a signed row of bounded degree on every selected link, even if two chosen directions on one link do not commute. For fixed chosen invariant generators (independent of the varied coordinates), iterate the conditional \(L^1\) estimate to get
\[
 \|\partial_{e_r}\cdots\partial_{e_1}F_j\|_{L^1(\pi_\beta)}
 \le (C_d\lambda_\beta)^r\|F_j\|_{L^1(\pi_\beta)}.
\]
Choose \(C_d\ge1\) large enough for all dictionary rows. The all-order envelope
\[
 A_*=\sum_{r=0}^{\infty}(2M C_d\lambda_\beta)^{-r}
      \sum_{|I|=r}\sum_j |\partial_I F_j|
\]
is integrable and satisfies \(1\le\int A_*/\int A_0\le2\) by monotone convergence. A finite truncation through any fixed required \(r\) does the same. For an ordered averaged mark \(M^{-r}\sum_{|I|=r} b_I \partial_I F_j\), \(|b_I|\le B_r\), the signed density relative to \(A_*\) is pointwise bounded by \(B_r(2C_d\lambda_\beta)^r\). This collects all desired local orders in one exact algebraic history, without assuming integrability against a vacuum probability or making a quotient at a child with zero signed mass. When generators/transport coefficients themselves depend on \(U\), their derivatives must be retained and their degree/envelope rechecked; this iteration does not bypass those insertion contacts.

Independent review of the comparable first-order reference confirmed finite variance, no division at a signed zero, and retention of the actual physical denominator. The ordered derivative extension follows by iteration with the listed fixed-degree assumption.