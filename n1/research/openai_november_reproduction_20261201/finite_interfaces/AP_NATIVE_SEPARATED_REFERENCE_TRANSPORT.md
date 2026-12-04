# Gauge-native finite transport of the separated odd reference Gram

Use the original gauge-covariant odd Hermitian source(s), positive native AP transfer, complete separated cofactor and common oriented vacuum of AP_NATIVE_SEPARATED_REFERENCE_RENORMALIZATION. Assume a fixed finite real source basis with the positive matrix spectral measure stated there (or one source). This concerns one actual finite cutoff, mass, history law and sequence of separated integer clocks; it does not supply new interacting samples, across-cutoff matching, or an anomalous dimension.

## Exact finite step and cumulative transport

At a reference clock \(s\), use \(G_s=G(s)\succ0\), \(Z_s=G_s^{-1/2}\) and \(\lambda_s(d\omega)=K(s,\omega)Z_s\,dM(\omega)\,Z_s\), so \(\int \lambda_s=I\). Write
\[
 R_{ts}(\omega)=\frac{K_T(t,\omega)}{K_T(s,\omega)}
 =\frac{\cosh[(T/2-t)\omega]}{\cosh[(T/2-s)\omega]},\qquad
 L_{ts}=G_t^{-1/2}G_s^{1/2}.
\]
For \(0<s\le t\le T/2\) at disjoint clocks and \(G_t\succ0\), the exact measure relation is
\[
 d\lambda_t(\omega)=R_{ts}(\omega)L_{ts}\,d\lambda_s(\omega)\,L_{ts}^* .
\]
The map is a congruence, not multiplication on one side or a ratio of noncommuting Gram matrices. Both \(L_{ut}L_{ts}=L_{us}\) and \(R_{ut}R_{ts}=R_{us}\) hold on a common source basis and common physical law. An iterate therefore has the direct \(s\)-to-\(u\) spectral multiplier; intermediate normalizations do not accumulate fictitious scale factors. A cutoff change would need its own comparison map and measure/clock control: this identity alone is not that map.

For fixed clocks the ratio is nonincreasing in \(\omega\), because \(c\mapsto c\tanh(c\omega)\) is nondecreasing for \(c\ge0\); it is \(\le1\) and \(\ge e^{-(t-s)\omega}\). Keep both AP arcs; an untwisted forward exponential substituted in this ratio is not exact.

## A finite odd-band witness is stable under measured reference changes

Suppose the physical band \(B=(\omega_L,\omega_U)\) has independently certified reference mass \(\lambda_s(B)\succeq\eta I\), \(0<\eta\le1\). For example this can come from the raw \(\bigl(Q-\eta' G_s\bigr)\) test of the separated-reference note after accounting for its polynomial cap; mere normalization does not imply it. Put \(r=R_{ts}(\omega_U)>0\). In the \(s\) frame write \(A=\int_B R_{ts}\,d\lambda_s\), \(C=\int_{B^c}R_{ts}\,d\lambda_s\). Then \(A\succeq r\eta I,\ C\preceq(1-\eta)I\), so by congruence on \(A+C\),
\[
 G_t\succeq r\eta G_s,\qquad G_t\preceq G_s,\qquad
 \lambda_t(B)\succeq \frac{r\eta}{r\eta+1-\eta}\,I .
\]
This odds estimate is valid without commuting spectral matrices. If a band bound is known only in direction \(v\) in the \(s\) frame, the new test is in direction \(L_{ts}^{-*}v\) with its own norm, not automatically in the same coordinate direction. The scalar proof distributes the old mass between a band at ratio \(r\) and a complement of ratio at most one; without extra constraints the same bounds are sharp as endpoints are approached. An upper norm bound for the transported source is not inferred from this separated Gram statement.

For \(\Omega>\omega_U\), put \(h=R_{ts}(\Omega)\). The original high-energy contribution satisfies \(C_{\rm high}\preceq h(1-\eta)I\). Keeping all other contributions nonnegative yields the sharper relative estimate
\[
 \lambda_t([\Omega,\infty))\preceq
 \frac{h(1-\eta)}{r\eta+h(1-\eta)}\,I .
\]
Thus a measured finite-band witness controls reference conditioning and high-energy contamination at later clocks without a post-renormalization operator-norm bound. The factors \(r,h\) use the actual thermal circumference. Applying the formula directly to \(s,u\) is preferable to repeatedly discarding sharp information. None of this predicts that the actual cutoff family has such an \(\eta\).

## Three-clock Loewner consistency test in original units

Let \(s,s+d,s+\alpha d\) be disjoint integer clocks no later than \(T/2\), \(1\le\alpha\le2\). The convexity of \(t\mapsto\log\cosh[(T/2-t)\omega]\) gives \(R_{s+\alpha d,s}\ge R_{s+d,s}^{\alpha}\) pointwise. In the \(s\) frame, let \(H(t)=Z_sG_t Z_s\). Then
\[
 H(s+\alpha d)\succeq \int R_{s+d,s}^{\alpha}d\lambda_s
             \succeq H(s+d)^{\alpha}.
\]
For the second inequality, \(x^\alpha\) is operator convex on \([0,\infty)\) for \(1\le\alpha\le2\). One proof for \(1<\alpha<2\) uses \(x^\alpha=c_\alpha\int_0^\infty x^2(x+u)^{-1}u^{\alpha-2}du\) and block Cauchy–Schwarz for the inverse term in \(x^2/(x+u)=x-u+u^2/(x+u)\); the endpoint \(\alpha=2\) uses the ordinary squared Gram Schur complement. With \(\alpha=2\) the test is free of powers and noisy divisions in the *original* undivided units:
\[
 \begin{pmatrix}G_s&G_{s+d}\\G_{s+d}&G_{s+2d}\end{pmatrix}\succeq0 .
\]
The same holds when every block is multiplied by the single positive oriented vacuum value, not by different per-clock fitted scales. A negative rational quadratic direction exceeding outward simultaneous arithmetic/statistical errors rejects an archive or candidate common history for this channel. This is a necessary test, not a full transfer characterization. Conversely a later Gram transported by the actual measured band bounds avoids treating a merely normalized number as surviving finite energy.

The 52,520-check exact replay uses rational AP gaps with two noncommuting positive matrix atoms and a third zero-gap atom, independently tests the inverse-free block and the finite congruence by comparing shifted unnormalized moments, and tests the lower band odds and upper tail Loewner bounds. The tests are finite algebra fixtures; no new physical interacting sample, X3/X4 closure, or score increment.
