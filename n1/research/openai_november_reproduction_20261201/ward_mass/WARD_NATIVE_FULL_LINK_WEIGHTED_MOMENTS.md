# Complete one-link conditional integration with a signed error budget

Fix the exterior in the original \(N=36\) gauge law, without conditioning on a circle coset. A quaternion rotation aligns the full one-link Wilson weight with coordinate \(x\): \(e^{\rho x}\), with \(0\le\rho\le6\beta=24\log 36\). The complete undivided source rows of the [one-link extraction](WARD_NATIVE_ONE_LINK_CIRCLE_EXTRACTION.md) also have total Cartesian quaternion degree at most 26: each localized adjoint entry is quadratic, at most twelve variable-link hop entries enter an ordered Pfaffian monomial, and each of the two fundamental marks costs one degree. A rotation preserves this degree. No sea Pfaffian or cofactor enters the integration weight as a division.

In \(q=(x,\sqrt{1-x^2}\,n)\), the independent angular variable \(n\) is uniform on \(S^2\) and \(x\) has density \(2\sqrt{1-x^2}/\pi\). A monomial \(x^a\prod_i q_i^{b_i}\) averages to zero if any \(b_i\) is odd. Otherwise write \(b_i=2k_i,\ K=\sum_i k_i\); it averages to
\[
 x^a(1-x^2)^K\frac{\prod_i(2k_i-1)!!}{(2K+1)!!}.
\]
Thus one polynomial in \(x\) of degree at most 26 suffices for each complete signed row, and no assumption of Cartan alignment of the source is made. Denote the original row by \(f\). Keep the same rotation for all rows.

To avoid unbounded relative error from subtracting large signed terms, expand \(e^{\rho(x+1)}\) only in **nonnegative** powers and truncate at degree 511. The ratio of omitted terms to the whole exponential is a Poisson tail with mean at most \(2\rho<173\). Markov at base 3 gives the uniform bound \(e^{346}/3^{512}<2^{-300}\); the latter follows already by replacing \(e\) with \(272/100\), as an integer inequality. Put \(w_* = e^{-\rho}\sum_{j=0}^{511}[\rho(x+1)]^j/j!\). Then
\[
 \left|\int_{S^3}(e^{\rho x}-w_*) f\,dH\right|
 \le 2^{-300}\int_{S^3}e^{\rho x}|f|\,dH
 \le 2^{-300}\Big[\int e^{\rho x}dH\,\int e^{\rho x}|f|^2dH\Big]^{1/2}.
\]
The two positive terms in the last bound admit upper enclosures by replacing the weight with \(w_* /(1-2^{-300})\). They are evaluations of polynomial moments: radial degree at most 537 for the mean and 563 for the squared mark. For a complex row use the actual \(f\bar f\). Algebraic exterior data admit exact polynomial evaluations apart from the common \(e^{-\rho}\), which cancels in the normalized conditional comparisons. General exterior data require interval enclosures as well. For weighted means of polynomials with near cancellation it is the **signed value divided by the actual conditional weighted RMS** that has to clear this margin.

The radial moment \(\mathbb E x^{2j}\) is \((2j-1)!!/\prod_{i=0}^{j-1}(4+2i)\); odd moments vanish. Exact replay across all 2,380 even monomials of total degree at most 26 matched angular reduction plus binomial expansion of \((1-x^2)^K\) against the independent direct four-coordinate spherical moment. This verifies elimination and a precision margin for one complete link, not tractable extraction of global polynomial coefficients or the sign of the full Haar-integrated reader.
