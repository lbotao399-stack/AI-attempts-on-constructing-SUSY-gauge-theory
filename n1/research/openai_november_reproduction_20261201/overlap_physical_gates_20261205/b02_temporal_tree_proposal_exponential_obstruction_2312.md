# The temporal-tree IID proposal has exponentially small acceptance

Draft algorithm audit. This is an obstruction to the specific exact rejection proposal, not to the physical ratio or to all native sampling schemes.

Take the temporal-tree proposal in the original massive Wilson/collar gauge law. Its fresh nonseam spatial-link increments at each step are independent with density \(e^{-\beta e(X)}/z_\beta\) on SU(2). Here \(e\) is the actual common nonnegative Wilson one-plaquette energy and \(z_\beta=\int e^{-\beta e}\,dH\). Fix the usual global rejection envelope \(M\) so the collar times massive Pfaffian modulus divided by \(M\) is at most one on the admitted domain. Therefore the acceptance is at most the expectation of the remaining Wilson factor, and remains upper bounded if we retain only selected entirely spatial plaquettes in each of slices \(t=1,\ldots,N-1\).

In each such slice use disjoint elementary squares in the \(1,2\) plane, with base coordinates \(x_1,x_2\in\{0,2,\ldots,2(\lfloor N/2\rfloor-1)\}\) and all \(x_3\). This gives \(M_N=N\lfloor N/2\rfloor^2\) squares and no shared links. Condition on the entire previous history and on all but one chosen fresh increment per selected square in this slice. Each selected plaquette holonomy is a product \(L X^{\pm1}R\), with the same fresh independent increment law. By Haar invariance and Cauchy–Schwarz, uniformly for any revealed factors,
\[
 \frac1{z_\beta}\int e^{-\beta e(X)}
                  e^{-\beta e(LX^{\pm1}R)}\,dH(X)
 \le \frac{z_{2\beta}}{z_\beta}.
\]
The conditional product is therefore at most \((z_{2\beta}/z_\beta)^{M_N}\). Iterating backwards over the retained slices (earlier factors are measurable at each conditioning step) gives the exact proposal acceptance bound
\[
 p_{\rm acc}\le \left(\frac{z_{2\beta}}{z_\beta}\right)^{(N-1)M_N}.
\]
The standard SU(2) radial Haar measure and nondegenerate Wilson minimum yield \(z_\beta \sim C\beta^{-3/2}\); hence the base tends to \(2^{-3/2}<1\). For \(\beta\asymp\log N\), the displayed global envelope version needs at least \(\exp(cN^4)\) expected fresh proposal draws per accepted configuration. This uses only the missing spatial factors, not a Pfaffian lower estimate, fermion gap or charge segregation. A different envelope that is genuinely smaller than the separate uniform bound on the collar times massive Pf would require a different argument.

Exact fractional rejection bridges do not cure this for the same envelope. For proposal \(Q\) and normalized residual \(a\in[0,1]\), bridge densities \(a^t\,dQ/Z_t\) with \(Z_0=1\) and a positive exponent at the first step include the hard support correctly. Accepting forward by \(a^{t_{j+1}-t_j}\) has probability \(Z_{t_{j+1}}/Z_{t_j}\). The expected number of fresh base draws for one independent terminal sample is still \(1/Z_1\), by telescoping. MCMC rejuvenation or reuse of a finite intermediate pool is not this exact IID construction. This estimate supports using the temporal-tree test only as a finite-cutoff reference; a practical exact certificate needs a proposal that captures some native spatial action, or an independently justified sector-correct sampler.
