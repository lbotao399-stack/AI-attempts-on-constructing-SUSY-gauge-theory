# Independent internal AI review: compact conditional quartic signature (R163)

Human operator Renko6626; independent native ChatGPT reviewer
/root/stationary_review163; no external human review or Codex.
D06 Issue #300 / PR #303, original Wilson–Majorana. Exact parent
3fc82f91f059173cc1fcc51cd60450feedb2cc88, baselines R154 mask gap
199289fca28db4431575d9f1cfdf02c29449ab5c and R162 shared chart
f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0.
Reviewed fiber_quartic163.md and the assumptions imported from the
fixed-link smooth-clipped jet. This audit is of the conditional
calculation and separation, not a second independent proof of that jet.

**Decision:** accept the product-Gaussian separation for the fixed
strong exterior of the refined positive representative \(\mu_*\).
The \(\mu_c\) extension is only integrated/typical-exterior; assume
strong exterior or add the earlier failure probability of that event.
Neither statement is a bound on a signed conditional.

1. **Fixed-link expansion.** With the other mask links fixed, the
   staple is determined by the held field, not those editable links.
   Parametrize around its direction in any fixed tangent frame.
   With \(x=\sqrt{\kappa}\theta n\), the log Haar factor contributes
   \(-|x|^2/(3\kappa)\) and the Wilson cosine contributes
   \(+|x|^4/(24\kappa)\). The determinant jet gives the stated linear
   and quadratic terms. Exponentiating adds \((g\cdot x)^2/(2\kappa)\).
   On \(|x|\le\kappa^{1/30}\) the exponent corrections tend uniformly
   to zero and the neglected terms have a Gaussian-integrable
   polynomial bound \(C\kappa^{-3/2}(1+\log\beta)^2\). Beyond this
   range the vMF tail and bounded one-link determinant oscillation
   give an exponentially small error, uniformly at fixed strong
   exterior. Normalization of the strong-staple vMF radial law is
   bounded below by \(c e^\kappa\kappa^{-3/2}\) by integrating angles
   \(\theta\lesssim\kappa^{-1/2}\).

2. **True marginals, no product approximation.** Normalize the
   expansion with the true single-link conditional normalizer. The
   Gaussian tilt \(Z\mapsto Z+it e_1\) gives the angular correction
   \(-2(d+2)t^2+t^4\) before the Wilson factor \(1/24\). Haar gives
   \(+t^2/3\); thus the non-determinant quadratic coefficient at
   dimension three is \(-1/12\). All constants and the base normal
   characteristic are independent of the other editable links
   except for the bounded jet coefficients. Accordingly conditional
   marginalization simply averages the latter. The imaginary linear
   term's square in the real logarithm alters only the \(t^2\)
   term. The resulting \(t=2\) minus four times \(t=1\) contrast is
   \((16-4)/(24\kappa)=1/(2\kappa)\) plus the stated remainder.
   The entire argument uses \(t=1,2\) fixed and does not differentiate
   an asymptotic error in \(t\).

3. **Witness and amplification.** Every Gaussian characteristic has
   log modulus quadratic in \(t\), even for singular covariances.
   If a candidate modulus at either test frequency is too small, the
   complex gap already has positive constant size. Otherwise log
   modulus is uniformly Lipschitz in modulus, which is itself
   1-Lipschitz in the complex number, and the contrast forces gap
   \(c/\beta\) in a real or imaginary part up to universal factors.
   Choose signed cosine/sine independently for each link. The
   principal log's angular derivative near the antipode has norm
   \(O(\theta/\sin\theta)\), whose square cancels the sine-squared
   Haar radial factor in the expectation; this angular region has
   exponentially small vMF weight. The radial derivative is bounded.
   At fixed cutoff, deleting an antipodal ball of radius \(r\) with
   a smooth radial cutoff costs \(O(r)\) in squared Dirichlet norm:
   squared derivative \(O(r^{-2})\) times volume \(O(r^3)\).
   The actual witness derivative energy is therefore \(O(\kappa)\)
   per site, after conditioning on all other sites and integrating.
   The sum has no derivative cross terms in the product link metric.
   The size-independent strong-exterior gap \(c\beta\) gives
   variance \(O(J)\). Candidate product Gaussian variance is at most
   \(J\) by independence and bounded tests. The mean gap is
   \(cJ/\beta\); a half-gap threshold incurs two \(O(\beta^2/J)\)
   Chebyshev errors and hence gives the stated TV lower bound.

4. **Scope.** The same conditional statement transfers to the older
   positive \(\mu_c\) at typical strong exteriors using the integrated
   conditional TV bound from disintegration and the marginal
   triangle inequality. Markov can trade a square root of the
   superpolynomial integrated discrepancy for a superpolynomial
   exceptional probability. If the statement is unconditional in
   the exterior, include the original \(O(N^{-547/32})+\mathrm{sp}\)
   probability of a nonstrong exterior. Do not apply this argument
   to compare either law pointwise at a fixed null exterior. At the
   natural pointwise flat exterior for \(\mu_*\), the common chart
   tree is held, the staple directions are identity, and distinct
   editable Maxwell edge columns are orthogonal because no
   plaquette contains two. The comparator is therefore one of the
   product Gaussians just excluded in raw staple-centered log
   coordinates. At a nonflat exterior Gaussianity need not survive
   a nonlinear coordinate transformation. This result does not
   address source-weighted couplings, nonlinear conditional
   transports, signed angular contrast, or D06 acceptance.
