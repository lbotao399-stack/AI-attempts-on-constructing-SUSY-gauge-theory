# Native relative terminal denominator from the exact last bond kernel

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint-overlap U03/U04 and U16/U17. Input `efa38049a1b4191cabece8660b2b4a24063448e4`. Human operator Li Botao, OpenAI Dot, 2 January 2027. This is an exact finite-regulator relative normalization result, uniform in the finer history and its tags when the terminal inverse coupling is bounded. It needs neither a spectral estimate nor the absolute lower bound of a compensated partition function.

## Original physical law, including the actual bare P marked pair

Use [Readings (1)–(2)](overlap_occupied_readings_dec24.md). At fixed microscopic links and the complete auxiliary history, the empty coefficient after the original fermion substitution is exactly the original empty coefficient: the exponential contact has constant one and homogeneous substitution cannot create a constant from higher degree. This applies also after extracting an ordered bare measured word before applying the auxiliary map. It is an identity for every chosen column, not merely on a weak chart. There is no division by a conditional fermion coefficient. The genuine original A and P vacuum coefficients are nonnegative, and the same-plus bare pair in [Pair (2)–(3)](../mass_gap_20261227/gap_twisted_pair_dec27.md) is nonnegative on every microscopic configuration (including that it vanishes on the other ranks). Its scalar renormalization uses the prescribed A fit with the two original signs cancelling. In the following write \(j=0,2\) for the vacuum and this positive marked pair; do not apply the positivity conclusion to a general fermion word. The normalized auxiliary gauge likelihoods are nonnegative at real coupling.

Fix any level \(s\) with at least one finer auxiliary step (so a last bond noise is actually performed). Before the noise choose the original predictor \(Q_b\) and tags by the physical conditional law. [Stationary §1](overlap_occupied_stationary_dec24.md) and the pinned [November §7.1, pp. 37–38](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) identify the selected noise as the independent product of the probability Haar density

\[
 k_\lambda(U_b,Q_b)=Z_\lambda^{-1}\exp[-\lambda s(U_bQ_b^{-1})],\qquad
 Z_\lambda=\int_{SU(2)}e^{-\lambda s(W)}dW,
 \qquad s(W)=1-\tfrac12\operatorname{Tr}W\in[0,2].
\]

Here \(\lambda=\beta_{s+1}\kappa\) with the actual positive trial coefficient and prescribed positive block-noise stiffness in the original kernel (not the collar coefficient). Keep the actual P seam holonomies in the representative bonds and predictors. Haar invariance makes the above normalization true on each representative, regardless of the value of the predictor, including at a winding seam and on a hard branch. Conditional on the original selected predictor and pre-noise tags the product rule is exact, not an assumption of independence of the predictor values. Later auxiliary tree/repair/orientation tags at the terminal links are integrated with their original normalized law. Conditioning on an event involving such a later tag and the replaced link would not in general preserve the following minorization; no such conditioning is used.

Write \(\nu_j\) for the undivided positive measure on the pre-noise history, including all prior normalized transitions, and \(\mu_j\) for its extension by the last noise (and any integrated normalized later tags). By Readings, \(\nu_0(1)=\mu_0(1)=\mathcal Z_P\) and \(\nu_2(1)=\mu_2(1)=\mathcal Z_P(f,g)\) exactly. All statements below are true even when either undivided mass is zero; quotients are taken only when the denominator is positive. No change of bare coupling, terminal scalar, or field prescription is made.

## Uniform relative minorization and chart comparison

For a subset \(S\) of distinct terminal representative bonds, let \(F(U_S)\ge0\) be a bounded Borel function, and put \(m(F)=\int F\,dU_S\). Let \(G\ge0\) be an arbitrary bounded Borel test of the pre-noise history and the other terminal bonds. It need not factor over the tags. Then the exact product kernel yields

\[
 e^{-2\lambda |S|} Z_\lambda^{-|S|}m(F)\mu_j(G)
 \le \mu_j(FG)
 \le Z_\lambda^{-|S|}m(F)\mu_j(G).                 \tag{1}
\]

Proof: for each fixed pre-noise history and every value of the bonds in the complement, the product of the remaining densities lies between the two displayed constants. Integrate the selected Haar variables first, then the same nonnegative remaining measure. No termwise lower bound on a signed packing coefficient enters; the exact fermion equality has already been used in the original finite measure. In particular this comparison survives all selected pre-noise tags, including overlapping or repeated path reads. One may also compare two different \(F\)'s with their actual Haar factors; positivity in (1) is essential.

For \(G=1\), a positive-Haar test \(F\) gives

\[
 e^{-2\lambda |S|}\frac{\mu_2(F)}{\mu_0(F)}
 \le \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}
 \le e^{2\lambda |S|}\frac{\mu_2(F)}{\mu_0(F)}.       \tag{2}
\]

For example the left inequality uses the upper bound for \(\mu_2(F)\) and the lower bound for \(\mu_0(F)\); the normalizer and Haar factors cancel. The same conclusion holds for the exact same A compensated scalar in numerator and denominator. Thus a lower bound on the *relative terminal chart ratio* suffices for the original positive pair, without separately proving the absolute lower bound on the A-scaled P partition function. Take \(F\) to indicate a small terminal magnetic chart. At the fixed magnetic period in Pair (1) and a fixed terminal spacing of the common schedule, \(|S|\le4n_s^4\) is fixed. By Schedule Step the actual fitted \(\beta_{s+1}\) stays in its band, hence \(\lambda\le2\kappa x_{s+1}\) there; the constants in (2) are independent of the number of finer integrations and the retained larger A period. There is no uniform claim as \(s\) or the terminal P period tends to infinity.

If needed, a Haar chart of radius \(\delta\le1\) in the normalized chord distance has a fully explicit lower mass. Writing \(r(U)=2\sin(\alpha/2)\), the probability Haar radial density is \((2/\pi)\sin^2\alpha\,d\alpha\). Since \(\alpha_0=2\arcsin(\delta/2)\ge\delta\) and \(\alpha_0\le\pi/3\), its ball has measure at least \(8\delta^3/(3\pi^3)\). The same mass holds around any chosen group element by invariance. This proves nontrivial chart probability in (1) without any smoothness of the predictor or microscopic fermionic spectral bound.

## All fixed orders of relative terminal-link derivatives

At fixed \(Q\), normalized nonnegative density \(k_\lambda\) is smooth in its explicit terminal link. For an ordered mixed derivative in left directions \(X_1,\ldots,X_k\) at any selected actual bonds (with repetitions allowed), every derivative of the cost on a single bond is bounded by \(\prod_{i\in J}\|X_i\|_{\mathrm{op}}\), since a derivative of the normalized trace is the normalized trace of a product of the \(X_i\)'s and unitary group matrices. Mixed derivatives of the sum of costs between different bonds vanish. Leibniz and the partition formula for derivatives of an exponential give

\[
 |\partial_{X_1}\cdots\partial_{X_k} \prod_b k_\lambda(U_b,Q_b)|
 \le B_k(1+\lambda)^k\prod_i\|X_i\|_{\mathrm{op}}\prod_b k_\lambda(U_b,Q_b),       \tag{3}
\]

with \(B_k\) the number of partitions of a \(k\)-element labelled set, not depending on the number of bonds. For ordered left-invariant vector fields the derivative formula is obtained by assigning their ordered subsequences to distinct factors, so no commutation of directions is required. The bound holds for any fixed pre-noise tags. The derivatives act only on the explicit terminal noise, not on hard predictors or later repair indicators. Integrating over the same positive history gives (3) for the actual terminal marginal density with the density itself on the right. Relative log derivatives are bounded by another constant depending only on \(k\) times \((1+\lambda)^k\prod\|X_i\|\), by differentiating the logarithm of the positive density and its inverse. In particular this also gives fixed-order relative log bounds for the ratio of the two positive terminal marginals when both are nonzero. The result is independent of the number of tags and finer-field variables. Its constants need not be small enough in the normalized RG directions at growing level, so it is not a replacement for high-resolution connected source estimates.

A further useful pointwise estimate is the exact real Lipschitz bound for the positive relative terminal marginal: for two terminal values differing only on \(S\),

\[
 \left|\log\frac{D_j(U)}{D_j(V)}\right|
 \le \lambda\sum_{b\in S} r(U_bV_b^{-1}),                \tag{4}
\]

where \(D_j\) is its probability-Haar density (other bonds may be integrated or held). Indeed the pointwise difference of normalized traces is at most the normalized Hilbert--Schmidt distance \(r\) and the ratio bound on the noise transfers unchanged by integration against the same positive prior. For the vacuum/pair ratio use twice the right side. This is a genuine same-history comparison even across terminal chart choices, not a comparison of independently refitted P parameters.

## Precisely what remains

Equations (1)–(4) are unconditional statements on the original finite positive law whenever the specified last real auxiliary noise is installed, including all earlier hard tags. They eliminate the absolute denominator comparison from a *positive pair* ratio given local relative terminal chart bounds. The hard remaining supplier is a lower bound for \(\mu_2(F)/\mu_0(F)\) on the actual fixed P magnetic chart, with the actual A-normalized marked arrays at every required depth. The original Pair §3 proves this using whole-history connected source estimates, which this packet does not establish. General signed local words require control of their normalized source magnitudes and seam-consistent coefficient histories independently; absolute positive marginal minorization does not bound their cancellations. None of U03/U04/U16/U17 can be marked closed from this result alone. No score change, no mass-gap assumption.

The finite replay uses the quaternion subgroup of SU(2) with rational Wilson weights to exercise the exact conditional mixing and ratio inequalities, including arbitrary shared predictor tags and repeated test dependencies. This is an exact discrete arithmetic check of the mechanism; the continuous probability Haar result is the analytic proof above.

Replay command: `python3 -I -B check_native_terminal_relative_denominator_jan02.py`. Observed output: `PASS: 48 exact rational conditional-history cases, all predictor choices and positive marked/vacuum ratio bounds.`

Input blob pins on `efa38049`: Readings `a92a78a081cec9d934485e182e62f6b4763a7286`; Stationary `be6db9289afcec35ad04616a858153b785a437dd`; Pair `0f4334c04f2629329b591f6da73ff810f4751549`. Independent internal OpenAI Dot parent review ACCEPTS finite native positive-law scope and separately replayed the 48 exact cases. This is same-model-family AI review, not an independent scientific acceptance of U03–U17.
