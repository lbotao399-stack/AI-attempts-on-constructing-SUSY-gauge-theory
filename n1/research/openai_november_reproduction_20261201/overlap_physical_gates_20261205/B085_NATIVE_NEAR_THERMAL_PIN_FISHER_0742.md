# Post-absorption near-thermal Fisher from genuine sparse pin starts

This sharpens the original cap-label mixture on an actual natural-action field, without inferring a Fisher bound for every exterior. Use the genuine local positive-contact hard matrix \(M=D+W+\epsilon I\), its doubled self-adjoint matrix \(\mathcal H\), the confluent trace logarithm \(\mathcal L_h=\frac14\mathrm{Tr}F(M^\dagger M)\), and the same uniform admitted collar locality and pin derivative hypotheses as in B085_NATIVE_THINNED_HARD_PV_CONTACT_LOCALITY.md. In particular, along any retained link path, an actual finite change factors as \(J_i K_i J_i\), with \(\|K_i\|\le C\) times the change magnitude, and the whole family has uniform exponential locality. This must be checked for the particular \(W\); it does not follow for a coarse nonlocal terminal. Let \(R_\pm=(\mathcal H\mp i\delta)^{-1}\), \(\delta=\tau/\sqrt{k}\) with \(\tau\asymp\beta^{-1}\) and \(1\le k=O(\log\beta)\), and set
\[
 B_i^2=\|R_+J_i\|_2^2+\|R_-J_i\|_2^2,\qquad
 A_\beta^2=C_0\beta k\log(2+\beta).
\]
The pins have summable square overlaps, uniformly bounded Hilbert–Schmidt norm and fixed exponential rate. The norm \(\|\cdot\|_2\) is Hilbert–Schmidt.

## Same-field pin budget

The true nonnormal left count and heat diagonal argument of B085_PV_TEMPORAL_HESSIAN_NATURAL_ACTION_SHELL.md apply to both right and left singulars (their multisets coincide). On a genuine field with \(E_W\le C_{\rm act}V/\beta\), that argument bounds
\[
 \frac1V\operatorname{Tr}(\mathcal H^2+\delta^2)^{-1}
 \le C\left[\log(2/\delta)+\frac1{V\delta^2}+
 \beta^{-1}\left(\delta^{-2}\log(2/\delta)+\frac1{V\delta^4}\right)\right]
 \le C'\beta k\log(2+\beta).
\]
Here the curvature potential square average is bounded by \(C E_W/V\), and the displayed simplification uses \(\beta\asymp\log N\). Consequently \(V^{-1}\sum_i B_i^2\le C'\beta k\log(2+\beta)\) by finite pin overlap. For any fixed small bad fraction, \(C_0\) can be chosen so that all but that fraction of original temporal sites have \(B_i\le A_\beta\). Likewise, all but a chosen small fraction have every incident plaquette angle \(\le C_{\rm loc}/\sqrt\beta\), by deterministic energy counting. No homogeneity or independence of the actual gauge measure is used.

## Sparsification and one-link stability

Choose vertices in each selected column with cyclic spacing \(\ell\), and demand pairwise spatial spacing \(\ell\) of the columns, for \(\ell=L\delta^{-1}\log(2+\beta)\) with large fixed \(L\). This changes the greedy tuple count only by \(O(\ell^3)\) exclusions per previously chosen column, \(o(N^3)\). A radius
\[
                      \rho=c/A_\beta
\]
replaces the old \(\beta^{-1}k^{-1/2}\) split-cap radius. Use the exact Haar labels of the cap mixture. First freeze bad geometric labels and anchor the remaining candidates at their genuine label centers, still in one common admitted cover by the noncoplaquette property. For a given candidate \(i\), make an auxiliary comparison field by freezing its value while moving every other retained link to its label center. Uniform weighted resolvents give, for either sign,
\[
 \left\|(R^{\rm aux}_\pm-R_\pm)J_i\right\|_2
   \le C\delta^{-2}\rho\sum_{j\ne i} e^{-c'\delta\,d(i,j)}
   \le C\delta^{-2}\rho\,e^{-c''\delta\ell}.
\]
To prove the first inequality, telescope actual single-link differences through actual admitted intermediate configurations, use the exact resolvent identity, bound one factor by \(1/\delta\), and use the exponential Hilbert–Schmidt two-pin bound on the factor connecting \(j\) to \(i\). The spacing and the polynomial packing count make the exponential sum cutoff-uniform. In particular it is not a sum of a fixed error over all lattice links. Increase \(L\) to make this term an arbitrarily small inverse power of \(\beta\).

Now change \(i\) alone by a displacement at most \(C\rho\). If the original pin norm was \(O(A_\beta)\), the exact local inverse formula applies:
\[
 R'J_i=R J_i\big(I+K_i J_i R J_i\big)^{-1}.
\]
Choose \(c\) small enough that \(\|K_i J_iR J_i\|\le 1/2\), after any of the allowed distant replacements, and the pin norm stays \(O(A_\beta)\). This is a local finite-star inverse condition, not a bound on the global inverse at hard gaps smaller than the cap radius.

For an exterior-measurable test, form one common geometric-label anchor field (freeze rejected labels). Test the actual base pin norm there against \(C_1A_\beta\) and the actual center plaquettes against \(C_2/\sqrt\beta\). A genuinely original start with \(B_i\le A_\beta\) and original thermal plaquettes passes for every label in its support, if thresholds have fixed slack. Conversely, for accepted bases, one-link stability gives the stated uniform bound everywhere in its ball. Freeze additional spectral rejects at their original values; moving those far links from centers changes every accepted pin by the same exponentially small bound. These decisions do not inspect future retained coordinates. If the original collar cannot certify the necessary product supports, keep that as a separate geometric rejection.

## Actual one-link Fisher after hard absorption

For a one-link hard path in an accepted ball, write \(B=M^\dagger M\) and \(K_h=MF'(B)\). Spectral calculus and the native scalar identity give
\[
 [sF'(s^2)]^2\le \min(s^{-2},k/\tau^2)\le \frac{2}{s^2+\delta^2}.
\]
Thus the relevant input pin norm of \(K_h\) is bounded by the corresponding doubled \(B_i\). With the literal \(\partial_i M=J_i K_i'J_i\) and \(\|K_i'\|\le C\), the trace derivative bound \(|\partial_i\mathcal L_h|\le C B_i\) follows by Hilbert–Schmidt Cauchy–Schwarz with the second pin \(J_i\). This is true throughout the anchor one-link ball. The actual Wilson log derivative is \(O(\sqrt\beta)\) there, since only the finitely many actual thermal plaquettes contribute, and the true local collar score is bounded on the nested identity neighborhood. The whole post-absorption tilt has gradient \(O(A_\beta)\) and uniformly bounded oscillation on the ball. The smooth split law therefore has
\[
 I_i\le C A_\beta^2=O(\beta k\log(2+\beta))
\]
after absorbing the hard restriction. This improves the earlier sufficient \(O(\beta^2 k)\) scale under the new verified natural-action hypothesis. Four-reserve mixing may use \(K=O(A_\beta^2\log(2+A_\beta^2))\) bona fide good links per column, and \(N/\ell\) is eventually much larger than this count. Because the hard remainder itself uses \(\tau\ge\delta\), the present spacing also suffices for its previous mixed hard bound.

## Scope

The actual original X3 absolute law has a verified natural-action high-probability statement (X3_NATIVE_ABSOLUTE_THERMAL_PRESSURE_0712.md); the construction can use it wherever the particular local hard contact hypotheses hold, not substitute a nonlocal terminal into the pin bounds. A separate normalized B08.5 shell anchor needs its original action budget. The cap mixture and dark-majority sampling reduce good-label failures to a macroscopic bad-site budget plus whatever genuine shell is used. They neither give the original mixed low/source pressures nor close a higher-layer sign or exact mass identification. All exterior comparisons preserve the literal physical denominator on integration.

Replay: 12,992 exact modular pin-resolvent and rational scalar-kernel comparisons. These verify local identities, not physical natural-action probability or a projection estimate.
