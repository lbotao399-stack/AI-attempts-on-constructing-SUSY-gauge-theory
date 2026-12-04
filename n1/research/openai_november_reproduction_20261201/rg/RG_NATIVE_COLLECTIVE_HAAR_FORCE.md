# Native collective mass–force response by Haar integration

At the strict near-pole original signed AP cutoff let \(w=e^{-\beta E}\), \(p=p(U,u)\) be the complete oriented Majorana polynomial with a fixed bounded set of positive onsite sources, \(Z_u=\int wp\); \(P_x=\partial_{u_x}p\). Use the all-period good chart of RG_NATIVE_SUMMABLE_ONSITE_CONTACT.md and RG_NATIVE_TILTED_EXTERIOR_ONSITE_COVARIANCE.md, or any accretive larger good chart with the same absolute signed cofactor control on its complement. Let \(\mathscr X_\ell\) be a real smooth bounded tangent variation at link \(\ell\), with bounded Haar divergence, allowing a bounded adaptive coefficient field. Write \(f_x=P_x/p\) on good and the complete **normalized gauge force**
\[
 g_\ell=\beta^{-1}\left(\mathscr X_\ell\log w+
             \frac{\mathscr X_\ell p}{p}+
             {\rm div}_{\rm Haar}\mathscr X_\ell\right).
\]
This force includes the complete Pfaffian response and the divergence term, not just the Wilson staple. For a bounded real external profile \(a_\ell\) independent of \(U\) (or included in the tangent field with the same derivative controls), define \(G_a=\sum_\ell a_\ell g_\ell\).

The exact full signed Haar relation is the integral of
\[
 {\rm div}_{\rm Haar}\big(w(P_x-cp)\mathscr X_\ell\big).
\]
It vanishes for any scalar \(c\). On good the integrand is \(\beta wp(f_x-c)g_\ell+wp\mathscr X_\ell f_x\), and on the complementary event it is an undivided sum of signed first- and second-source coefficients and bounded Wilson factors, through all Pfaffian zeros. No derivative acts on the good indicator. If \(c\) is the good mean, dividing on good by \(Z_{u,g}>0\) gives precisely the good covariance with \(g_\ell\). Replacement of \(Z_u\) by \(Z_{u,g}\) is covered by the original exponential relative error. Uniformly for bounded generators and divergence, the bad absolute cofactor contribution summed over all relevant links with bounded \(a\) is \(O(\|a\|_\infty N^4\operatorname{poly}(\beta)e^{-c_0\beta^2})\); the Wilson derivative costs at most \(O(\beta)\), and finitely many local source insertions yield fixed-degree complementary minors. This still decays as \(e^{-c_1\beta^2}\).

Since the onsite projector \(P_x^{\rm site}\) is independent of \(U\), the good derivative on the other side is exactly
\[
 \mathscr X_\ell f_x
   =-\tfrac12\operatorname{Tr}(D^{-1}(\mathscr X_\ell D)D^{-1}P_x^{\rm site}).
\]
The link variation has bounded rank and is supported on its two endpoint blocks; the original AP seam only changes the prescribed transport sign. Apply the weighted native left/right Green estimates of the summed onsite-contact result to the site \(x\), then Cauchy–Schwarz over links with finite multiplicity of each site. The resulting good expectation of \(\sum_{d(x,\ell)\ge L}|\mathscr X_\ell f_x|\) is at most \(C\sqrt\beta e^{-cL/\beta}\), without a volume factor. We obtain the actual collective, signed-to-good bound
\[
 |{\rm Cov}_{g}(f_x,G_a)|\le
 C\|a\|_\infty\beta^{-1/2} e^{-cL/\beta}
       +C\|a\|_\infty e^{-c_1\beta^2}
 \qquad(\operatorname{supp}a\subseteq\{\ell:d(x,\ell)\ge L\}).
\]
This removes the low-frequency covariance obstruction for this particular interaction direction by exact native integration by parts, rather than by assuming a mass gap or measuring a midpoint.

## Genuine tilted exterior version with a pivot buffer

Let the good chart condition on the common actual exterior of \(J\) active pivot links and suppose **every pivot completion on that chart** has the accretivity floor, with absolute bad cofactor control on the entire complement. This is the all-completion grid condition, not an assumption that one fitted partial chart dominates. Let bars denote conditional expectation onto this exterior, using the actual marked original good law. Restrict the force links to \(d(\ell,{\rm pivot})\ge L_0\) with \(L_0\) exceeding a plaquette diameter, so the Wilson contribution is already a function of the exterior. Take deterministic left-invariant link fields (or exterior-measurable smooth coefficients and divergence) in this paragraph. Between a given completion and its exterior anchor, varying each pivot by the bounded-length group path leaves the original accretivity floor. The variation of the fermion force at an exterior link is at most
\[
 C\beta^2\sum_{j=1}^J e^{-2c d(\ell,{\rm pivot}_j)/\beta}
\]
before normalization by \(\beta\): the derivative of a remote-link force is the product of two original weighted inverse blocks, and \(\mathscr X_\ell D\) does not vary with the remote links. Both the Wilson and Haar-divergence parts are unchanged in this replacement. Bounded onsite mass score and the law of total covariance now give
\[
 |{\rm Cov}_{\rm exterior}(\bar f_x,\overline{G_a})|
 \le
 C\|a\|_\infty\left[
 \beta^{-1/2}e^{-cL/\beta}
 +\beta^5 J e^{-cL_0/\beta} + e^{-c_1\beta^2}\right].
\]
In the second term, summing an exponential on the four-dimensional link lattice costs \(O(\beta^4)\) and the normalized force has one factor \(\beta^{-1}\). This is a same-history exterior claim; no product law or phase-quenched substitute was used. If a pivot chart omits more than the certified bad cofactor budget, the omitted divergence must be estimated before applying this claim there.

These estimates control the original *complete divergence direction*, not the Wilson and fermion forces separately. An observable with a decomposition into this exact divergence, plus a residual, only needs ordinary sparse-clock covariance estimation for the residual. In particular, a spatial plaquette energy, a uniform change of the bare coupling, or the original propagated Ward current is not asserted to equal a Haar divergence. No core gate or score is changed. The independent SU(2) semicircle-coordinate checker passed 4,096 exact identities, including the integrated divergence and undivided centered derivative with alternating/zero test Pfaffians.
