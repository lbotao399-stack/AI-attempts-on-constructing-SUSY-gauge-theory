# Conditional jet controls for exact native coupled two-link sampling

Fix the actual exterior \(E\) of the two-link Wilson block in WARD_NATIVE_TWO_LINK_STAPLE_VMF. No factorization of its joint law is assumed. Transport the second quaternion by its original \(O\), giving joint density \(\exp(h\cdot q+k'\cdot r+J q\cdot r)\) with \(k'=Ok\). The tangent sampler first draws the **exact marginal** of \(Q\), then \(R\mid Q=q\) is the true tilted quaternion Haar law with field \(w(q)=k'+Jq\). Generate the actual pair if a subsequent update needs it. For an endpoint conditional variance reduction one may stop after generating \(Q\), when the inner exact cubature is used.

Let \(F_E(q,r)\) be the common vector of original oriented **undivided** native vacuum and separated Ward cofactors, with every AP, clover, sign and source contact in their original scope. WARD_NATIVE_FULL_SU2_LINK_CUBATURE integrates every such mark over the actual conditional \(R\mid Q=q\) with at most 960 positive nodes. It cannot be reused as a product of independent cubatures with the two exterior-only fields. For a complete weighted path, use this argument after the final genuine block Gibbs refresh with raw importance weight already fixed before the refresh and held the same in every conditional output. Alternatively use genuine native equilibrium observations with their original external normalization. An arbitrary likelihood depending on the refreshed pair is not silently pulled outside the conditional expectation.

## One native residual call and low-degree analytic vMF moments

At fixed \(E,q\), let \(G_q(r)\) be any cheap vector polynomial, selected using that information or frozen independent pilot data. With the actual inner draw \(R\),
\[
 Y=F_E(Q,R)-G_Q(R)+\int G_Q(r)\,\pi(dr\mid E,Q).
\]
This has \(E(Y\mid E,Q)=E(F_E\mid E,Q)\), even if the predictor is poor and depends on the accepted \(Q\). The variance identity for any real contrast \(v\) is
\[
 \operatorname{Var}(v\cdot Y\mid E)=
 \operatorname{Var}(E[v\cdot F_E\mid E,Q]\mid E)
 +E[\operatorname{Var}(v\cdot(F_E-G_Q)\mid E,Q)\mid E].
\]
Full inner cubature deletes the second term but retains the first. For an average of \(b\ge1\) separately randomized **conditionally independent** residual draws, each \(R_i\sim\pi(\cdot\mid E,Q)\), divide just the second term by \(b\). These draws do not count as separate gauge histories. Reuse the same draws for the full vector and apply the original two-history product only across independent paths. In cancellation tests retain the correct signed/oriented Pfaffian weight with every raw mark at every node.

For example, \(G_q\) is the degree-\(d\) Taylor polynomial in the four fundamental coordinates at \(r_*=\widehat w(q)\) (\(d=1,2\) are inexpensive). Choose the polynomial extension to the unit ball furnished by the native algebra: \(\operatorname{Ad}r\) is quadratic, original inverse fundamental link factors are quaternion conjugates agreeing with inverses on the sphere, and the bordered Majorana expansion represents the undivided marked polynomial. Each endpoint spin projector has rank two independently of quaternion, so degree at most 14 still applies on this polynomial extension to the contact-free two-source dictionary. For any additional mark count its actual link dependence separately; exact control remains valid for any polynomial predictor of an integrable original mark.

Compute the jet with the same one-link selected low-rank skew chart as for a native conditional evaluation. In an invertible fixed anchor, a Pfaffian Schur border can be evaluated over the truncated polynomial algebra in the four increments (15 coefficients through order two); divisions are legal only for invertible constant pivots. A direct signed exterior/Pfaffian polynomial or fraction-free jet is the safe fallback at a zero pivot. No updated field vacuum is divided out. Cost depends on processing the full source program and must be benchmarked; do not infer a speedup from counting only Pfaffian dimensions. For \(d\le2\), the integral of the jet only needs the original quaternion vMF partition, first and second moments. For any polynomial \(G\), its mean follows from derivatives of the positive series of the quaternion partition; the original positive one-link cubature is another exact fallback for \(d\le14\).

## Uniform finite conditional remainder and coverage checks

For a scalar contrast of this jet, assume the Euclidean \((d+1)\)-st derivative op norm of the original polynomial extension on the convex unit ball is at most \(M_{d+1}(E,Q)\). If \(B=|w(q)|>0\), write \(y=r\cdot r_*\). Under the true conditional, \(d_0=1-y\) is a Gamma(shape \(3/2\), rate \(B\)) tilted by the decreasing factor \(\sqrt{1-d_0/2}\,1_{0\le d_0\le2}\). The law is therefore stochastically dominated by that Gamma (for any increasing \(\phi\), its covariance with the tilt is nonpositive). Since \(|r-r_*|^2=2d_0\), Taylor on the straight chord gives
\[
\operatorname{Var}(v\cdot Y\mid E,Q)
\ \le\ \frac{2^{d+1}(3/2)_{d+1}}{((d+1)!)^2}\frac{M_{d+1}(E,Q)^2}{B^{d+1}}.
\]
For \(d=2\) the constant is \(35/12\); this yields a \(B^{-3}\) squared remainder, not an assumption about the natural signed scale of the entire Ward signal. A uniform bound in a strong block can use \(B\ge |k'|-J\). At \(B=0\) choose Haar moments and use the trivial chord bound \(2\), or use the full positive conditional rule. A cheap no-control fallback \(G=0\) is always exact. One can bound \(M_{d+1}\) with absolute polynomial coefficient sums, a native selected Pfaffian derivative enclosure or a genuine interval chart, without assuming it is small. To carry exact input numerics into a confidence procedure, retain a pointwise remainder tube from the same derivative bound, not just its mean square. Register the exterior or accepted-\(Q\) branch before drawing the residual \(R\); switching to a rule based on the realized residual draw generally invalidates its zero conditional mean. Full cubature or cheap control chosen from \(E,Q\) is valid.

The natural pilot compares independently repeated exterior histories, baseline and controlled raw contrast, conditional selected factorization cost, and actual \(B\) distribution. The exact formulas change only endpoint read cost and variance, not the genuine block update, its stationary law, or a proof of exterior mixing. No certified native throughput, averaged Ward sign or score credit follows.

The 1,590-check exact rational replay covers dependent outer and inner strata, independent conditional residual replicas, total variance, and the Gamma-dominance moment constants. It does not evaluate an actual full-volume marked history.
