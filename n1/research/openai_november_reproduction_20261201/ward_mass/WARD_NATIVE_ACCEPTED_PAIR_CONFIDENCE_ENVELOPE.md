# Exact positive-proposal confidence bounds for the native signed accepted-pair response

This supplies a finite-\(N\) *statistical sufficient test*, not a computed signed endpoint or a deterministic all-cutoff proof. Keep the actual complete Wilson–Majorana ordered raw one-history rows, actual \(\beta=4\log N\), AP stencil, and the original independent-history determinant. Let \(V_s=N^3,V=N^4\), and choose the disjoint candidate list of size \(K\le cV\) from the [accepted-pair construction](WARD_NATIVE_MARK_ENVELOPE_HIGH_COVERAGE_PAIR_SELECTION.md). Use a shape consisting of **spatial** links sharing one plaquette and preserve its prescribed relative orientation when translating it. The no-success probability over the list at fixed field is at most \(\min(1,20S/V)^K\), where \(S=\sum_pD_p\), \(D_p=1-\operatorname{ReTr}U_p/2\); this is the same footprint-counting estimate. Earlier failures and chosen success are functions of the exterior of the selected pair. The list is sampled independently of the field.

## 1. Triangular temporal proposal

Set only the nonwrap time links to identity by temporal forest gauge; retain the seam temporal holonomies and all time-zero spatial links. The gauge transform uses only the frozen temporal links, so varying a selected **spatial** pair does not change the transform. The original product Haar and gauge-invariant insertions descend by the triangular Haar-invariant change of variables. The residual gauge group is integrated, not fixed. In this gauge the \(3V_s(N-1)\) nonseam time-space plaquettes read consecutive relative spatial links on fixed spatial-link lines. Let \(S_{\rm kept}\) be exactly their summed deficits and \(S_{\rm drop}=S-S_{\rm kept}\).

The probability \(\Pi_\beta\propto e^{-\beta S_{\rm kept}}\) has exact normalizer
\[
 Q_\beta=z_\beta^{3(V-V_s)},\qquad z_\beta=\int_{\mathrm{SU}(2)}e^{-\beta(1-\operatorname{ReTr}g/2)}dg ,
\]
by backward Haar integration. An exact independent draw chooses all time-zero spatial links and seam holonomies by independent Haar, and multiplies independent central tilted increments \(e^{-\beta D(g)}/z_\beta\) along every retained spatial line. One-link Haar rejection costs expected \(z_\beta^{-1}=O((1+\beta)^{3/2})\) proposals, so one full draw takes polynomially many elementary one-link draws. No temporal transport, seam phase or Majorana mark is approximated by the proposal; the pure original Wilson density relative to it is exactly \(Q_\beta e^{-\beta S_{\rm drop}}\). As a separate optional exact pure-Wilson sampler, accept the draw with probability \(e^{-\beta S_{\rm drop}}\). Since the matched signed raw vacuum is \(\ge e^{-CV}z_\beta^{3V}\) and its absolute Pfaffian is pointwise \(\le e^{CV}\), pure Wilson acceptance is \(\ge e^{-C'V}\). This cost statement is a proposal bound, not a relaxation or mixing claim.

## 2. Bounded unbiased exterior estimators in common units

For one original raw row \(r\), choose a uniform computable \(B\ge\max_r\sup|r|\) over the finite row family (including the desired positive propagated-current Gram row as a raw path insertion). For fixed-degree ordered fermion marks one may take \(B\le e^{CV}\) using the original Wilson skew matrix norm, Pfaffian/Hadamard, the spin/source pin norms and finite spatial summation factors. Use the **same** \(B\) for all rows. No background Pfaffian is a denominator.

For each independent draw \((U,\text{list})\), test the original high-staple condition in list order. On success integrate the selected two links out in the **actual original coupled Wilson conditional** to compute \(\bar r(\mathcal E)\), the signed raw insertion conditional on the selected exterior. Use the actual shared plaquette coupling. On failure return zero. Define
\[
 X_r=\frac{1}{B}e^{-\beta S_{\rm drop}(U)}
     \mathbf 1_{\mathrm{success}}\bar r(\mathcal E),\qquad |X_r|\le1.
\]
The original pure Wilson change of measure gives
\[
 E_{\Pi,\mathrm{list}}X_r = \frac{R_{\rm acc}(r)}{B Q_\beta},
 \qquad
 R_{\rm acc}(r)=\int e^{-\beta S}E_{\mathrm{list}}[
              \mathbf1_{\mathrm{success}}r(U)]\,dU.
\]
For each chosen pair the conditional replacement occurs **after** passing from proposal to actual Wilson measure; the success indicator is measurable in that pair's exterior. Thus the weight may depend on the originally drawn active links, and the estimator remains unbiased for the accepted original law. Averaging determinants on individual exteriors would not implement the original two independent histories.

The conditional integral can be enclosed by directed arithmetic without invertibility. Its raw coefficient is an ordered Pfaffian/cofactor polynomial in the two unit-quaternion variables, degree bounded by the actual finite number of inserts and rank-eight updates per link. Expand the true compact pair exponent with a nonnegative shift; uniform exponential remainder and the absolute bound \(B\) control signed numerator error, then divide by the positive gauge normalization only. Integrals of polynomial monomials in each \(S^3\) quaternion vanish if a power is odd, and otherwise equal \(\prod_i(1/2)_{a_i}/(2)_{\sum_i a_i}\) for powers \(2a_i\). Thus a finite directed interval can be produced to arbitrary prescribed precision, without signs of isolated Pfaffians or artificial decoupling of the active links. The threshold \(|b_i|=4\) has probability zero: in the large torus one can condition on all but one private opposite-edge group variable in the five-staple sum, giving a quaternion Haar transform \(b_i=A+q\) under bare Haar. If \(|A|<2\), a neighborhood of the threshold is impossible, and otherwise the Haar cosine density controls the near-threshold interval by \(O(\varepsilon)\). Smooth bounded-density tilts preserve the null event. With a lazy continuous Haar input the threshold can therefore be decided by refinement almost surely.

## 3. Explicit rejected-part and confidence bounds

Let \(S_\star\) be a deterministic positive split point. For an original raw integral \(R(r)=\int e^{-\beta S}r\,dU\), the error from all candidates failing satisfies
\[
 \left|\frac{R(r)-R_{\rm acc}(r)}{B Q_\beta}\right|
 \le \eta_\star=
  \min(1,20S_\star/V)^K+
  e^{-\beta S_\star/2}
  \left(\frac{z_{\beta/2}}{z_\beta}\right)^{3(V-V_s)} .
\]
For the low-action part use the pointwise list bound and \(\int e^{-\beta S}\le Q_\beta\). On \(S>S_\star\), absorb half the exponent and bound the remainder by \(Q_{\beta/2}\) from the same exact proposal normalization. This is an explicit finite-cutoff bound with no unknown Pfaffian sign or asymptotic comparison constant. For \(K\asymp V\) and \(S_\star=A V\log\beta/\beta\) at fixed large \(A>0\), it is \(e^{-\Omega(V\log\beta)}\) eventually, since \(z_{\beta/2}/z_\beta\le 2^{3/2}\); indeed in the radial variable \(y=\beta(1-\Re q)\), the integral for \(\beta^{3/2}z_\beta\) has increasing support and an increasing factor \(\sqrt{2-y/\beta}\).

For \(d\) raw rows and \(n\) independent draws, let \(\widehat x_r\) be the sample mean of directed midpoint estimates with worst per-sample error at most \(\epsilon_{\rm ar}\) in bounded \(X_r\) units. Hoeffding and the union bound give simultaneous intervals
\[
 \frac{R(r)}{B Q_\beta}
 \in [\,\widehat x_r-\ell,\widehat x_r+\ell\,],
 \quad
 \ell=\eta_\star+\epsilon_{\rm ar}+\sqrt{\frac{2}{n}\log\frac{2d}{\delta}},
\]
with probability at least \(1-\delta\). This is a confidence statement over exact independent proposals, not a deterministic assertion that a favorable draw settles the sign. A stopping rule can allocate a summable failure budget to successive sample sizes, or fix \(n\) in advance. Include signed raw current, both slopes, and both complement projections needed for the registered criterion; the common positive scaling \(BQ_\beta\) cancels exactly from ratios and preserves all determinant signs.

Explicitly let the simultaneous intervals give \(G_->0\) and \(A/G\in[a,b]\), where \(G,A\) are the original complete-current slopes in common units. To certify \(P<0\), require positive slack in \(-\sup(\Delta_1+a\Delta_2)\) and \(-\sup(\Delta_1+b\Delta_2)\) from these intervals. Both tests are on **total** projected means. For admissibility, evaluate the exact registered \(\widehat\delta=(W+c_1\Delta_1-c_2\Delta_2)/2\) with directed interval arithmetic, or its equivalent \(T=G-\Delta_2\) test under its stated hypotheses. This does not substitute a bound on the positive current Gram for a lower bound on \(G\), a polarization, or a determinant. One can instead evaluate the original independent-history determinants directly from the simultaneous intervals for \(c,\tau,s\). A narrow Gram-relative width can be checked against a positive lower endpoint of the included Gram row; no unknown signed vacuum is used in the intervals.

The [matched area-scale AP proof](WARD_PADDED_CURRENT_AREA_OVERLAP_AND_RAW_PRESSURE.md) implies the genuine raw full-current Gram \(R(C)=Z_{\rm raw} C(t)\) satisfies \(R(C)/(BQ_\beta)\ge e^{-CV}\) for sufficiently large \(N\). Hence the omitted part is eventually negligible even in current-relative units. For a target relative tolerance \(\varepsilon\ge e^{-aV}\) (fixed \(a\)), fixed confidence, and finite row count, at most \(e^{O(V)}\) independent proposal samples suffice **to reach that width**, as a scale upper bound; it is not a practical \(N=36\) runtime claim or a proved sign margin. A signed determinant may still be zero or much smaller than the Gram. Near-cancellation may make the interval sign inconclusive, and this method by itself provides no sign theorem uniformly in \(N\) or interacting continuum construction.

For direct determinant intervals, if \(\widehat a,\widehat b\) are the estimated two real columns and every scalar row error is at most \(\ell\), the interval radius around their determinant is at most
\[
 \ell(\|\widehat a\|_1+\|\widehat b\|_1)+2\ell^2 .
\]
This is bilinearity plus the two signed alternating entries of the error-error determinant. Thus to resolve a determinant of scale \(\gamma^2\) when both measured columns have scale \(\gamma\), one needs row widths small compared with \(\gamma\), not necessarily with \(\gamma^2\). When one column is much larger, use its actual width/magnitude, and when the alternating cancellation is more severe, retain the resulting larger cost. For an unbiased determinant **point estimate** instead, form \(\det(X_a^{(1)},X_b^{(2)})\) from independent original-proposal histories (then restore the accepted error); do not advertise the same-draw determinant as an unbiased estimator. The interval construction itself does not require this two-sample split: the simultaneous row event already encloses the determinant of the two actual independent-history means.
