# The original fallback predictor: two geometric bounds under the actual tagged law

A conditioned bound on the missing predictor term in [coarse admission mass](hit_stepdata_coarse_admission_mass.md). It uses the authenticated historical [StepData connector and original branch/tag rules](hit_prediction_historical_readback.md), including \(r_{\rm patch}=(J+3)L\) and the actual axial `axisRoute`, rather than a replacement predictor or an unevaluated `.choose`. No probability of the branch classes or physical sign margin is inferred.

## Two legal geometric classes

Write the original fallback connector between coarse sites \(x,y\) at offset \(r\) as \(Y_{xy}(r)=F_x(r)\,T_{xy}(r)\,F_y(r)^{-1}\), with the endpoint frames for the **same** global site tags, and the \(L\)-step fine travel on that coordinate axis. For reverse traversal use the actual inverse bond. The following controls use fundamental group transports/chords and ordinary periodic gauge links, not fermionic seam signs.

1. **Common offset in a coarse plaquette.** If all four bond selectors are on their actual fallback branch and their chosen offsets on those four bonds agree as \(r\), the endpoint frames cancel algebraically at every intermediate vertex. The predicted plaquette is conjugate to the fine \(L\times L\) rectangle at offset \(r\). This works even when the endpoint frame is not axial, provided it is the same frame at the junction for the shared global site tag and matched offset. Tiling the rectangle with elementary plaquettes and using conjugation-invariance plus unitary telescoping gives
\[
 \mathsf c(P(Q))\le L^2\max_{\text{rectangle fine faces}}\mathsf c(P(U)).
\]

2. **Actual axial frames, arbitrary fallback offsets.** If all four selectors are fallback and the actual frame factors appearing in their connectors each equal the source's original axial transports, every connector is itself fine path transport. Each endpoint path has length at most \(4r_{\rm patch}\) in the lifted symmetric offset box. Thus the composite closed loop in a compatible coordinate lift has length at most \(\ell=32r_{\rm patch}+4L\). Order its signed coordinate steps by axis, using adjacent swaps between different axes, then cancel opposite steps within each axis. Each swap compares products differing by a conjugate elementary plaquette (or inverse), so
\[
  \mathsf c(P(Q))\le \binom{\ell}{2}
    \max_{\text{fine faces in the lifted bounding box}}\mathsf c(P(U)).
\]
The bound is conservative. During sorting, the order of the steps on each fixed axis is unchanged, so each intermediate coordinate remains between that axis's original extremal prefix sums. Hence the fine faces may be taken within the bounding coordinate box of the composite path. This requires a closed compatible lift and uses only the actual axial path case. It does not silently substitute `axisRoute` for a minimizer or an average frame.

When several plaquettes are relevant for the inherited coarse mask, certify one of these classes for each, include every fine face used by its invoice, and allow the actual count/area in each plaquette even if different classes are used. Best-branch values, unsynchronized nonaxial fallback, inconsistent lifted closures or unverified site tags stay in the categorical failure event. Triggering fallback by fiat is not a supplier.

## Exact same-tag weighted failure decomposition

Under \(U\) drawn from the original \(|wP_-|/Z_{\rm abs}\) and the original tags, let \(q_{\rm class}\) be the probability any relevant plaquette fails its chosen certified class. For original health threshold \(h_0\) and reserved noise cutoff \(u\) as in the companion note, choose \(\Delta>0\) with \(\mathcal A\,\Delta\le h_0-4u\), where \(\mathcal A\) is a certified maximum of the relevant fine areas above. Then
\[
  q_{\rm pred}(u)\le q_{\rm class}
      +\Pr_{\rm abs}[\exists\text{ invoiced fine face}:
                           \mathsf c(P(U))>\Delta].
\]
Use a fixed safe union of candidate face windows or an actual certified sharper count. Conditional on \(U\) and original site-frame tags, the bond tags have the source predictorMass product. Where all four bonds are in the fallback class, the exact probability of common offset on **that plaquette** is \(\sum_r\prod_{b\in P}\mathrm{weight}_b(r)\) over offsets eligible for all four bond distributions. These probabilities do not multiply across overlapping plaquettes without a proof; a union bound or conditional dependence analysis preserves the same law. When the weights are spread, a common-offset certificate can fail on most tag draws, which is a limitation of the certificate, not proof that actual predicted curvature is large. The axial class avoids charging offset mismatch when its original premises are truly verified.

## What the original fine action pays without changing the contour

For fine Wilson action in the normalization \(w(U)=e^{-\beta_{\rm fine}\sum_P\mathrm{price}(P(U))}\), the fundamental relation is \(\mathrm{price}=\mathsf c^2/2\). If \(Y\) is a fixed safe union of the invoiced fine faces, their failure implies \(\sum_{P\in Y}\mathrm{price}\ge\Delta^2/2\), with no independence needed. For \(0\le\lambda\le\beta_{\rm fine}\) the exact Markov bound is
\[
 \Pr_{\rm abs}(\exists P\in Y: \mathsf c(P(U))>\Delta)
 \le e^{-\lambda\Delta^2/2}
 \frac{Z_{\rm abs}(\beta_{\rm fine};\ \text{coefficients on }Y\text{ reduced by }\lambda)}
      {Z_{\rm abs}(\beta_{\rm fine})}.
\]
The same absolute Pfaffian, regulator and integration contour occur in the partition ratio; the shifted action is only an exact moment bound under the original law, not replacement physical sampling. If this moment is unavailable, the conservative finite bound \(\min(1,e^{-\beta_{\rm fine}\Delta^2/2}(8+\delta)^{6V_{\rm fine}}/Z_{\rm abs})\) uses the original Wilson norm bound and normalized product Haar. It will generally be too expensive; no margin is inferred from it. If the actual fine weight is an interacting effective one rather than this bare Wilson action, verify the corresponding moment on that same weight directly.

This yields a concrete original supplier request: certify the actual fallback/axial tag branch mass at the relevant history, and the same-action fine Wilson moment or a sharper weighted curvature bound on its exact face windows. Combine their sum with the positive original noise-tail invoice and the remaining admission conditions. No class masses, shifted partition ratio, or actual threshold margin are supplied by the historical definitions alone.
