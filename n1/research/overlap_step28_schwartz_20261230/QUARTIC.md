# Uniform fourth-order Taylor control inside the logarithmic band

[Translated phase](RECENTER.md) · [Exponential moments](EXPONENTIAL.md) · [Proof checker](VERIFY.md)

Write \(n=N^2\), \(d=n^2\), \(P_0=\int e^{-V(u)}\,du\) and
\(C(X)=\prod_f c(U_f(X))\). Use the fixed free cube of a
[`Setup`](ChargeLimit/SealSetup.lean) throughout. With the continued
phase of [RECENTER](RECENTER.md), put
\[
 H(X,u)=e^{-\Phi_\beta(X,u)} C(X+Eu),\qquad
 Z(X)=P_0^{-1}\int H(X,u)\,du.
\]
Define the continuous bilinear form
\[
 B(U,W)=-\frac{\int D_X^2 H(0,u)[U,W]\,du}{2P_0 Z(0)} .
\]
The denominator includes the retained cutoff mass. In Lean these are
[`layer`](ChargeLimit/LayerWeight.lean),
[`surface` and `curvature`](ChargeLimit/LayerForm.lean) and
[`layerForm`](ChargeLimit/LayerExpansion.lean).

**Theorem.** [`Setup.expansion`](ChargeLimit/LayerUniform.lean) gives
\(C_*,\delta,M>0\) such that, for \(N\ge2,\ \beta\ge C_*\log N\),
\(Z(0)\ge1/2\), and for every \(\|Y\|_\infty\le1\) reversed by
the fixed color half-turn and every \(|t|n\le\delta\),
\[
 |B(Y,Y)|\le M d,\qquad Z(tY)/Z(0)\ge1/2,\qquad
 \left|-\log\frac{Z(tY)}{Z(0)}-t^2 B(Y,Y)\right|\le M d^2 t^4 .
\]
The constants can depend on the fixed setup. The estimates have no
upper restriction on \(\beta\).

## Proof guide

1. On the segment use the first derivative at zero, plus a Hessian
   bound times the distance traveled. This bounds the first derivative
   by \(K k\), where \(k=n+|F_Y|+D/n\). Derivatives of orders two to
   four have size at most \(K D\le K k^2\).
   [`PhaseBound.weight`](ChargeLimit/SegmentPhase.lean) gives
   exponential control relative to the true vacuum density.
2. For the product cutoff use derivative scale zero wherever the
   translated field is in the plateau. Outside the smaller cube its
   scale can be as large as a constant times \(d\).
   [`CutBound.scale`](ChargeLimit/SegmentPlateau.lean) uses the
   continuous majorant from [EXPONENTIAL](EXPONENTIAL.md) for both.
3. [`PhaseBound.taylor`](ChargeLimit/LayerBound.lean) applies the
   scalar Lagrange remainder to the two values at \(\pm t\). The odd
   terms cancel. The same positive majorant controls the second
   derivative at zero with two fewer powers of \(n\), since
   \(J\ge n\).
4. Simultaneous color reflection gives \(Z(tY)=Z(-tY)\). Integrate
   the pointwise inequalities, using the exact bilinear coefficient.
   [`Scores.taylor`](ChargeLimit/LayerEstimate.lean) gives a fourth-order
   bound before taking logs. The [scalar logarithm lemma](ChargeLimit/LayerLog.lean)
   uses the two explicit lower bounds to control the remaining error.

This is a real-variable statement on a finite-dimensional cube.
The ambient extension subtracts \(DS(X)[Eu]\). It coincides with the
desired subtracted marginal only on a stationary section where that
functional vanishes, after accounting for the fixed normalization.
