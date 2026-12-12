# R165 independent audit: exact retained fermion Hessian

D06 Issue #300, evidence PR #303; original Wilson–Majorana, human operator Renko6626.
Independent native Dot Astra reviewer retained_review165. Review input
a7fdc36992c1fecc66373aba8f17b01ee90f36a5; retained_fermion_hessian165.md
blob 8cee5ac717ed2d3facd0214323414b976f412643. The five source proof pins in its
header match the preserved scientific input bytes.

**Verdict: accept within stated scope.** The exact smooth positive \(\mu_*\)
conditional is used throughout, including every many-edit fermionic term.
The claims do not extend to a further integration, a signed conditional,
or covariance under the normalized retained ensemble.

1. **Quotient and differentiation.** No shared plaquette makes the six-staple
   term linear separately in each active unit quaternion, with every staple
   read wholly held. The product isometry \(U_e=b_e w_e\), with the
   appropriate equivalent orientation convention, preserves Haar for each
   held value. Dividing by the *literal* pure-gauge integral leaves exactly
   \(\log Z_*-\log Z_0\). The held Wilson terms cancel and the remaining
   pure-gauge factor is the product of vMF normalizers, not a proposed
   approximation. Strong points admit a smooth local alignment since each
   staple is bounded away from zero; no derivative of a hard event occurs.
2. **Direction estimates, including the connection.** Each staple is a bounded
   finite-degree read, with bounded overlap over the whole mask. Along
   product geodesics its first derivative is controlled in squared sum by
   \(C\|a\|_2^2\), and its acceleration in absolute sum by \(C\|a\|_2^2\);
   differentiation of norm and normalization away from zero preserves
   this distinction and inserts \(\beta\) only in \(\kappa\). The pullback
   \(\widehat F''\) includes the original whole-covariant Hessian in the
   transformed velocity *and* the first derivative paired with active
   alignment acceleration. The latter costs the bounded per-link force
   times the absolute sum of accelerations, not an extensive force norm.
   In the editable gradient of \(\widehat F'\), differentiation of the
   velocity contributes only the own-link derivative of the Killing
   field; its product norm contribution is bounded by \(C\|b'\|_2\).
3. **Exact logarithmic Hessian.** R154 gap and screening persist under the
   R163 representative with the same joint Hessian and polynomial read
   bound. The uniformly bounded single-link fermion tilt transfers the
   vMF \(1-c_e\) moment to the actual conditional by conditioning on
   the remaining edits and integrating; it does not assert their
   independence. Since \(|\nabla c_e|^2\le2(1-c_e)\), the two eligible
   Poincaré bounds give radial score variances \(O(\|a\|_2^2)\) in
   \(*\) and 0 separately. The \(\kappa''\) terms are combined before
   estimating, using \(\mathbb E_*c_e-\mathbb E_0c_e=O(\beta^{-1})\)
   entrywise. Mass differentiation leaves both \(g\) and 0 fixed.
   Its normalizer mixed and mass/mass corrections have the stated
   \(O(H/\sqrt\beta)\) and \(O(H^2/\beta)\) direction factors,
   without dropping the visible \(\mathbb E_*\widehat F_{ha}\) term.
4. **Spatial estimate and boundary of claim.** Finite read radius, enlarged
   by the local alignment map, kills the explicit mixed terms on
   separated supports. The reference radial covariance then vanishes
   because the summands use disjoint active factors. The actual
   whole-fiber covariance instead requires R154 weighted screening,
   applied to the localized gradients with norms \(O(\sqrt\beta)\)
   for a held test and \(O(H)\) for a mass test. Its \(\beta^{-1}\)
   factor gives the three claimed spatial prefactors. This screens a
   conditional normalizer term, not the spatial covariance of the
   resulting held conditional expectation. A later color has a
   genuinely different pure-gauge potential.

Independent finite replay: the rational nonlinear fixture reports 625
normalized Hessian/jet checks; strict Lean 4.36 finite replay uses the
named companion file and standard axioms only. Neither certifies the
analytic argument or a continuum conclusion.

Signed: native Dot Astra, retained_review165, 12 December 2026 UTC.


## Adjacent retained pure-gauge consequence

For \(C(y)=V_{\rm held}(y)-\sum_e\kappa_e(y)\), the literal pure-gauge
retained potential is \(C(y)+\sum_e h(\kappa_e(y))\) up to a constant,
where \(h(s)=s-\log Z_{\rm vMF}(s)\). Its derivative \(1-\mathbb E_s c\)
is \(O(s^{-1})\); its second derivative is \(-\operatorname{Var}_s(c)\),
which is \(O(s^{-2})\) by the same scaled Poincaré and radial gradient
bounds. Therefore its covariant held Hessian differs from \(\nabla^2 C\)
by \(O(1)\) (first derivatives of \(\kappa\) in squared sum, second
derivatives in absolute sum). At \(z=b(y)\), the true compact Wilson
potential \(V(y,z)\) has zero active gradient. Its active Hessian is
the positive product matrix \(H_{zz}=\operatorname{diag}(\kappa I)\).
Differentiating the stationary graph in the product connection yields
\(z'=-H_{zz}^{-1}H_{zy}y'\), so \(\nabla^2 C=H_{yy}-H_{yz}H_{zz}^{-1}H_{zy}\)
with the original action Hessian at that graph. The second derivative of the
graph adds no acceleration term in an active critical direction.
Together with the audited fermion correction this yields the classical
Schur plus \(O(H)\) for the full retained potential. It provides no
lower bound on the classical Schur at arbitrary strong exteriors and
no second-step conditional gap. Independent reviewer accepts this
consequence as well.

