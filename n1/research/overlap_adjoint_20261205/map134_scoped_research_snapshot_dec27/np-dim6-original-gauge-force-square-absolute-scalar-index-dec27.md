# Exact original finite gauge-force-square scalar identity and index obstruction to the dim6 EOM witness

Signed /root/np_coefficient_rg, Dec27. Companion native uncentered high Ward shell and ordinary dimension6 X6/Y6 coefficients. No score or nonzero condensate assertion.

## 1. Undivided twice-Haar identity

Use original Ward20 blob b329e53892664337843c780a5750c964309e57af, §§1–2, and Contacts blob 02e29204efe6f5ff3735143eb36d3046fb870056 §2. At original mass zero and with all-axis AP as in the actual common regulator, let
\[
 G(U)=\prod_p W_\beta(U_p),\qquad A(U,\lambda)=\tfrac12\lambda^TC D(U)\lambda,\quad
 Z=\int dU\,G(U)\int d\lambda\,e^A>0.
\]
Use the **raw** Berezin variables and positive exponent, not an individually centered product. Let \(L_i=\mathcal X_\nu^a(x)\) be the real sum of the outgoing and transported incoming link derivatives of Ward20(2), with \(i=(x,\nu,a)\), exactly the vector in Contacts §2. It is divergence-free for Haar (the derivative of the transported coefficient contracted with its generating color gives the repeated structure constant zero, as in Contacts). Its coefficients may depend on links. Keep that dependence when differentiating twice. Define polynomial insertions
\[
 V_i=L_iA=\tfrac12\lambda^T C(L_iD)\lambda,\qquad W_i=L_iV_i=\tfrac12\lambda^T C(L_i^2D)\lambda .
\]
Because \(V_i\) is even, \(L_i^2 e^A=(V_i^2+W_i)e^A\) in the complete finite exterior algebra; no ordering convention changes.

All plaquette weights are smooth with support in the open kernel-gap collar, Ward20(4). The original weight and its derivatives extend by zero; the overlap all-order smoothness follows from the same gapped sign functional calculus as Contacts §4. Thus with integration by parts on the compact Haar group, first at a fixed cutoff and period,
\[
 Z\,\omega(V_i^2+W_i)=\int dU\,G\, L_i^2\operatorname{Pf}(CD)
                  =\int dU\,(L_i^2G)\operatorname{Pf}(CD).
\]
This is exact at all ranks and includes the actual collar Hessian, not solely the Wilson action. In particular
\[
 \boxed{\omega(V_i^2)=\frac1Z\int (L_i^2G)\operatorname{Pf}(CD)\,dU-\omega(W_i).}
\]
One may insert a fixed real smearing \(f(a_Nx)\) and sum over \(x,\nu,a\) without changing the identity. Gauge covariance at the site gives a neutral scalar full color-direction sum. Away from zeros one could write \(L_i^2G/G=(L_i\log G)^2+L_i^2\log G\), but the displayed identity uses only the undivided differentiated weight and does not assign a product of gauge scores at a vanishing collar. For distinct divergence-free vectors the symmetric second derivative gives the analogous exact polarization: \((L_iL_j+L_jL_i)e^A/2=e^A(V_iV_j+W_{ij})\) with \(W_{ij}=(L_iL_j+L_jL_i)A/2\), then twice Haar IBP yields the symmetrized \(G\) derivative. No commutation of the two noncommuting link fields is assumed.

The source is exactly the original mass-zero vacuum, no deformation, no sector normalization, no conditional-law refit. Ordinary auxiliary blocked draws may be integrated out for this microscopic gauge/fermion source; if a measured auxiliary word is inserted then its derivatives must also be included and this particular no-spectator identity no longer applies. Gauge-fixed formal determinants are not used.

## 2. Exact centered conversion and nonzero-index sector exclusion for this source

Words blob 72170af7001bbbb355ebe1409d7f09eb4df5b1f1, (2)–(3), applies to each COMPLETE polynomial above. In particular \(V_i^2\) is a raw four-letter polynomial and its centered conversion includes all pair and double-deletion \(C^{-1}\) contributions. It is not a product of separately centered bilinears. The field-order phases are \(i^4=+1\) for four slots and \(i^2=-1\) for two; multiplying by the fixed constant half-form is independent of links, so its derivatives commute with the above complete polynomial source identity. One can therefore use the exact old centered source machinery if all one- and zero-pair contact rows are retained.

Consider any smooth admitted gauge configuration in an open index component with \(|\nu|\ge4\). The index is locally constant by the kernel gap, the overlap \(D\) has at least \(|\nu|\) null slots, and \(\operatorname{Pf}(CD)\) is identically zero in the component. Every raw degree-two coefficient (including \(W_i\)) vanishes by the exact saturation criterion (Words (5), Ward20 §3), regardless of the matrix entries of \(L_i^2D\). Therefore at each such configuration,
\[
 0=L_i^2\operatorname{Pf}(CD)=\int d\lambda\,e^A(V_i^2+W_i),\qquad
 \int d\lambda\,e^A V_i^2=0.
\]
The same argument gives \(\int e^A V_iV_j=0\) for polarized two variations. This is exact beyond a naive integer selection of the raw current-square polynomial: even an individual nominally saturating four-slot part can only contribute in the complete derivative combination if it survives the identity. It does not claim every four-letter polynomial is zero at \(|\nu|=4\), nor does it rule out charged mass-source saturation.

On the current original trivial-center fixed-cap torus where the later exact index-four divisibility theorem has been accepted, every nonzero index is such a component. Hence this gauge-EOM-square scalar comparator is supported entirely on the index-zero sector, before gauge integration. Index-zero accidental kernel strata are not discarded; minors, rather than inverses, cover them. This supplies an exact obstruction to extracting a nonzero dimension6 neutral EOM-square VEV from the already constructed index-four saturated mass examples. The genuine neutral sector dynamics remains unrestricted.

## 3. Smooth classical normalization and exact missing renormalized scalar

The canonical ordinary companion uses \(J_\nu^a=\frac12 f^{abc}\lambda_\mathrm{can}^{bT}C\gamma_\nu\lambda_\mathrm{can}^c\), the positive fermion exponent, and the gauge equation \(\sum_\mu D_\mu F_{\mu\nu}^a=g J_\nu^a\). In the smooth weak chart each link \(\exp(g a A_\nu)\) has additive derivative \(A_\nu\mapsto A_\nu+\theta T_a/(g a)\) to first order; the ordinary physical action varies \(-gJ_\nu^a\) in this convention (adjoint color \(f^{acb}=-f^{abc}\)). The free overlap slope \(D=a\,\gamma D_\mathrm{can}/2+O(a^2)\) and \(\lambda_\mathrm{lat}=\sqrt2 a^{3/2}\lambda_\mathrm{can}\) yield the canonical positive exponent \(\frac12\int\lambda_\mathrm{can}^TC\gamma D_\mathrm{can}\lambda_\mathrm{can}\). One ordinary link derivative of its lattice quadratic action thus has leading \(-a^3 J_\nu^a\), since it occupies one oriented bond volume \(a^4\). The two incident derivatives in the site force add at a common smooth site; transport of the second color index has identity leading symbol. Therefore
\[
 V_\nu^a(x)/(2a^3)\longrightarrow -J_\nu^a(x)
\]
in the literal leading smooth Taylor symbol with physical normalization, not a uniform random-gauge or quantum operator limit. The sign disappears on squaring. The exact canonical Fierz identity from the companion X6 note is \(J_\nu^aJ_\nu^a=-2X_6\), with complete summed \(\nu,a\). Thus \(-\sum_{\nu,a}V_\nu^a(x)^2/(8a^6)\) is a natural original bare scalar source with classical dimension6 projection \(X_6\), retaining the overlap current rather than replacing it by a local formal current on rough fields.

At finite cutoff its **actual** uncentered scalar value is therefore the normalized original Hessian-minus-seagull difference
\[
 -\frac{1}{8a^6}\sum_{\nu,a}
  \left\{\frac1Z\int (L_{\nu,a}^2G)\operatorname{Pf}(CD)\,dU-\omega(W_{\nu,a})\right\}.
\]
This is a concrete next source supplier for the dimension6 scalar, complementary to the high \(q\Psi\) shell identity. It can in principle be evaluated through the original absolute scalar source extraction. It is not an automatic physical condensate: the proposed bare force-square requires the complete actual dimension≤6 compact projection and an absolute fixed-reference normalization, including center/deletion, lower scalar reads and quantum EOM mixing. Neither the tree symbol nor the already accepted low current Ward supplies this. In particular the finite difference is dominated by ordinary UV self-contractions in generic weak fields; one cannot use its positivity or magnitude as a vacuum finite-part estimate.

There is also no positivity theorem for the right side. Pfaffian positivity on the vacuum density does not imply a sign for \(L_i^2G\), nor for the fermion seagull \(W_i\); even on the interior this is gauge score square **plus** its derivative minus the seagull. As a purely algebraic countertest of any proposed general sign argument, on a single periodic angular variable let \(G=e^{c\cos\theta}\) and \(P=e^{d\cos\theta}\) be smooth strictly positive weights. Then \(\int G''P=-\int G'P'=-cd\int \sin^2\theta\,GP\); this changes sign as d changes sign. This is not an actual SU(2) gauge ensemble counterexample, only a demonstration that Haar integration and positivity alone cannot decide the Hessian sign. The true fixed-source renormalized difference is still more delicate. No intrinsic nonzero flat effect is established.
