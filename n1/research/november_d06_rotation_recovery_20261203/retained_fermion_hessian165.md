# R165: strong dense decimation preserves the small actual fermion-source Hessian

Original Wilson–Majorana D06 Issue #300 / evidence PR #303. Human operator Renko6626, native ChatGPT GPT-6 Astra source lane native_source165. Input a7fdc36992c1fecc66373aba8f17b01ee90f36a5, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the actual smooth positive R163 representative \(\mu_*\), with its gap-matched spectrum, original homogeneous strict inner all-AP law and admitted small real mass profiles. Source pins: one_link_jets163.md a65631730c0fe801cf40fe9d367464f24b5775e3 (same whole joint mass/link Hessian), mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c (strong gap and spatial screening), clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 §1–2, mask_endpoint154.md a7e82451d07c5a50dfbaabe18e196b0ec49ee563 (endpoint mode alignment), smooth_representative_heat163.md de6791cd3480e801ab16c83f3c9f67351a3a2f61 (unmarked original law only). The complete signed-source estimate available in main 64c71169bc8e64d511c79e6a0814c296cbf57b78 uses a different comparison and thermal seam; no such hypotheses are imported.

**Result.** Exactly integrate a whole no-shared-plaquette mask \(S\), writing its retained unnormalized law as the literal pure-gauge marginal times \(e^{F_{\rm eff}}\). At every strong held exterior the entire induced fermion correction \(F_{\rm eff}\) has simultaneous real mass/held-link Hessian operator norm \(O((1+\log\beta)^2)\), dimension-free. Its mass/held-link normalizer correction is \(O(H/\sqrt\beta)\), and mass/mass correction \(O(H^2/\beta)\), with \(H=C(1+\log\beta)^2\) and Euclidean direction norms. Both enjoy true exponential separation on divergent retained-coordinate supports. This retains the literal mass-source prediction and its induced Hessian under one actual extensive decimation. It is neither a second conditional gap nor a control of covariance of the retained means under the retained law.

## 1. Exact pure-gauge/fermion factor after integration

Let \(y\) be all held links; \(B_e(y)\) is the six-staple quaternion sum for \(e\in S\), which reads only \(y\). Take \(b_e=B_e/|B_e|\), \(\kappa_e=\beta|B_e|\), with \(3/8\le |B_e|\le6\), and make the exact product Haar isometry \(U_e=b_e w_e\) (using the other invariant multiplication convention if required by the staple orientation). With \(c_e=\Re w_e\), all pure-gauge dependence on editable variables is \(g=\sum_e \kappa_e c_e\); all remaining pure-gauge terms are held and cancel in the relative correction
\[
 F_{\rm eff}(v,y)= \log\int e^{g(y,w)+\widehat F(v,y,w)}dw
                     -\log\int e^{g(y,w)}dw,\qquad
 \widehat F(v,y,w)=F_*(v,y,(b_e(y)w_e)_e).
\]
Thus the retained action is unchanged in the sense of exact integration, with pure-gauge marginal the literal held Wilson factor times \(\prod_e Z_{\rm vMF}(\kappa_e)\). Let 0 denote its editable reference law at fixed \(y\), and * the full actual editable law, not a product. Their expectation symbols below always normalize the entire corresponding fiber.

Consider linear mass direction \(h\) and product-geodesic held direction \(a\) through an admitted base point; write \(M=\|(h,a)\|_2\). For derivative estimates only a neighborhood within \(|B_e|\ge c>0\) is used, which always exists on the finite torus at a strong point. Entries of each \(B_e\) are six products of three unit factors, and each held link appears in only boundedly many such terms. Differentiating products twice and the smooth maps norm/normalization away from zero gives
\[
 \|b'\|_2+\beta^{-1}\|\kappa'\|_2\le C\|a\|_2,\qquad
 \sum_e(|b_e''|+\beta^{-1}|\kappa_e''|)\le C\|a\|_2^2.
\]
Primes on \(b\) are ambient quaternion derivatives; covariant acceleration of each active curve \(b_e w_e\) is no larger in norm than its ambient acceleration. The full R134/R163 Hessian and O(1) true per-link force therefore give \(|\widehat F''|\le CHM^2\). For the editable gradient of the first derivative use that the extra active velocity at \(b_ew_e\) is the Killing field \(U\mapsto (\dot b_e b_e^{-1})U\), with derivative along its own block bounded by \(C|b'_e|\). Differentiating this velocity and the complete \(F_*\) derivative gives \(\|\nabla_w \widehat F'\|_2\le CHM\) pointwise, not a sum of per-entry Hessians.

## 2. The radial covariance avoids the large gauge Hessian

R154's true conditional Poincare gap \(c\beta\) persists for *, and the pure vMF product 0 has the same order. In both cases, the one-link marginal has \(\mathbb E(1-c_e)\le C/\beta\): for * use its uniformly bounded single-link determinant tilt at each conditioning, then integrate; for 0 this is the direct vMF moment. Also \(|\nabla c_e|^2=1-c_e^2\le2(1-c_e)\). Thus, with no independence assumption for *,
\[
 \operatorname{Var}_{*,0}(g')\le
 C\beta^{-1}\sum_e(\kappa'_e)^2\mathbb E_{*,0}|\nabla c_e|^2
 \le C\|a\|_2^2,\qquad
 \operatorname{Var}_*(\widehat F')\le CH^2 M^2/\beta.
\]
Writing exact logarithmic second derivatives gives
\[
 F_{\rm eff}''-\mathbb E_*\widehat F''
 =\sum_e \kappa_e''(\mathbb E_*c_e-\mathbb E_0 c_e)
    +\operatorname{Var}_*(g'+\widehat F')-\operatorname{Var}_0(g').
\]
The first term costs \(C\|a\|_2^2\) by the \(\ell^1\) derivative estimate and the centered radial mean bounds. The rest are bounded by the same radial and trace fluctuation estimates and Cauchy. Thus the entire defect here is bounded by \(C(\|a\|_2+H M/\sqrt\beta)^2\), and \(|F_{\rm eff}''|\le CH M^2\) for large \(\beta\). Polarization gives the joint Hessian claim. No determinant action or exponential moment on an extensive cluster has been bounded by its supremum.

With pure mass direction \(h\), \(\widehat F_h=q_h\) is the literal mass source derivative at the transformed gauge configuration and \(g_h=0\), so \(\partial_h F_{\rm eff}=\mathbb E_*q_h\). In the two mixed directions \(h,a\) the base-coordinate formula is
\[
 \partial_a\partial_h F_{\rm eff}
   =\mathbb E_*\widehat F_{ha}
      +\operatorname{Cov}_*(q_h,g_a+\widehat F_a).
\]
The covariance costs \(C (H/\sqrt\beta)(1+H/\sqrt\beta)\|h\|_2\|a\|_2\); for two mass directions use \(CH^2\beta^{-1}\|h\|_2\|k\|_2\). The visible term \(\mathbb E_*\widehat F_{ha}\) includes the chart tangent velocity; treating it as an unaligned ambient link derivative would lose an actual contact. These are local real mass profile derivatives of the retained source with the intended same normalization.

## 3. Quasilocal operator, and limitation

For two held/mass directions whose physical supports have distance \(D>CR\), the explicit mixed derivative terms \(\widehat F_{12}\) and \(g_{12}\) vanish exactly, since \(R=O(\beta^2\log\beta)\) dominates the finite complete trace and alignment reads. The reference radial covariance also vanishes by independent editable factors. The editable gradients of actual scores have supports only in their respective \(CR\) neighborhoods and L2 norms \(C[\sqrt\beta\|a\|_2+H\|(h,a)\|_2]\), using the proved radial gradient bound. Apply the same actual R154 weighted Poisson covariance estimate. The resulting mixed Hessian between separated held-link directions is \(C e^{-t_*(D-CR)}\|a\|\|a'\|\), between mass/held directions \(C H\beta^{-1/2}e^{-t_*(D-CR)}\|h\|\|a\|\), and between mass directions \(C H^2\beta^{-1} e^{-t_*(D-CR)}\|h\|\|k\|\). Here \(t_*\ge c/\beta^2\) on the native calendar, and constants include fixed dilation of the supports. This is an operator statement (not an absolute row sum). All statements hold on the open strong branch, including finite fixed collars; no differentiation of a hard event is used.

Thus the first exact effective fermion correction cannot by itself generate an O(β) extensive Hessian, even though the induced gauge potential is nonproduct and the matched raw conditionals are far in TV. For a next-color comparison one still has to control the **actual induced pure-gauge vMF length potential** and the distribution of the retained exterior, or construct a source-sensitive endpoint/signed cancellation. The separated normalizer term is not the long-range covariance of \(\mathbb E_*q_x\) in that retained ensemble. No first-band closure, signed/time-marked derivative transfer, or D06/G/score claim.
