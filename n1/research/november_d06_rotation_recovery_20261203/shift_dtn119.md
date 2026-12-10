# R119: relative complex shifts and joint small DtN corrections at the actual site

Issue #300 / PR #303, D06 original Wilson–Majorana only, human operator Renko6626. Native Dot research, independent AI review required; input PR head 178db8a6d76e5f5fb53ecdfc56bf35755655ca13, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex. Original strict inner negative subpole/all AP, K_cal=1, β=4log N. This lemma uses the independently reviewed actual partial-Gauss pressure and real shift first-moment supplier in partial_gauss119.md and partial_gauss_review119.md. The shift review was initially conditional on that input; the latter independent review now establishes it on the same original admitted calendar. No claim of a global hard estimate for arbitrary long/repeated rational paths; this is a source-relative joint angular/derivative ingredient.

## 1. Both signs of actual scalar shifted ratio, and the sharp small-chord cost

Actual native transfer \(C=vF_\kappa=JJ^*,\ k=K^{1/2}, X=kCk,T=J^*KJ\), physical projector \(\mathcal P\), \(Z=\operatorname{Tr}_{phys}X^N\). At any real stored-link rotation \(g=(g_e)\) denote \(U^g=(g_eU_e)\); write \(\theta_e\in[0,\pi]\) for the angle with \(g_e=\exp(\theta_e L_e)\), \(\|L_e\|_{\mathbb C^2}=1\). Unshifted θ=0; \(u_e=2\sin(\theta_e/2)\) chord. Let \(\mathcal S\) be endpoints of all touched edges, including any ancillary derivative parameters; let \(m=|\mathcal S|\). All constants below depend on fixed compact κ, support count bound \(m\le C_0\beta\), fixed derivative total order bound \(C_0\beta\), and fixed small complex tube, not volume or locations.

The independently proved partial-Gauss trace comparison is the needed input (using the weaker exponential price below; the separate pressure theorem also proves a stronger polynomial price per vertex):
\[
 Z_{\rm out}/Z\le(1+\mathrm{sp})e^{C(1+\beta)m},
\]
where \(P_{\rm out}\) averages all vertices outside \(\mathcal S\). Real (unitary) \(R_g f(U)=f(U^g)\) commutes \(P_{\rm out}\) and k. Actual scalar \(v^g/v\) then obeys
\[
 \nu_T(v^g/v)\le (Z_{\rm out}/Z)^{1/N}e^{C\sum_e \theta_e}.
                                                               \tag{1}
\]
For completeness \(C(U^g)\ge e^{-C\sum\theta_e}(v^g/v) C(U)\) as positive matrices: the nonmagnetic Gaussian J_F ratios from imag_shift118 remain uniformly \(e^{C\sum \theta_e}\) for any real rotations (real gap, integrate single-link bounded Fock+determinant relative derivatives). Inserting at the actual real site is \(k C(U^g)k=R_g X R_g^*\). The normalized trace with physical original end states is bounded by Hölder on the genuine auxiliary P_out space: \(\|X^{N-1}\mathcal P\|_{N/(N-1)}=Z^{(N-1)/N}\), \(R_g X R_g^*\) on P_out has Schatten Nth power \(Z_{\rm out}\). No projection of charged intermediate sectors or auxiliary measure replacing the physical source.

For the inverse ratio use a simultaneous *symmetric finite difference*, which is sharper than a local energy Young bound at large support. At plaquette p, \(t_p(s)=\frac12\operatorname{Tr}U_p(e^{s\theta_e L_e}U_e)\) is a real half trace for real s. Each factor is unitary; inverse links are also true inverse shifts with the generator on the appropriate side and a minus sign. Product derivative twice yields \(\sup_{|s|\le1}|t_p''(s)|\le(\sum_{e\in p}\theta_e)^2=:\Theta_p^2\). The symmetric integral formula implies \(|2t_p(0)-t_p(1)-t_p(-1)|\le\Theta_p^2\) (integral of the triangle weight on [-1,1] equals 1). The actual spatial magnetic \(v=\exp(\beta\sum_p(t_p-1))\) thus satisfies
\[
 v/v^g\le e^{\beta\sum_{p\ {\rm spatial}}\Theta_p^2}\, v^{g^{-1}}/v.
\]
This matches the R116 actual magnetic normalization (four spatial faces per stored link). Consequently both positive scalar expectations are controlled by
\[
 \max(\nu_T(v^g/v),\nu_T(v/v^g))
 \le (Z_{\rm out}/Z)^{1/N} e^{C\sum_e\theta_e+\beta\sum_p\Theta_p^2}. \tag{2}
\]
The actual reference state is T, not its auxiliary pressure. Moreover \(\sum_p\Theta_p^2\le4(\sum_e\theta_e)^2\): for any spatial face, Θ_p≤Σθ, and Σ_pΘ_p=4Σθ. On the proposed joint jump cutoff \(s=\sum_e u_e\le d_0=43/100\), \(\theta_e\le1.01 u_e\), because \(2\sin(1.01u/2)\ge1.01u-(1.01u)^3/24\ge u\) on [0,.43]. Hence the **square-root** scalar norm budget from (2) has exponent at most \(2(1.01)^2\beta s^2\), aside from uniform \(O(1)\) and \(O(\beta m/N)\). Its slope at s=.43 is <.88, leaving margin to the DtN decay .99. This cumulative bound does not assume independent gauge fluctuations or a fixed cluster.

## 2. Weighted imaginary trace, including an actual held noninvariant positive scalar at the base slice

The genuine R118 site MGF site_mgf118.md and weighted version plaquette_mgf118.md have a needed extension for nonnegative scalar W at the real marked spatial slice: W need not itself be gauge invariant, provided its original interpretation is on that slice and its absolute moment is bounded. For small imaginary shift \(R_{iy}\), use matched physical \(\eta_i=J^*k\psi_i/\sqrt{\lambda_i}\) and the genuine imag_shift118 bound on \(J_y^*(J^*)^{-1}\). After scalar commutation,
\[
 \sum_i p_i\|W^{1/2} R_{iy}\eta_i\|^2
 \le (1+\mathrm{sp})e^{C\beta\sum y_e^2+C\sum |y_e|}\mathbb E_{\mu_{\rm abs}} W .
                                                               \tag{3}
\]
The proof is the actual two-adjacent shifted electric kernels in \(Z^{-1}\operatorname{Tr}_{phys}(X^{N-1} R_{iy}kJ W J^*k R_{iy})\). The terminal projection is moved only through the unmarked interval; the imaginary shifts need not preserve it. The weighted scalar mark at the intervening real site does not modify C except by scalar multiplication. The original fixed-history Fock trace equals the native original Pfaffian (field independent factor), the shifted scalar electric kernels have modulus ratios \(e^{\beta(\cosh(y_e)-1)}\) each with the present eigenangle convention. Their absolute product prices only those links. To see the same original real W, fix temporal gauge with base the marked spatial slice: the gauge transformation there is chosen identity. Remove all temporal links except a selected unmarked seam by recursive Haar changes on the remaining time tree (base can be anywhere on the tree). The original spatial link configuration of the base slice is unchanged; W is exactly its original observable there. The terminal holonomy is integrated only at the seam, with original AP and adjoint Fock insertion. The fixed axes of shifted kernels are defined in this frame; their pointwise scalar bound is independent of the frame, so undoing gauge fixing and taking the absolute Pfaffian causes no change in the bound. This proves (3), and also \(\nu_T(W)=\langle W\rangle_{\rm signed}\) with the same base slice for bounded real W by putting y=0 in the exact unshifted trace, not an identity of local gauge-subspace operators. The derivation uses the full-space positive squared norms on original physical end eigenvectors. All analytic translations justified by finite-volume K smoothing and uniform small complex multiplier gap as in R118; W is held at its real slice and not analytically continued.

For W one of the real ratios from (2), the pointwise magnetic trace Lipschitz bound gives \(\sup W\le \exp(C\beta\sum_e\theta_e)\). If \(\sum\theta_e=o(\beta)\) (in particular joint real cutoff, or Cauchy radii below), the actual PR53 negative mass \(O(e^{-c\beta^2})\) gives \(\mathbb E_{\mu_{\rm abs}} W\le\nu_T(W)+\mathrm{sp}\) by splitting the signed numerator into positive/negative parts. This does not invoke the weaker R78 compressed-law TV for an exponential growing roster.

For arbitrary small complex product shifts \(U\mapsto g U\), at each link choose left polar \(g=p\,u\) with \(u\in SU(2)\) and \(p=\exp(i y L)\) positive Hermitian determinant-one, \(|y|\) its angle. Change real Haar variable \(V=U^u\). The pointwise chain for \(J^{-1} R_g J\) factors the ratio \(J(U)^{-1} J(V^p)\) through \(J(V)\). Its nonmagnetic factors cost \(e^{C(\sum\theta+\sum|y|)}\) as above, magnetic real squared ratio at V is one of \(v/v^{u^{-1}}\) or its reciprocal. The remaining imaginary ratio is bounded by imag_shift118 (6). Apply (3), (2) and signed-to-absolute comparison just established. Taking the square root yields a uniform thermal form bound (also for \(J^* R_g J^{-*}\))
\[
 \|J^{-1}R_gJ\|_{T,2}
 \le C \exp\left[
 C\sum_e(\theta_e+|y_e|)+\tfrac12\beta\sum_p\Theta_p^2
 +C\beta\sum_e y_e^2+C(1+\beta)m/N\right].                      \tag{4}
\]
Same proof for the other ratio: reciprocal real and imaginary ratios have already been paid. The norm is weighted squared norm on actual physical eigenvectors, not a sup operator estimate.

## 3. Multi-axis derivative Cauchy about a real shift, uniform in growing support

Take a fixed real base rotation \(g^0\) with \(\sum u_e=s\le d_0\) and insert any ordered product of small complex rotations before/after it with total complex parameter radii \(r_e\) at each edge. Control of product near the base by its operator-norm exponential series implies \(|y_e|\le C r_e\) and real polar part geodesic angle \(\theta_e\le\theta_e^0+C r_e\). More explicitly \(\|g_e-g_e^0\|\le e^{C r_e}-1\), and \(\|g_e^{\pm1}\|\le e^{C r_e}\); the positive polar factor log has norm≤C r_e, real factor differs by ≤C r_e from base and is unitary. For enough small fixed sup r_e, the complex gap remains (use real base uniform gap and small imaginary displacement). This decomposition is used only pointwise for bound, not in the holomorphic dependence of the ordered products.

For any fixed δ>0,
\[
 \sum_p(\Theta_p)^2\le(1+\delta)\sum_p(\Theta_p^0)^2
                       +C_\delta\sum_e r_e^2.
\]
Apply the elementary Young square on each face, then \((\sum_{e\in p}r_e)^2\le4\sum_{e\in p}r_e^2\) and four-face incidence. Put δ=1/50; the coefficient at s≤.43 is \(2(1+.02)(1.01)^2(.43)<.90\). Thus (4) on this polydisk is ≤
\[
 C\exp(.91\,\beta s+C\beta\sum_e r_e^2+C\sum_e r_e+C\beta m/N).
\]
The fixed linear base term \(C\sum\theta^0\le C(.43)\) is absorbed. Let a derivative word have total h_e at link e, with \(H=\sum_e h_e\le C_0\beta\); choose \(r_e=\xi\sqrt{h_e/\beta}\) for h_e>0 and tiny fixed ξ depending on C₀ so max r_e stays in the tube. Then Σr_e≤C√(mH/β)=O(√β)=oβ, so the sign-comparison required in (4) is uniform. For multiple ordered direction blocks \(h_{e,j}\) assign radii \(r_e h_{e,j}/h_e\); pullback composition can be reversed to match the ordered derivative word. Cauchy on finite weighted thermal eigenvector tuples, then monotone convergence, yields the genuine uniform derivative form
\[
 \|J^{-1}(\text{any ordered derivative word with }h_e
     \text{ around } R_{g^0})J\|_{T,2}
  \le C e^{.91\beta s}\prod_{e:h_e>0}(C\sqrt{\beta h_e})^{h_e}.
                                                               \tag{5}
\]
Same for \(J^* (\cdot)J^{-*}\). Here \(e^{C\beta m/N}\le C\) as m=Oβ; the factor \(e^{C H}\) is absorbed into C^H; factorials bounded by \(h_{e,j}^{h_{e,j}}\), so per-link ratio ≤(h_e/r_e)^h_e. These are operator derivatives on the wavefunction, not new gauge measures. Analytic eigenvector tubes, integration over Cauchy circles, and all previous pointwise bounds are at finite cutoff, uniform in the indicated roster. For zero derivatives (5) is the actual real shift norm, with no growing constant. The β powers improve R118's \(β^{1+\alpha}\) and eliminate its subexponential covariance prefactor.

## 4. Joint real DtN correction and physical far removal

Use exact original b_j and massive ball DtN representation R115 trace_dtn_kernel115.md: \(b_e=b_0+\int k_\beta(S)(1-R_S)dHaar(S)\), paired in inversion; central class kernel bound \(k_\beta\le C\beta^{-1}u^{-4}\) for βu≤1 and \(k_\beta\le C_{\epsilon}\beta^3 e^{-(1-\epsilon)\beta u}\) for βu≥1, \(u=2\sin(\theta/2)\). Take \(\epsilon=.01\), use \(d_0=.43\). For a set I of distinct raw links define the joint retained correction
\[
 D_{I,\mathrm{near}}=\int_{\sum_{e\in I}u_e\le d_0}
          \prod_{e\in I} k_\beta(S_e)(1-R_{S_e})\,dS_e .
\]
It is a central operator on each link, commuting with derivatives and K. On I empty take identity. Each inversion preserves the domain. Pair every factor:
\(1-(R_{\exp(\theta L)}+R_{\exp(-\theta L)})/2
=-\frac12\int_{-\theta}^{\theta}(\theta-|t|) R_{\exp(tL)}D_L^2 dt\).
Signs and order exact because distinct links commute; each real base shift after pairing has chord ≤ its original u. Take any additional ordered raw derivatives of order h_e (on touched union), with total \(\sum h_e+2|I|\le C_0\beta\), and set \(m_e'=h_e+2\,1_{e\in I}\). Apply (5) to the literal iterated integral. The angular radial Haar factor ≤C u² du for u≤d0. Then
\[
 \int_{\theta:u\le d_0} k_\beta(S)\theta^2 e^{.91\beta u}dS
      \le C\beta^{-2}
\]
by integrating \(\beta^{-1} u^{-4}\cdot u^2\cdot u^2\) for u≤1/β and \(\beta^3 u^4 e^{-.08\beta u}\) beyond. Extend integration to the product domain for an upper bound; retain the correct paired derivatives and uniform actual thermal norm in (5). This yields
\[
 \|J^{-1}\big[\prod_e \beta^{-h_e}D_e^{h_e}\big]
            D_{I,\mathrm{near}}J\|_{T,2}
  \le C
     \prod_{e:h_e>0}(C\sqrt{m_e'/\beta})^{h_e}
     \prod_{e\in I}(C\,m_e'/\beta).                              \tag{6}
\]
Here within-link word can use arbitrary ordered axes. Pairing ensures absolute L² integral even for arbitrarily small angles. Same adjoint-relative orientation. For bounded h_e each corrected distinct edge costs a genuine small factor, \(O(\beta^{-1/2})\) per derivative and \(O(\beta^{-1})\) per b−b0 jump. No fixed factor per *unmodified* support edge. This is an estimate of a central pure derivative/jump word; a path polynomial coefficient, J-dressed Fock ratio and distant commutator must be kept and separately verified. It is not itself the full K conjugation.

The complementary joint total-chord domain \(\sum_{e\in I}u_e>d_0\) admits a **midpoint spin-block** small bound. Pair inversions as above but estimate each fixed spin j_e using the unitary one-link representation, \(\|1-(R_S+R_S^{-1})/2\|_{j}\le C \theta^2 j_e^2\). Extract \(e^{-.95\beta d_0}\) from the integral using \(e^{.95\beta\sum u}\) and leave the remaining medium kernel exponent \(-.04\beta u\) (small angles only a fixed factor). Global \(\theta^2\le C u^2\) on [0,π], radial normalized Haar ≤C u² du. Therefore for simultaneous spin tuple j,
\[
 \|D_{I,\mathrm{far}}\Pi_j\|
    \le C^{|I|} e^{-(.95)(.43)\beta}
                   \prod_{e\in I}j_e^2/\beta^2.                 \tag{7}
\]
This operator central; it commutes k, ordinary derivatives and all irrelevant links. The bare scalar tail exponent .4085β has square \(N^{-3.268}\) on the calendar, enough at W≥1/N **if** the true mixed spin/path derivative cost after midpoint half conjugation is paid without a factor N and with per-anchor uniform polyβ. Equation (7) explicitly isolates those spin powers; no claim they are already bounded for a double-long growing coefficient. For bounded-order per-link corrected path expansion, genuine R117 mixed Abel and midpoint joint character MGF allow these polynomial weights with the \(O(\beta^{-1})\) small factor on corrected edges (a separate path lane integrates this). Retained and omitted operators are defined on smooth finite-volume core; central radial joint cutoffs preserve gauge covariance. The whole exact inverse-electric rational multiplier is not put on that domain.

This is a joint shift/derivative supplier and quantitative DtN correction bound, not a hard E14/D06 theorem; the literal V mixed long paths and original site-relative commutator with coefficients still require actual proof. No score, G, tuned mass or continuum claim.


## 5. Native finite replay

Author replayed strict Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true ShiftDtn119.lean` (absolute file from the native audit environment): eleven finite declarations, only standard propext, Classical.choice, Quot.sound, no sorryAx. `python3 -I -B r119_research/verify_shift_dtn119.py` exited 0: 648 exact rational simultaneous symmetric plaquette controls, 56 weighted noninvariant W two-cut/projector trace checks, 400 exact paired unitary spin controls, 416 chord/radius/far budgets. This proves finite algebra and checks the numerical margin, not Lean formalization of original measure, Pfaffian, DtN PDE or continuum. Independent review separately attributed.
