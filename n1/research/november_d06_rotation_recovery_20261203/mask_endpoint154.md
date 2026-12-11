# R154 root extension: endpoint-local retained pressure after dense mask integration

D06 Issue #300, PR #303, human Renko6626, native Dot mathematical derivation. Work input 395430579e27ec68935975a23ded3dedcdd1e9de; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same original Wilson–Majorana strict subpole, real fixed native source cube, all-AP, β=4 log N. Uses the actual R134 finite-range positive representative, not a new fermion action or overlap measure. Inputs: clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 §§1–3, center_quotient_covariant_transport.md cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §1, patch_mesh153.md 45f31d74ee7f00ca84511ad493a2156c4ccb9a44, and the separately derived and audited R154 mask-gap/screening and mesh-entropy notes. The calculations below apply to the proof class of that actual screening argument (not to an arbitrary Gibbs law). No Codex, score or G change.

**Claim.** Fix any deterministic mask S with no two of its links in one plaquette, including maximal quarter-density masks. Given two arbitrarily different *strong-staple* exteriors y,y' (every edited-coordinate Wilson gauge staple satisfies |B_e|≥3/8 at each endpoint), assume the changed exterior links D are at distance L from the full read K of an actual smooth test f, which can be the clipped mass pressure derivative or a fixed complete local marked reader, including all its coefficients. Then the **normalized** actual masked means differ by
$$
 \big|E_{P_y} f_y-E_{P_{y'}} f_{y'}\big|
 \le C (1+t_*^{-1})^2 |K_S|^{1/2} M_f\,
    e^{-t_*(L-C R)_+/2},\qquad t_*=\frac{c\log(\beta/H_\beta)}{R}.
$$
Here R dominates the full R134 finite read radius, \(H_\beta=C(1+\log\beta)^2\) is its link Hessian norm bound, \(K_S\) the editable coordinate support of the reader, and \(M_f=\sup\|\nabla_S f\|\) in the common coordinate normalization. The displayed estimate is asserted for L>CR so that the endpoint reader is literally unchanged after the aligning maps. Up to increasing the constant, the natural case \(K_S=\varnothing\) then has exactly zero difference. The number of arbitrarily changed retained links and the total mask size do not enter. The estimate is local dependence of a conditional predictor, not decay of its covariance in the retained law.

## 1. Align the actual single-site gauge potentials at the two endpoints

Let \(P_y\) be the conditional on editable links at the fixed exterior. In unit-quaternion S³ coordinates its actual density relative to product Haar is proportional to
$$
 \exp\left(\sum_{i\in S}\beta\langle B_i(y),u_i\rangle+F_c(y,u)\right).
$$
This exact identity uses only one editable link per physical plaquette; all crossed adjoint closed words are still present in \(F_c\). No conditional cut in the hopping stencil. For each i independently, choose a rotation \(T_i\in SO(4)\) of the real quaternion coordinates sending \(B_i(y)/|B_i(y)|\) to \(B_i(y')/|B_i(y')|\). When \(B_i(y)=B_i(y')\) choose the identity. Such a rotation always exists; no regular chart or smooth dependence on these endpoint data is required. Unit spherical Haar is rotation invariant. This is only a reference change of variables on editable coordinates, not a site gauge transformation. With \(T=\prod_i T_i\), the \(y'\) endpoint law pulled back by T has the same separate gauge modes as the \(y\) endpoint. If i's Wilson star does not touch D then \(T_i=I\). At equal held data and unchanged editable coordinates in the finite read of f, \(f_{y'}(Tu)=f_y(u)\) exactly. This uses \(L>CR\), including the fixed-width Wilson star.

For \(0\le s\le1\) take the *convex interpolation of actual log densities in these coordinates*, not of links or original signed partition functions. The Wilson part in coordinate i is exactly a single spherical field with strength
$$
 \lambda_i(s)=\beta\big[(1-s)|B_i(y)|+s|B_i(y')|\big]\ge 3\beta/8 .
$$
The fermion part is \((1-s) F_c(y,u)+s F_c(y',Tu)\). Product isometry preserves the pointwise whole operator Hessian bound and each single-link oscillation bound; convexity preserves both. Its off-diagonal Hessian has the same coordinate range R. All hypotheses in the R154 weighted Bochner proof hold uniformly in s, even though the interpolating probability need not come from an actual Wilson background. This explicitly avoids requiring a path of retained fields on which every staple is strong or an original Pfaffian is nonzero.

## 2. Normalizer-safe endpoint estimate

Let \(\Delta\ell\) be the endpoint log-density difference in these common coordinates, with arbitrary exterior constants. Its editable derivative is bounded per coordinate by \(C\beta\): the Wilson linear terms have strengths at most \(6\beta\), and each Majorana single-link mark is O(1) on all fields (R134 §1). Moreover \(\nabla_i\Delta\ell\) vanishes unless i is in the \(CR\)-neighborhood of D. Indeed the distinct endpoint inputs to any term are only changed retained links or editable links touched by a rotated Wilson star. In any differentiated finite-range word reading none of these, both evaluations coincide; a derivative cannot enlarge the closed-word read profile. This is a statement about the editable gradient, so arbitrary pure-exterior constants and their total volume are harmless.

Differentiate the actual normalized interpolating mean: \(\partial_s E_s f=\operatorname{Cov}_s(f,\Delta\ell)\). Let \(u_f\) solve the centered conditional Poisson equation with right hand side \(f-E_s f\). The R154 weighted Poisson estimate gives
$$
 \|w\nabla_S u_f\|_{L^2(P_s)}\le C\beta^{-1}\|\nabla_S f\|_{L^2(P_s)},
 \qquad w_i=\exp[t_* d(i,K_S)] .
$$
The distance between support of \(\nabla\Delta\ell\) and \(K_S\) is at least \(L-CR\), with constants enlarged for the stored-base convention. Pair \(w\nabla_S u_f\) with \(w^{-1}\nabla_S\Delta\ell\). The latter norm is bounded by
$$
 C\beta \left(\sum_{i:\,d(i,K_S)\ge L-CR} e^{-2t_*d(i,K_S)}\right)^{1/2}
 \le C\beta |K_S|^{1/2}(1+t_*^{-1})^2 e^{-t_*(L-CR)_+/2}.
$$
For the last step factor one exponential at the indicated minimum distance and sum the residual over the actual four-dimensional periodic lattice, with at most four stored links per base; \(\exp[-t d(i,K_S)]\le\sum_{k\in K_S}\exp[-t d(i,k)]\). No inverse density or sum over D appears. Integrate \(s\) over the unit interval. This gives the claim including the normalization. A normalized physical pressure increment at any admitted fixed local source direction is the integral of its literal normalized mass derivative along the source amplitude; the same endpoint estimate applies with the source roster weights, because R134 bounds hold throughout the fixed real cube. It is not a bound uniform over unrelated fitted crossterms or exterior-dependent signed calibration.

## 3. An actual finite-read approximation to the retained predictor

On the positive base law let G be the event that all editable staples are strong. It is held-exterior measurable. By the R154 six-plaquette version of R84,
\(\mu_c(G^c)\le C N^{-547/32}+\mathrm{sp}\), even on a maximal quarter-density deterministic mask. Set \(m_x(y)=E_{P_y} f_x\) for a fixed local reader. For deterministic \(L\gg R\), let \(\widetilde m_{x,L}\) be the conditional average of \(m_x(Y)\), in the positive ensemble conditioned on G, given the retained links inside the L-neighborhood of its read. It is defined arbitrarily bounded on locally null values. By comparing two independent samples of the remaining retained links GIVEN those local links under that ensemble, the endpoint bound gives the same deterministic exponential error (up to choice of versions) on G. This is a single local predictor, not an average of several exteriors held in different physics models. If the field or mark transformation is gauge covariant, both conditional expectations may be chosen covariantly by Haar averaging and the resulting approximation remains valid. Off G the bounded (or polynomially bounded fixed marked) reader is paid by its actual probability, not interpreted as a divided signed conditional mean.

For a typical scalar mark \(M_f\) is \(O(H_\beta)\) by R134 block mass/link Hessian. Choosing \(L=C R\,\beta/\log(\beta/H_\beta)\) with C sufficiently large pays any prescribed fixed power of N; taking \(L\) somewhat larger, still poly(β), gives sp on G. Thus even a dense mask predicts local means with only a polylogarithmic read on the remaining three quarters of the stored links. The rare contribution is a fixed polynomial rate, not called sp. On an R153 whole-positive-fiber mask one may compare the true original normalized endpoint means using the already proven uniform proxy ratio; on a maximal-density mask the assertion is for the positive representative of the original integrated observable only. It does not provide a genuinely positive original conditional Pfaffian for an arbitrary quarter-density fiber. The covariance on the retained law is still unpaid and the new induced effective action has no iterated one-link curvature theorem here. No arbitrary dense elimination or change to D06 claim.
