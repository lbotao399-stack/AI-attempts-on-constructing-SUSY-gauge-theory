# B08: local gauge covariance of the actual October push and the first physical stripe moment

Read-only authentication at October `b379615f559643d30b49fb2e05e1efb83d755fc8`: [Patch.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean#L96-L184), blob `1ba0ee683120d9355e9501b8139a31e8b8b752b8`, and [Block.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean#L23-L75), blob `b5b53828c5fb3fe94e1a69a4b0a24625371290ad`. Actual Wilson first lift: [#167 Eq. (36)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce8a0d8426c15488b61b60059a7ffa06b4021a0/n1/research/cliff40_20261126/14/ward_period/ward_period_conditioning.md#L595-L632); original-centered source transports and positive Pfaffian as in [#173](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8/n1/research/cliff40_20261126/16/native_body_face/native_body_face.md). These are original native StepData and stripe, not another convention. All statements require its original `Branches` hypotheses.

## Gauge equivariance holds before conditioning at identity

Give every coarse site x an independent (g_x\in SU(2)). The distinct ratio embeddings permit a periodic fine gauge (a_j) satisfying (a_{\mathrm{emb}(x)}=g_x), with identity elsewhere, or any other extension. For arbitrary local periodic a, travel from i to j changes from U-path T to (a_iT a_j^{-1}). The anchored frame at patch x and offset r transforms as
$$
 h'_x(r)=g_x h_x(r)a_{\mathrm{emb}(x)+r}^{-1}.
$$
The frame constraint at zero offset is preserved. Under this transformation every via factor is conjugated by (g_x), so objective and minimized values agree. At a minimizer the `frame_unique` hypothesis gives the stated selected value. In the alternate branch `axial(U,t,center)^-1 axial(U,t,r)` gives the same transformation: factors at the starting tag cancel. The `usesMin` test via center axial paths is invariant, and the `facesum` and `axialCost` eligibility terms conjugate at their own base or tag sites. Therefore all allowed tags and their actual masses stay unchanged.

The literal connector on e=(x,y) starts and ends at the matched offset r in those two endpoint patches. Its nearby (a_{\mathrm{emb}(x)+r}) and (a_{\mathrm{emb}(y)+r}) cancel against the endpoint frames, leaving (Y'_e(r)=g_xY_e(r)g_y^{-1}). Relative `bondCost` conjugates each price when the trial q changes to (g_x qg_y^{-1}). Thus `usesBest` and predictor mass are invariant, and the selected best is covariant by `predictor_unique`; the fallback is covariant from its explicit connector. It follows that (Q'_e=g_xQ_e g_y^{-1}) for the physical gauge predictor and every original tag. Rotating both V and Q takes each noise argument to its conjugate, retaining its Haar normalizer.

For the centered first fermion map, each original adjoint path has the same endpoint covariance, so its coarse leg transforms by (mathrm{Ad}(g_x)), and fine leg by the inverse fine (a) action; the central antiperiodic seam commutes. The fine (D_W+Q_1^\dagger Q_1) is gauge-conjugate to itself in the transformed fields, and the charge-skew congruence preserves the oriented Pfaffian because the adjoint color rotations have determinant 1 and commute with the charge matrix. These exact statements apply to the full zero-coarse-Grassmann first body and original input Wilson action; they do not assert the sign of a generated second body.

Thus the positive pre-noise distribution (mu_{\rm pre}) of actual predictions (Q(U,t)), obtained from (e^{-\beta_W S_g}f_m\ell) normalized on full fine Haar and original tags, is invariant under independent coarse gauge transformations. The output H is locally gauge invariant. **But the conditional fine/tag law at V=I is not invariant under these transformations at fixed I:** a general g sends I to the pure gauge (g_xg_y^{-1}). Only the stabilizer is the common global (SU(2)). One may not independently rotate the tagged aggregate X,R in the identity-conditioned formula. The correct exact local reduction is unconditional orbit averaging:
$$
 \frac{H(V)}{H(I)}=
 \frac{E_{\rm pre}\mathcal O_V(Q)}{E_{\rm pre}\mathcal O_I(Q)},\qquad
 \mathcal O_V(Q)=\int\prod_e e^{k\tau(V_e g_y Q_e^{-1}g_x^{-1})}\prod_x dg_x .
$$
The original noise normalization (s(k)^{-|E|}) is common and cancels. This is an exact compact spin-network integration, not independent link rotations or a new comparison ensemble.

## The first nonconstant contrast is an actual predicted-plaquette moment

Fix the source-native even period 16, original physical input (eta_W,m), and actual StepData/stripe. Regard (k=\beta_{\rm noise}\,\mathrm{penalty}) as the noise parameter in this identity; no claim it runs independently in a physical history. At each fixed Q, flip (g_x\mapsto-g_x) on one parity sublattice of the even periodic coarse graph. All edge factors' exponents change sign, so (mathcal O_V(Q)) is even in k. More generally a monomial in edge factors survives the independent Haar integrals only if the odd-multiplicity edge subgraph has even degree at every vertex. Below degree four the affected edges form a forest, whose Haar moments are independent of V,Q by integrating leaves. A single edge raised to any power integrates to its scalar Haar moment; for two doubled edges (even with a shared endpoint), successively removing leaves gives the product (1/4)^2. At degree four the sole field-dependent possibilities are the elementary four-link plaquettes (the even period 16 excludes short loops from wrapping).

For a plaquette with all its edges distinct, the exact local orbit integral of four normalized trace factors is
$$
 \int \prod_{e\in\partial p}\tau(V_e g_yQ_e^{-1}g_x^{-1}) \prod_{x\in p}dg_x
 =\frac{\tau(V_p)\tau(Q_p^{-1})}{64}.
$$
Orient the loop consistently by reversing both V and Q on negative steps; trace inversion and cyclicity preserve each factor, so each unoriented elementary plaquette occurs once. Each vertex appears with exactly one g and one inverse in the product of unnormalized traces. Four Haar matrix-element orthogonality integrations give 2^-4 and the remaining contractions are tr(V_p) tr(Q_p^-1); the four trace normalizations give another 2^-4, and expressing the two final traces as normalized traces gives factor 4. Thus the coefficient is 2^-4·2^-4·4=1/64. The quartic exponential coefficient of four distinct edges is one, by the 4! possible orders. Hence for the native stripe of chord h, whose (0,1) plaquette trace difference is (\tau(V_p)-1=-h^2/2), the exact small-k expansion of the **original** contrast is
$$
 C=\log H(I)-\log H(V)
  =\frac{k^4 h^2}{128}\sum_{p\text{ in plane }(0,1)}
                       E_{\rm pre}\tau(Q_p)+O(k^6).
$$
This identifies a gauge-invariant conditional moment of the actual unweighted-by-noise incoming first-lift prediction push, not a moment of a surrogate single-plaquette predictor. The prelaw uses only fixed physical β_W,m and original likelihoods, not β_noise, throughout this auxiliary expansion. Its sign is not fixed by formal covariance or by positivity of the incoming body.

A fully explicit finite auxiliary-k bound follows without an integrability assumption: let (E=4\cdot16^4), (A=h^2\sum_p E_{\rm pre}\tau(Q_p)/128), (R_6=e^{|k|E}(|k|E)^6/720). The two unnormalized orbital expectations lie in [1, cosh(kE)], by parity, and each has Taylor remainder at most (R_6). After log subtraction and a mean-value denominator,
$$
 |C-k^4 A|\le 2R_6+|k^4 A|(\cosh(kE)-1).
$$
This is coarse and need not be useful at the actual noise k; it does show exactly which physical predicted Plaquette statistic would certify a sign if dominant. No actual StepData/Calendar instance or (E_{\rm pre}\tau(Q_p)) enclosure is supplied, and a small auxiliary noise parameter cannot be substituted into the W6 history. Local covariance does not remove the unmet opposite physical face, signed second-layer complement, or B08/C15 admission.

Exact local replay: `python3 -I -B ward_B08_orbit_cycle_fixture.py` checks the four-site contraction including nontrivial V and Q holonomies by rational degree-two Haar quadrature at each site; this is exact for this polynomial, not sampling the full prediction law.

Independent exact arithmetic check: run verify_stripe_plaquette_haar.py. Each edge test on a four-cycle is of total degree two in the group coordinate at each vertex, so the eight signed quaternion coordinate units give the same moments as Haar; this is not a cubature for the full exponential. The replay validates 160 contractions including reversed orientations and 23 nonzero holonomy products among 40 choices. No native plaquette value was evaluated.
