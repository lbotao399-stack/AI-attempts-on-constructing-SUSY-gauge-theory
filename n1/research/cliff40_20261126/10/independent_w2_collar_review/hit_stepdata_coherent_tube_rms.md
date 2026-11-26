# Relative center-frame control for the StepData → #167 coherent tube

This is a relative-link, not a plaquette-only, bridge. It works at a fixed original StepData input with actual near-flat **relative data**, not a new proof that typical fine input lies in #167's tube. Pins: [historical Patch.lean site objective and branches](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean#L102-L179), [connector source/readback](hit_prediction_historical_readback.md), [#167 a54dff69 coarse_alignment.md, ordered-product baseline at lines 120–131](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a54dff69/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L120-L131) and [independent scope check](ward_B08_two_step_scope_audit.md), and [centered W2 transport covariance](q_transport_scope.md). No independent intermediate gauge or alternate fermion block is put into the actual measure.

## Anchor stability for **every** minimizing site frame

Use \(n=|\mathrm{Points}|>1\), \(T_x\) the center-to-offset axial transport in a patch, and \(g_x=h(x)T_x^{-1}\) for its **actual** original site frame \(h\) (center-anchored \(h(0)=1\)). Put \(W_{xy,k}=T_x\,\mathrm{travel}_{x\to y,k}\,T_y^{-1}\). Let \(A\) be the actual RMS of chords \(\mathsf c(W_{xy,k})\) over the original uniform triple average. Denote by \(B_x\) the RMS of the chords of \(W_{xy,k}\) and \(W_{yx,k}\), over both incidences, all \(y\ne x\), and original orders \(k\). Both \(A\) and \(B_x\) are finite route products on the actual fine field, not a maximum curvature surrogate.

Using the actual all-pair site minimization and its axial trial, the [all-branch comparison](hit_stepdata_allbranch_predictor.md) implies the average of \(\mathsf c(g_x,g_y)^2\) is at most \(4A^2\). For the (nonphysical, analytical) quaternion average \(\bar g=n^{-1}\sum_x g_x\), the exact pair-average identity yields \(\|\bar g\|^2\ge1-2A^2\).

There is a stronger **center anchor** bound than using a representative patch orientation and a \(\sqrt n\) maximum penalty. At a global minimizer, vary only \(g_x\); this argument is also valid at the center because a subsequent common left rotation restores the condition \(g_0=1\) without changing any via price. The only \(g_x\)-dependent terms are incoming and outgoing off-diagonal pair terms. Each cost is affine in the unit quaternion \(g_x\), with target \(g_y W_{xy,k}^{-1}\) (outgoing) or \(g_y W_{yx,k}\) (incoming). The average of these targets satisfies
\[
 m_x=\frac{n\bar g-g_x}{n-1}+e_x,\qquad \|e_x\|\le B_x,
\]
by the norm triangle inequality and the incident RMS. Diagonal terms are conjugation-invariant. The selected \(g_x\) is aligned with \(m_x\) if nonzero; in all cases it is the normalized direction of \(m_x+g_x/(n-1)\) (if \(m_x=0\) the added vector is nonzero). Thus the normalized-vector perturbation inequality, with \(A<1/\sqrt2\), gives
\[
 \mathsf c(g_x,\bar g/\|\bar g\|)
 \le \frac{2(n-1)B_x}{n\sqrt{1-2A^2}}.
\]
Apply it also at \(x=0\), where \(g_0=1\) exactly. The required alignment to the **same center anchor used for fermion transport** follows:
\[
 \mathsf c(h(x),T_x)
 \le \frac{2(n-1)(B_x+B_0)}{n\sqrt{1-2A^2}}.
\]
This holds for all minimizers, including any tied result of the original `.choose`. It needs no equivariant tie-selection theorem. In the original anchored axial fallback branch use the actual chord \(\mathsf c(h(x),T_x)\) from its explicit tagged route. For the degenerate one-point patch the anchored frame is already 1, and no incident bound is used.

## From the anchored residual to the actual relative link tube

Use the original connector-weight RMS (fixed entire site-tag vector) for the preceding **anchored** frame errors at both endpoint patches, and add the exact shifted-versus-central travel RMS as in [weighted predictor residual](hit_stepdata_weighted_predictor_rms.md). For a minimizing endpoint at bond weights \(\omega_b\), this can use
\[
 \frac{2(n-1)}{n\sqrt{1-2A^2}}\left[
 \Big(\sum_x\omega_b(x) B_x^2\Big)^{1/2}+B_0\right].
\]
Denote the resulting bond RMS budget by \(D_b\), now relative to the actual central travel \(T_b^U(0)\), **not** \(G_x T_b^U(0)G_y^{-1}\). The original fallback samples the same weights, and when \(D_b<\sqrt2\) the unique quaternion mean direction in the original best branch lies within \(D_b\) of that same target. Otherwise use the universal chord bound 2 (\(\bar D_b=2\)); in the small case put \(\bar D_b=D_b\). Therefore actual conditional tag RMS to the true central link is at most \(\bar D_b\) independently of the bond cutoff. When there is no minimizer bound because \(A\) is too large, the universal chord bounds give only a trivial tail, not support for a tube claim.

In a specified fine frame, suppose an admissible flat comparison \(U^0\) with the correct global holonomies has been bound to the same fine field, and \(\max_e\|\operatorname{Ad}U_e-\operatorname{Ad}U_e^0\|\le\epsilon_f\). Use the canonical blocked flat link \(V_b^0=T_b^{U^0}(0)\) in the **induced centered coarse frame**. This is the flat comparison to use only when it obeys the exact #167 original matching convention. Then exact telescoping gives
\[
 \|\operatorname{Ad}V_b-\operatorname{Ad}V_b^0\|
 \le 2\big[\mathsf c(V_b,Q_b)+\mathsf c(Q_b,T_b^U(0))\big]+L\epsilon_f,
\]
where \(Q_b\) is the actual predicted gauge link before noise, and the factor 2 is \(\|\operatorname{Ad}W-I\|\le2\mathsf c(W)\) in fundamental SU(2). In the centered fermion \(Q_1\), each adjoint path factor transforms by the fine gauge at the patch center on its coarse leg and the inverse fine gauge at the other end, with the specified central fermion thermal sign unchanged. Its induced coarse basis is precisely the centered one used here; there is no independent \(G_x\) rotation to assume away. If an analytical common fine gauge is used, transform the **existing** site minimizer by induced endpoint rotations; it remains a minimizer because every via price is conjugation-invariant. The proof holds for that transformed value without asserting that the arbitrary `.choose` routine is gauge equivariant. On a controlled best bond the unique mean transforms accordingly; fallback transforms by path covariance.

To reach a strict coarse adjoint radius \(\epsilon_c\), choose \(u,v>0\) with \(2(u+v)+L\epsilon_f<\epsilon_c\). Conditional on the fine chart and actual site tags, the union of coarse-link violations is bounded by
\[
 \sum_b \min(1,\bar D_b^2/v^2) +N_c p_\kappa(u),
\]
where the second term is the [actual normalized StepData noise tail](hit_stepdata_coarse_admission_mass.md), and the first is per-bond Markov in the original tag law. Average under the actual weighted fine/whole-site-tag law and add the separately certified failure mass of the fine comparison/history. This controls **nonlocal holonomy-sensitive relative** error provided the matching fine reference exists and is verified; knowing small plaquettes on both levels does not supply it. A naive full-volume sum may still be too expensive.

### Do not transfer a kernel event tail to the physical joint complement

The displayed event tail is under the declared first-lift positive or original absolute-fine StepData law with its first conditional noise. The physical second-lift signed body or complete source coefficients must keep **both** original kernels, the oriented joint Pfaffian/minors, contact/shifted interaction terms and same physical normalizer. For each source/ordered-jet coefficient \(\alpha\), its actual weight relative to the declared reference law, if one exists, still needs a moment of the form
\[
 \int 1_{G^c}\,\|W_\alpha\|\,d\mu_{\rm reference},
\]
with the original denominator certified separately, and all contact/restoration components included. A Hölder conversion would require a verified weighted \(L^p\) moment for \(W_\alpha\), \(p>1\), on that same reference law before using its complement probability; no such moment is supplied. In particular a formal inverse-based expression for a joint minor may have no uniform norm near the known joint zeros. Use actual inverse-free source coefficients where required. This event tail therefore does not give the joint signed mass/score budget or close C15.

**Remaining physical inputs.** A verified same-history fine comparison \(U^0\) with the prescribed holonomy, actual anchored trial/incident residuals on that chart, its weighted cover/complement, and the original second-step Pfaffian/minor invoices. The adjoint proximity alone does not ensure fundamental StepData trial residual control: relative central \(\pm I\) signs are invisible to \(Q_1\)'s adjoint transports but matter to the fundamental quaternion averaging. One must certify the actual fundamental residual, a consistent choice of lifts, or a noncancellation/comparison theorem for the actual signed directions; do not infer any from the adjoint radius. No unconditional #167 sign, C15 closure, or point claim is made.
