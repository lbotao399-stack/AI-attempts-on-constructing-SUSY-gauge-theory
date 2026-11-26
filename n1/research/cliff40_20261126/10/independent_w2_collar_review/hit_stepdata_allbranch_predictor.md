# All original StepData predictor branches under a fine-chord cap

This removes the need to price a `best` versus `fallback` tag class separately, **conditional on a sufficiently strong fine curvature bound in the original windows**. It uses authenticated [historical Patch.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean#L102-L179), in particular the original average site-frame score (114–129), chosen solver/anchored axial frame (153–155), and original weighted connector minimizer/cutoff (157–179), plus the [authenticated source readback](hit_prediction_historical_readback.md). Only fundamental SU(2) link chords and ordinary periodic gauge transport enter. No physical weighted mass estimate, score or C15 closure is asserted.

## Compare every original site frame to one common axial gauge

In a patch lifted to the radius-\(r=(J+3)L\) integer box, let \(T_x\) be transport from the patch center 0 to offset \(x\) on one fixed ordered axis route. Assume \(\Delta\) bounds every fine plaquette chord in the lifted box. In this axial gauge, the hop \(T_x U_{xy}T_y^{-1}\) on one internal nearest-neighbor edge has chord at most \(3r\Delta\): pass the extra step through the later coordinate steps of the center route and cancel an opposite step if present. Each swap contributes a conjugate elementary plaquette or inverse. This argument is the same for backwards hops. Consequently, for the actual pair routes with any allowed order and any \(x,y\), of length at most \(8r\), the canonical axial trial satisfies
\[
 \mathsf c(T_x\,\mathrm{travel}_{x\to y,k}\,T_y^{-1})
 \le \epsilon_0=24r^2\Delta.
\]
The fixed center-anchored trial satisfies the optimizer anchoring constraint.

If the original site frame \(h\) uses the chosen minimizing branch, its **average over every original triple \((x,y,k)\)** of squared via chord is at most \(\epsilon_0^2\): the source score is the average of price, price equals chord squared divided by two, and no degree-of-freedom replacement is made. Set \(g_x=h(x)T_x^{-1}\). For every triple,
\[
 \mathsf c(g_x,g_y)
 \le \mathsf c(h(x)\,\mathrm{travel}_{x\to y,k}\,h(y)^{-1})
      +\epsilon_0.
\]
Take the mean square. Cauchy–Schwarz on the average, or Minkowski in this finite norm, gives average over all pairs \(\mathsf c(g_x,g_y)^2\le4\epsilon_0^2\). With \(N_{\rm pt}=(2r+1)^4\), choose one value \(G=g_{x_*}\) whose mean squared distance to all \(g_y\) is at most \(4\epsilon_0^2\); then
\[
 \sup_y\mathsf c(h(y),G T_y)\le2\sqrt{N_{\rm pt}}\,\epsilon_0.
\]
This bound holds for **every** minimizer, including tied `.choose` outputs. No uniqueness of the site frame or small probability of selecting its minimizer is required. The common \(G\) is used in an estimate only; it does not change the chosen frame. It gives a \(\sqrt{N_{\rm pt}}\) factor rather than the direct \(\sqrt{N_{\rm pt}^2\,|\mathrm{Order}|}\) factor from bounding each triple via nonnegativity.

If instead the site frame is the original anchored axial tag, \(h(y)\) is the reverse of the tag-origin-to-center route followed by the tag-origin-to-\(y\) route. Their length sum is at most \(4r+8r=12r\); the same canonical edge estimate gives \(\mathsf c(h(y),T_y)\le36r^2\Delta\), uniformly over tag origin and order. Therefore on both site branches there is a common patch orientation \(G\) with
\[
 \mathsf c(h(y),G T_y)\le \epsilon_F
 :=48r^2\sqrt{N_{\rm pt}}\,\Delta.
\]
This center/window calculation is in a compatible coordinate lift; no uncontrolled wrap shortcut or arbitrary replacing axis order is used.

## Both original bond predictor branches share one chord ball

For a coarse bond \(b=(x,y)\), its original candidate at offset \(r'\) is
\(Y_b(r')=h_x(r')\,T_b(r')\,h_y(r')^{-1}\).
Use the common comparison bond \(Y_b^*=G_x T_b(0)G_y^{-1}\), using the **same** \(G_x\) for every incident coarse bond at site \(x\). Comparing the two endpoint routes to the same translated canonical axis order slides the \(L\)-step coarse travel past at most \(3r\) transverse fine steps. Their product difference is bounded by \(3Lr\Delta\) if the connecting lifted rectangle includes all these fine faces. Hence
\[
  \sup_{r'}\mathsf c(Y_b(r'),Y_b^*)\le D
  :=2\epsilon_F+3Lr\Delta .
\]
This particular constant uses identical canonical route orders in the endpoint windows; the actual site-frame orders were allowed to differ because they were already compared separately.

In the fundamental SU(2) quaternion coordinates, the original bond price is \(1-\langle y,u\rangle\). Thus the weighted bond objective differs from \(-\langle\overline Y,u\rangle\) only by a constant, with \(\overline Y\) the actual weighted quaternion mean. The original weights already form a probability: [Patch.lean 87–97](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean#L87-L97) proves `weight_sum` and `weight_nonneg`. If \(D<\sqrt2\), every candidate has strictly positive scalar projection onto \(Y_b^*\), at least \(1-D^2/2\); the weighted mean is nonzero with norm \(\le1\), and its unique normalized direction has projection at least \(1-D^2/2\). Hence the original `best` branch also lies in the same radius-\(D\) chord ball; the `fallback` branch is already one of its candidates. The cutoff does not need to be resolved or forced to prove this **all-branch** bound. Zero total weight or a noncompact/nonfundamental representation would require a separate check and is not used.

On a coarse plaquette the common \(G_x\)'s cancel, and the product of \(Y_b^*\)'s is conjugate to the central \(L\times L\) fine plaquette rectangle. Therefore for every actual tag,
\[
 \mathsf c(P(Q))\le4D+L^2\Delta
 =\big[L^2+384r^2\sqrt{N_{\rm pt}}+12Lr\big]\Delta.
\]
This covers both original site branches and both original bond branches without modifying masses, selecting a special `.choose` value, or requiring common offsets around the plaquette. Collect the actual finite union of all relevant endpoint windows, connector comparisons and central rectangles. If the displayed RHS is at most \(h_0-4u\) and \(D<\sqrt2\), the predictor-failure probability in the [original coarse admission mass](hit_stepdata_coarse_admission_mass.md) is bounded by the **original absolute-contour weighted** probability that some fine face in this union exceeds \(\Delta\). The [original fine-action moment bound](hit_stepdata_fallback_predictor_tail.md) can pay that exceptional event if its actual partition ratio is controlled. No separate tag class failure term is needed in this geometry. The large coefficient is conservative and may make the required fine cap extremely small; the actual weighted event, original admission allowances and same-law marked label prices remain open.
