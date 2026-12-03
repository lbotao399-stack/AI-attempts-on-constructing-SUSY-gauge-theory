# Common-depth RG compatibility with marginal (nonsummable) Jacobians

The [pinned shooting reduction](RG_COMMON_HISTORY_PINNED_SHOOTING.md) avoids a gauge contraction at fixed depth but still asks for a summable absolute derivative cost and separate compatibility of endpoints. A weaker sufficient comparison is available if the *same* native backward evolution has a one-sided quadratic estimate. It neither fits independent endpoints nor replaces the marked source by a bare one.

For a fixed coarse index \(s\), let \(z_s^{(L)}\) be the defect relative to the common reference history for a lattice cutoff of depth \(L\) (e.g. ratio-three shells). Include the permitted gauge, wave and mass coordinates after eliminating the pinned bare relation, together with any marked coordinates placed in the norm. Before applying this criterion, identify the same coordinates (same clock, retained source coefficients, contacts and units) at every common scale. In a common admissible convex set suppose the exact backward maps are \(z_j^{(L)}=F_j^{(L)}(z_{j+1}^{(L)})\) and satisfy:
\[
 D F_j^{(L)} = I + \frac{A_j^{(L)}}{j+1}+R_j^{(L)},\quad
 \|A_j^{(L)}\|\le C,\quad
 \lambda_{\max}\big((A_j^{(L)}+(A_j^{(L)})^\ast)/2\big)\le a,\quad
 \|R_j^{(L)}\|\le C (j+1)^{-1-\rho}
\]
for some \(\rho>0\), in a fixed Hilbertian norm. One may also work in changing norms supplied by matching, by identifying adjacent spaces isometrically before the test. This does not require \(\sum\|D F_j-I\|<\infty\): expanding the squared norm gives a Lipschitz bound \(1+a/(j+1)+O((j+1)^{-1-\min(\rho,1)})\) for large \(j\). Multiplying yields
\[
 \Big\|\prod_{j=s}^{k-1} D F_j\Big\| \le C_0\Big(\frac{k+1}{s+1}\Big)^a ,
\]
also for mean derivatives along segments of two histories. Any finitely many initial factors are absorbed into \(C_0\). If the maps have genuinely relevant unstable directions, first solve or pin them before testing this estimate; a fixed unremoved expansion \(>1\) per depth is not covered.

For \(L'>L\), denote the common-coordinate terminal mismatch by \(e_L^{L',L}=\|z_L^{(L')}-z_L^{(L)}\|\) and the uniform overlap map mismatch by \(d_j^{L',L}=\sup\|F_j^{(L')}-F_j^{(L)}\|\) on the verified common chart. Telescoping yields the sharp weighted comparison
\[
 \|z_s^{(L')}-z_s^{(L)}\|
 \le C_0\Big(\frac{L+1}{s+1}\Big)^a e_L^{L',L}
 + C_0\sum_{j=s}^{L-1}\Big(\frac{j+1}{s+1}\Big)^a d_j^{L',L}.
\]
In particular, if \(e_L^{L',L}\lesssim (L+1)^{-\epsilon}\) with \(\epsilon>a\), \(d_j^{L',L}\to0\) at each fixed \(j\) uniformly over \(L'\ge L\), and \(d_j^{L',L}\lesssim(j+1)^{-1-\epsilon}\), dominated convergence yields a common-depth limit. If all overlap maps are exact independent of \(L\), only the terminal term remains. For a comparison implemented by adding omitted fine-shell sources with \(d_j\lesssim(j+1)^{-1-\epsilon}\) supported at \(j\ge L\), summing their propagated costs yields \(O_s((L+1)^{a-\epsilon})\). This threshold is sharp for a scalar aligned recurrence: with \(D F_j=1+a/(j+1)\) and terminal error \((L+1)^{-\epsilon}\), fixing \(s\) gives order \(L^{a-\epsilon}\) even with zero overlap drift.

The one-sided estimate distinguishes a marginal rotation from growth. For \(D F_j=I+\theta J/(j+1)\) with \(J^\ast=-J\) and \(J\) an orthogonal planar quarter rotation, the \(\sum \|D F_j-I\|\) harmonic series diverges, but the products are uniformly bounded by the convergent product of \(\sqrt{1+\theta^2/(j+1)^2}\). For a symmetric positive direction of size \(\theta\) the scalar product genuinely grows as \(L^\theta\). Thus the relevant test is the symmetric part of the **joint source-preserving derivative**, not an unsigned sum of every operator coefficient.

This gives a way to use the multi-depth matching architecture without requiring an artificially contractive single endpoint. The native bounds are not yet known: in particular the coupled signed source response and its common-chart one-sided estimate, the terminal mismatch at two *actually tuned* cutoffs, and current-relative control of the overlap errors at the prescribed gauge trajectory. None follows from the formal one-loop AP Hessian or from a frozen toron test.
