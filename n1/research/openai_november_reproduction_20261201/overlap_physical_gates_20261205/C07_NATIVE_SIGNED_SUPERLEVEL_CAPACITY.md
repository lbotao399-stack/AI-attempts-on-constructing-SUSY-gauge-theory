# C07: exact native conditional crossing capacity
Use the same actual proposal base and mark as the mass-coordinate note: \(\pi=\nu,\ Y=J=n_m/T_m\), or \(\pi=\rho,\ Y=J/P_\times\) on the nonzero actual row support. Let \(H=\pi |Y|>0\). Disintegrate over the actual exterior \(e\), and an admitted interval \(I_e\) with true conditional mass coordinate \(r\in(0,M_e)\). Leave the exterior and the complement of \(I_e\) unchanged. No denominator or source is replaced.

## Exact optimum without a step restriction
Put \(A_e^\pm(u)=\pi^e(r\in I_e,\ \pm Y(r)>u)\) for \(u\ge0\). Over all genuine \(\pi^e\)-reversible proposals confined to this interval with the literal \(|Y|\) endpoint correction, the maximum unnormalized two-way accepted sign-crossing flux is
\[
 C_e=2\int_0^\infty \min\{A_e^+(u),A_e^-(u)\}\,du.
\]
Indeed, a reversible coupling has equal oriented parts, and its positive-to-negative part is a subcoupling of the two restrictions of the true conditional law. The contribution at level \(u\) in the layer-cake formula for \(\min(|Y(x)|,|Y(y)|)\) is at most the smaller of the two true superlevel masses. For equality, let \(m_e=\min(A_e^+(0),A_e^-(0))\). Rank each sign by decreasing absolute amplitude. Couple equal ranks \(a\in(0,m_e)\) in the orientation \(+\to-\), use the transpose for the other orientation, and put the unused marginal mass on the diagonal. Formally, take on each sign the inverse decreasing quantile of the pushforward by \(|Y|\), then draw position from its conditional law given amplitude, independently at the two endpoints; this handles atoms and ties, and randomizes the partial mass when the endpoint is inside an atom. For each \(u\), the tied level affects only a null set of levels \(u\), and the shared ranks of both superlevels have length exactly \(\min(A_e^+(u),A_e^-(u))\). The resulting kernel is reversible relative to full \(\pi^e\), not to a rescaled sign partition. The construction is measurable using standard Borel disintegration and measurable generalized inverses in \(e\).

The ambient maximum accepted fraction equals \(\int C_e\,\pi^\mathrm{ext}(de)/H\). This is a sharp obstruction for this class of proposals: vanishing of this exact ratio along a cutoff sequence rules out any conditional fixed-exterior flip rate bounded from below. A bound on each sign's total weighted mass alone is not a lower supplier for the capacity, since it does not align absolute amplitudes at a common threshold. Conversely, without a step restriction one may choose a dynamic threshold \(u_e\) on good exteriors and get the lower bound \(2\,u_e\min A_e^\pm(u_e)\); this asks for true simultaneous **large-amplitude sign masses** and does not ask for a low-amplitude small-ball bound. The upper bound \(C_e\le2\min\{\pi^e[Y_+\mathbf1_I],\pi^e[Y_-\mathbf1_I]\}\) need not be comparable to the capacity. The observable can be checked over the true chart even if nodal order or count diverges.

## Distance-limited native proposals
Fix a genuine mass distance \(h>0\), and shift a periodic partition of the real mass coordinate into intervals of length \(h\) by a uniform \(t\in[0,h)\), taking intersections with \(I_e\). For each bin use the exact independent within-bin quantile coupling just described. Write \(B_e(h)\) for the average over shifts of the sum of within-bin capacities (the same formula with \(A_e^\pm(u)\) restricted to the bin). The mixed proposal is genuine and has \(|r-r'|\le h\) on its off-diagonal support. If \(C_e^{\rm opt}(h)\) denotes the supremum over all such native proposals, the exact comparison is
\[
 \tfrac12 C_e^{\rm opt}(h/2)\;\le\; B_e(h)\;\le\;C_e^{\rm opt}(h).
\]
The right inequality follows by construction. For the left, take any reversible candidate with distance at most \(h/2\), keep only edges whose endpoints land in the same bin, and put removed marginal mass on the diagonal. Each ordered edge is kept with probability \(1-|r-r'|/h\ge1/2\), including near the endpoints of \(I_e\) because bins are intersected with the interval, not wrapped. Hence the grid-averaged optimal bin flux is at least half the candidate's flux; take the supremum. A sufficient lower prior to averaging is to exhibit bins with verified true mass of **both** signs at a common literal amplitude; \(\int_0^\infty\min\) lower bounds each bin by a one-threshold product \(u\min A^\pm(u)\). A uniform bound on the physical angular jump is separate from a mass-distance bound when the conditional density can vanish.

These are exact conditional and ambient proposal statements. They do not settle the actual superlevel product for a cofinal sequence, physical imbalance, or reviewed score. No orientation follows from stationary reversible crossings.

An integer replay checks independently enumerated partial matchings versus superlevel capacity and the shifted-bin inequalities. 81,725 exact checks; this verifies the optimization and distance bookkeeping, not an actual positive cofinal superlevel population.

## An exact transport deficit and a true-moment supplier

Let \(\eta_\pm\) be the restrictions' amplitude pushforwards, padded at 0 to the same mass \(\pi^e(I_e)\). The one-dimensional transport identity (with unnormalized equal-mass transport cost) is \(W_1(\eta_+,\eta_-)=\int_0^\infty|A_e^+(u)-A_e^-(u)|du\). It follows directly by matching all amplitude ranks, since for every pair \((a,b)\), \(|a-b|=\int|\mathbf1_{a>u}-\mathbf1_{b>u}|du\), and aligned ranks minimize the difference at every level. Hence
\[
 C_e=\pi^e(|Y|\mathbf1_{I_e})-W_1(\eta_+,\eta_-).
\]
Weak convergence of unweighted signs does not control this deficit without amplitude information. A simple same-mark moment lower is available. Let \(p_\pm=\pi^e(\pm Y>0,I_e)\), \(F_\pm=\pi^e((\pm Y)_+\,\mathbf1_{I_e})\), \(G_\pm=\pi^e((\pm Y)_+^2\,\mathbf1_{I_e})\). When both signs have positive first moments and finite second moments, set \(u_e=\frac12\min_\pm F_\pm/p_\pm\). Since \(F_\pm\le u_ep_\pm+\sqrt{G_\pm A_e^\pm(u_e)}\), one obtains
\[
 C_e\ge \frac14\min_\pm(F_\pm/p_\pm)\min_\pm(F_\pm^2/G_\pm).
\]
The same argument applies inside a genuine bin before averaging. This supplier uses the integrated moments of the actual mark under the true proposal; it does not treat the auxiliary geometric proposal as the endpoint target. A practical criterion is conditional signed balance plus both conditional second-moment bounds, not just an upper bound on the total \(|Y|\).
