# Flat posterior evidence measures graph cycles and minimal frustration

Continue the [gauge-orbit reduction](FLAT_SCORE_GAUGE_ORBIT_REDUCTION.md), with a positive gauge-invariant incoming predictor law and the normalized exact outgoing kernel at \(V=I\). On a connected graph with \(n\) sites, \(E\) links and bounded degree, put \(z_\kappa=\int \exp[-\kappa(1-\Re g)]\,dg\). For \(\kappa\ge1\), the quaternion Haar density gives \(z_\kappa\asymp\kappa^{-3/2}\). For deterministic predictors \(Q_e\), the full flat likelihood is
\[
 z_\kappa^{-E}\int e^{-\kappa{\cal E}_Q(g)}\,dg,\qquad
 {\cal E}_Q(g)=\sum_{(x,y)}[1-\Re(g_x Q_e g_y^{-1})].
\]
The partition at a uniformly Haar-independent incoming link field equals one exactly: each normalized last kernel has individual Haar integral one.

For predictors in the gauge orbit of identity, the integral is unfrustrated. Drop all links outside a spanning tree to obtain the upper bound \(z_\kappa^{n-1}\) by exact leaf integration. For the lower bound use common left invariance to pin one spin to identity and put the other \(n-1\) spins in a Haar ball of radius \(\kappa^{-1/2}\), where the energy is \(O(n/\kappa)\). This gives flat likelihood \(Z_F\) satisfying
\[
 \log Z_F=\tfrac32(E-n+1)\log\kappa+O(E+n)
\]
uniformly for the bounded-degree graphs. The amplification is proportional to the cycle rank, not the number of independent local sources.

In particular on a four-dimensional periodic coarse lattice \(E=4n\), mix the Haar-independent predictor law with a weight \(\alpha=\exp[-2n\log\kappa]\) of the orbit of identity. The incoming full total variation is at most \(2\alpha\) from Haar. Yet the posterior probability of the rare component at \(V=I\) is \(\alpha Z_F/(1-\alpha+\alpha Z_F)\to1\) as \(\kappa\to\infty\). The first derivatives (color scores) of each component vanish at \(I\) by global conjugation. Their log Hessians at \(I\) therefore mix with exactly the same posterior coefficients. The Haar component has identically flat output density, so the small incoming correction inherits the [ferromagnet transverse stiffness](LARGE_KAPPA_ORBIT_STIFFNESS_OBSTRUCTION.md) in its stated regime. Both inputs are positive, gauge and space symmetric. Thus even a full tiny incoming total-variation defect does not determine a prescribed-flat Hessian without controlling its relative likelihood. This is a kernel fixture, not a claim that the actual Wilson history has such mixing.

For general \(Q\), put \(e(Q)=\min_g{\cal E}_Q(g)\). Pin one spin by the common left action and perturb any minimizer by \(g_x=\exp(A_x)g_x^*\) with \(|A_x|\le\kappa^{-1/2}\). The first variation vanishes, and the second variation along each such simultaneous path is bounded by \(C\sum_x|A_x|^2\) since each edge touches only two sites and the degree is bounded. This gives a lower partition estimate \(e^{-\kappa e(Q)-Cn}\kappa^{-3(n-1)/2}\). Splitting the energy exponential into two equal factors, bounding one by \(e^{-\kappa e(Q)/2}\) and dropping non-tree edges from the other, gives the upper estimate \(e^{-\kappa e(Q)/2+Cn}\kappa^{-3(n-1)/2}\). Therefore for \(u,t\ge0\) and any positive incoming law \(\rho\) with \(\rho(e(Q)\le u)>0\), the actual flat orbit posterior satisfies
\[
 \Pr_I(e(Q)\ge t)\le
 \min\{1,\exp[Cn+\kappa u-\kappa t/2]/\rho(e(Q)\le u)\}.
\]
This is a reduction to measuring the low-frustration slice in the actual input history. It supplies neither its prevalence nor the spatial response correlations of its reweighted near-minimizers. In particular it does not control the critical same-history gauge stiffness or the physical signed Ward residual.
