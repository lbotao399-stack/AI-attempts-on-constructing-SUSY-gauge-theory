# Native Ward Gibbs influence and observable-specific sweep errors

The previous uniform coupling provides a rigorous full-volume limit but incurs an exponentially small success probability for an entire scan. This refinement gives a way to certify small *local* coupling failure when two actual exteriors are close in the physical mark and Wilson staple. It does not replace, truncate, or sample from a restricted version of the original Gibbs law. There is no claim that a usable influence matrix or endpoint sign has already been obtained on the physical lattice.

Write \(w_h(dq)=e^{h\cdot q}\,dH(q)/Z_h\) for normalized Wilson \(SU(2)\) staple law, with \(q\in S^3\). At two actual exteriors the conditional absolute laws are \(w_hA/a_h\) and \(w_kB/b_k\), where \(A=\sum_j\lambda_j|f_j|\), \(B=\sum_j\lambda_j|g_j|\) retain all original real raw source and Pfaffian rows and the same original positive \(\lambda_j\). All laws below are nonzero. The raw polynomial entries, even at their common zeros, are used without any division by their signed determinants.

## 1. Remove harmless changes of normalization by a signed moment Gram

At the *same* Wilson field \(h\), let \(X=\sum_j \lambda_j^2\int f_j^2\,dw_h\), \(Y=\sum_j\lambda_j^2\int g_j^2\,dw_h\), and \(C=\sum_j\lambda_j^2|\int f_jg_j\,dw_h|\). For any common amplitude \(c>0\), each row can be multiplied inside its absolute value by \(\epsilon_j=\pm1\). The reverse triangle inequality and Cauchy–Schwarz imply
\[
 \int |A-cB|\,dw_h
 \le \sqrt m\,\big(X-2cC+c^2Y\big)^{1/2}.
\]
The signs are chosen independently to make the mixed moments nonnegative. This sign choice occurs **only** in the estimate of the mark law; neither the actual source signs nor the eventual signed Ward readout are changed. The normalization comparison is
\[
 \operatorname{TV}\left({A\over a_h}w_h,{B\over b_h}w_h\right)
 \le {\int |A-cB|\,dw_h\over\max(a_h,c b_h)}.
\]
Indeed subtract after normalizing by the larger mass and use \(|a_h-cb_h|\le\int |A-cB|\); TV is one half the \(L^1\) distance. In particular \(c=C/Y\) gives
\[
 D_h(A,B)\ \le\ \min\!\left(1,\frac{\sqrt{m(X-C^2/Y)}}{\max(a_*,(C/Y)b_*)}\right),
 \tag{1}
\]
where \(a_*,b_*\) are strictly positive lower bounds for \(a_h,b_h\). If \(C=0\) take the limiting \(c=0\) bound or use (1) with another positive amplitude and its unsimplified quadratic. Unlike a bound based on overlap in a common Haar cap, (1) vanishes on outright common amplitude changes and on independent constant sign flips of each raw row with that common amplitude. It is a sufficient upper bound, not the optimal gauge of general mark changes. Certified lower bounds include
\[
 a_h\ge \max\left\{\sum_j\lambda_j|\mathbb E_h f_j|,\ \frac{X}{M_A}\right\},\qquad M_A\ge \sup A.
\]
The second inequality is \(A^2\ge \sum_j\lambda_j^2f_j^2\) and \(A^2\le M_A A\); it is nontrivial even when all signed means vanish. Fixed-degree polynomial integrals against the actual staple are ordinary directed radial/angle moments, including the original mixed \(f_jg_j\); do not replace a Gram of two exteriors by separate marginal Grams. A certified choice of \(c>0\) can be computed with intervals and substituted into the unsimplified identity.

## 2. Thermal directional control of the staple change

For the common mark \(B\), interpolate \(h_t=h+t(k-h)\) and use its normalized law \(p_t\propto e^{h_t\cdot q}B(q)dH(q)\), *not* the corresponding pure Wilson path. If \(v=k-h\), differentiating this density gives
\[
 D_B(h,k)\le \frac12\int_0^1 \sqrt{\operatorname{Var}_{p_t}(v\cdot q)}\,dt.
 \tag{2}
\]
This is a dominated integral of the centered derivative; polynomial zeros of \(B\) do not obstruct it. Let \(M_B\ge\sup B\), and let \(b_t\) bound \(\int B\,dw_{h_t}\) from below. For \(H_t=|h_t|>0\), decompose \(v=v_\parallel+v_\perp\) with respect to \(n_t=h_t/H_t\). About the deterministic center \(v\cdot n_t\), bound the true variance by
\[
 \operatorname{Var}_{p_t}(v\cdot q)\le
 \min\left\{|v|^2,\ \frac{M_B}{b_t}
   \left(\frac{15|v_\parallel|^2}{4H_t^2}
                    +\frac{|v_\perp|^2}{H_t}\right)\right\}.
 \tag{3}
\]
The first term follows from the range \([-|v|,|v|]\). The second uses the \(w_{h_t}\) second moment about \(v\cdot n_t\), since a variance is no larger than the squared distance about that center and \(p_t/w_{h_t}\le M_B/b_t\). Under the Wilson law \(s=1-n_t\cdot q\) is a Gamma\((3/2,H_t)\) variable reweighted by the decreasing function \(\sqrt{2-s}\mathbf 1_{[0,2]}(s)\). Thus \(\mathbb E s\le3/(2H_t)\), \(\mathbb E s^2\le15/(4H_t^2)\). Conditional transverse directions are uniform on \(S^2\) so the transverse quadratic moment is at most \(2\mathbb E s/3\) per unit direction and the cross moment vanishes. At \(H_t=0\) simply use the range bound. In a strong staple, (3) distinguishes thermal scale \(H^{-1}\) along the staple from \(H^{-1/2}\) across it before paying \(M_B/b_t\). Uniform positivity of \(b_t\) follows by transport from any \(h_s\), \(b_t\ge e^{-2|h_t-h_s|}b_s\); directed mark moments close to the actual path can give stronger bounds. For collinear positive staples the direction cost drops identically. No high-field claim is made when the segment crosses near zero.

The native two-exterior heat-bath TV is bounded by \(D_h(A,B)+D_B(h,k)\), clipped at one, or by the reverse order \(D_k(A,B)+D_A(h,k)\), whichever is smaller. Both finite-length paths refer to the actual unconditional values of the links defining the exteriors. These are estimates for the full positive reference and include nonlocal changes of the raw source rows, even if the Wilson staple is unchanged.

## 3. Ordered coupling, rare bad exteriors, and the original signed readout

Let \(L\) be the number of links. Index the exact conditional updates \(i=1,\ldots,L\) in scan order. Suppose there is a rectangular set of configurations \(G=\prod_j G_j\) and certified nonnegative coefficients \(C_{ij}\) (\(C_{ii}=0\)) such that at every pair of \(G\)-exteriors differing only in link \(j\), the corresponding conditional TV at \(i\) is at most \(C_{ij}\). Then every pair in \(G\) satisfies the sum bound over *all* disagreeing coordinates: telescope by hybrid exteriors, all of which are in \(G\). Alternatively, for any measurable, not necessarily rectangular \(G\), directly verify this sum bound for every pair in \(G\); no hybrid extrapolation then enters.

Run original exact Gibbs from \(\nu_0\) coupled to a stationary \(\pi\) history via conditional maximal coupling. At each step keep probabilities \(d_j=\Pr[X_j\ne Y_j]\). With \(e_i\) bounding the probability at this step of the pair not belonging to \(G\times G\), the update obeys
\[
 d_i^\mathrm{new}\le \sum_{j\ne i} C_{ij} d_j^\mathrm{current}+e_i,\qquad d_j^\mathrm{new}=d_j^\mathrm{current}\ (j\ne i).
\tag{4}
\]
This follows from the sum bound on the good event and the trivial unit bound elsewhere. If the original start is warm with \(d\nu_0/d\pi\le R\), every subsequent exact update preserves this domination since it fixes \(\pi\). Thus \(e_i\le (R+1)\pi(G^c)\), or use any stronger valid per-step bound; one need not reject or condition on the event \(G\). Without a verified bound for the nonstationary process an equilibrium estimate alone cannot be used for \(e_i\).

Let \(C_<,C_>\) retain strictly earlier and later updates respectively. The actual ordered scan yields the componentwise recursion
\[
 d^{(b+1)}\le T d^{(b)}+E^{(b)},\qquad
 T=(I-C_<)^{-1}C_>,\quad
 E^{(b)}=(I-C_<)^{-1}e^{(b)} .
\tag{5}
\]
The inverse is the terminating sum of nonnegative powers of the strictly triangular \(C_<\). Iterate for \(b\) scans starting from \(d^{(0)}\le\mathbf1\), or any rigorously smaller initialization. A weighted contraction \(Tw\le r w\), \(w>0,r<1\), supplies a geometric bound down to the error floor. If \(e=0\) on the full support, the union bound also controls TV. The recursion, unlike the all-links success event, can be useful when the path of disagreements avoids many irrelevant links.

To read \(\theta=\mu^T B_\mathrm W\mu\) with the original matrix \(B_\mathrm W\), run **two independent** copies of these coupled histories and compare the unchanged scalar \(F(X,Y)=(p(X)/A(X))^T B_\mathrm W(p(Y)/A(Y))\). If \(s_j\) and \(t_j\) are valid global coordinate oscillation bounds in its first and second histories, respectively, then
\[
 |\mathbb E_{\nu_b\otimes\nu_b}F-\theta|
 \le \sum_j(s_j+t_j)d_j^{(b)} .
\]
It is the telescoping bias of the original observable, not the expectation of a truncated sign estimator. Projections that preserve the original target can be used if their own oscillations are audited. If \(A\) vanishes on some fields and an intermediate hybrid can hit a zero, take any bounded global extension of the ratio there (e.g. zero), and verify oscillations for that extension. This prevents invalid use of bounds known only on sampled configurations. Add a verified statistical confidence interval based on independent pairs to this deterministic bias. The existing worst-case TV bound remains a fallback when no contraction data satisfy (4)–(5).

In practice, obtaining a useful exterior certificate requires control of the exact directed mixed source Gram and strong-staple paths on a substantial measurable set, as well as the exceptional probability or a warm start. These estimates provide the link-local and sweep-level interfaces; no such set, warmness constant, critical light jet or signed unrestricted Ward endpoint is claimed yet.

The companion checker passed 65,580 exact rational assertions, including 512 signed moving-mark fixtures and 36 exact ordered-Gibbs coupling fixtures. It does not compute the physical exterior dependence coefficients.
