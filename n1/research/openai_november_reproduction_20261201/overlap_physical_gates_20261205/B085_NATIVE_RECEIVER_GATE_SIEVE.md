# True bulk to thinned receiver: a good-link gate sieve with no exceptional-exterior likelihood assumption

This is a conditional closure of the **receiver/mixer** part, not of the native high-Hellinger pressure. Use the actual overlap shell and reference treatment described in the previous packets. Let P be the original anchor-weighted physical law, with weight \(1_{\mathcal E}p_W\operatorname{Tr}W_-\) relative to Wilson. The hard finite-range proxy factor is positive and approximates the fixed/running positive hard regularized Pfaffian (including first and second true link derivatives) on admitted fields with uniform Wilson kernel gap. Every unabsorbed factor, including the true shell and \(p_W\), stays in the residual. In each randomly chosen thinned set, the absorbed hard proxy is **conditionally product** over selected temporal links, because each finite-range site factor meets at most one selected link. The exterior marginal is always the original P exterior, not the proxy's. Let \(h_E\) be the normalized nonnegative square-root physical likelihood relative to that conditional product, and \(\eta_E=\|(1-\mathcal P_m)h_E\|^2\) for temporal Hoeffding degree at most m on every selected column.

## 1. A local reference gate certified by actual starts

Write \(\beta=4\log N,\ \delta\asymp1/\beta\), and let \(B_N=\beta\log(2+\beta)\) on the natural action-shell version, or \(B_N=\beta\) using the stronger uniform small-geometric-curvature cap. Assume the appropriate **pointwise** true-field bulk conditions of the natural action-shell packet, and local strict plaquette collar; add actual P-probability of any bulk complement to the conclusion instead of assuming it away. At each actual field on the bulk set, almost all temporal links have these three properties, with fraction missed as small as any fixed number by choosing a constant K and taking large N:
1. all adjacent plaquette distances from identity are at most half the fixed admitted cap a (fraction missed \(O(1/\beta)\) by local action incidence);
2. the square norm of the actual Wilson conditional force at this link is ≤\(K^2 B_N\) (mean ≤Cβ, since its tangent vector is a sum of finitely many staple residuals and their squared magnitudes sum to the true Wilson action);
3. \(\|F_\ell G_\delta F_\ell\|\le K\sqrt{B_N}\), where \(F_\ell\) is the fixed exponentially decaying spatial multiplier from the sparse hard Hessian proof, now centered at this single link, and \(G_\delta=(D+W+\delta I)^{-1}\) on the true history. This is a pointwise average counting fact: \(\sum_\ell F_\ell^2\preceq C I\), so the squared norm sum is bounded by \(C\|G_\delta\|_{\rm HS}^2\), which is \(O(V B_N)\) by the original bulk form/heat estimate.

For any such start, a rotation of radius \(r=c_K/\sqrt{B_N}\) stays in the local collar and hence the same uniform sign gap (it may cross an independent global cap, irrelevant to hard derivative control). True overlap sign resolvent identity and local W support give \(\Delta(D+W)=F_\ell B_z F_\ell\), \(\|B_z\|\le C r\), by dividing the exponential two-ended local kernel with the fixed F. Thus rapid localized Dyson continuation controls
\[
 \|F_\ell G_\delta(U_\ell z)F_\ell\|
 \le 2\|F_\ell G_\delta(U_\ell)F_\ell\|
 \le 2K\sqrt{B_N}
\]
for **all** noise directions of length at most r, since \(\|B_zF_\ell G_\delta F_\ell\|\le1/2\). The actual resolvent-pin contact traces bound the hard log gradient at start by \(C K\sqrt{B_N}\) and its receiver Hessian by \(C K^2 B_N\) (one and two compressed Green factors in the exact logarithmic derivatives); the Wilson Hessian is \(O(\beta)\) globally. The finite proxy approximates both derivatives uniformly in this admitted region, and its normalizing constant per link is independent of that link.

Define \(G_\ell(E,g)\) **only from the conditional proxy factor itself**: its log gradient at g is at most \(C_K\sqrt{B_N}\), and its log Hessian in all directions throughout \(d(g,\cdot)\le r\) has absolute value at most \(C_K B_N\). This is independent of other selected coordinates, by finite-range factor ownership. On an actual bulk history, the three physical criteria imply this local gate by holding all other links at that exact history for the above proof. There is no claim that the original physical law conditionalizes into a product.

Any proxy coordinate with \(p_\ell(G_\ell)\ge\gamma>0\) has all-spin gap \(c_{\gamma,K}/B_N\) from the good-start central smoothing inequality: along a segment of length r its log density decreases by at most a constant starting from a gated point, so p contains a fixed fraction of its normalized restriction to the good gate convolved with central ball noise. This does not require the gate to cover the entire group. For high-spin decay, global log-Lipschitz of the finite proxy gives a polynomial cutoff irrespective of the gate.

## 2. Sieve an arbitrary exterior, with no likelihood comparison

For fixed exterior, suppose every selected column has at least \(\alpha n\) positions with \(p_\ell(G_\ell)\ge\gamma\), for fixed \(\alpha,\gamma>0\). The nonlinear square-root bridge compression bound applies with moderate-spin product contraction \(e^{-c n/B_N}\) using just these positions; use the global high-spin polynomial cutoff for summability. With \(m\le c' n/B_N\), the Polyakov pushforward of \(|\mathcal P_m h_E|^2\) has a uniform bounded density on the joint Haar readout, assuming \(n/B_N\gg\log(2+\beta)\). Thus k simultaneous dark slabs of width d have contribution \(O(d^k)\).

On a *deficient* exterior, choose a column with fewer than \(\alpha n\) such good-mass positions. The event of \(\theta n\) actual gates in this column is exponentially small even under the square of an arbitrary degree-m vector of norm ≤1. To see this, multiplication by \(e^{\lambda1_{G_\ell}}\) has norm ≤\(e^\lambda\) on each high-mass position; on low positions its \(K_z=P+zQ\) two-sided sandwich norm is at most
\[
 1+(e^\lambda-1)\gamma+2z e^\lambda+z^2 e^\lambda
\]
by its four blocks and the exact one-coordinate average. As with the unitary bridge, \(K_z\) across the column factors, and its inverse on degree at most m has norm at most \(z^{-m}\). Markov bounding the indicator by \(e^{-\lambda\theta n}e^{\lambda\sum 1_{G_\ell}}\) therefore gives
\[
 e^{-\lambda\theta n}z^{-2m} e^{\lambda\alpha n}
    \big[1+(e^\lambda-1)\gamma+2z e^\lambda+z^2e^\lambda\big]^{(1-\alpha)n}.
\]
The upper bound is monotone in number of high positions (the bracket can be chosen <\(e^\lambda\)); rounding doesn't matter. For example \(\theta=3/4,\alpha=1/8,\gamma=1/32,\lambda=1,z=1/100\) make this \(O(e^{-c n})\) at the specified \(m\). On deficient exteriors drop the dark slab when bounding this joint event; on adequate ones drop the extra gating when bounding it. Either way, the exact physical test on the original \(h_E\) is bounded by twice the estimate for \(\mathcal P_m h_E\) plus \(2\eta_E\). This handles *all* original exteriors without bounding their fraction of deficiency and without any change-of-density comparison for exceptional exteriors.

## 3. Connect to actual dark-majority probability

For each physical field obeying the bulk conditions, choose k fixed spatial columns uniformly among pairwise separated tuples, at spacing larger than twice the proxy support radius. The small-gap event forces a dark majority. Since the temporal fraction of non-gated positions is small pointwise, at least (say) 7/8 of spatial columns have bad fraction at most 1/32 (adjust K for this), so the dark majority intersects a positive fraction of good columns. Greedy spatial counting gives fixed positive probability all k chosen columns lie in this intersection when \(M\gg k(1+R)^3\). Independently choose a uniform cyclic offset of n equally spaced temporal sites on each column (spacing L, n=floor Nt/L, so the wrap gap is at least L), respecting hard-factor disjointness. Each site inclusion probability is n/Nt. By Markov a column of bad fraction ≤1/32 has at least \(\theta n=3n/4\) gates with probability ≥7/8, regardless of clustering. Hence small true gap on bulk fields implies the joint dark-and-gated test with a fixed positive fraction of the auxiliary tuples and offsets. Averaging the preceding conditional bounds gives, for \(d\asymp\sqrt t\),
\[
 P(Y<t)\ \le\ P(\text{bulk complement})+
 C\big[d^k+e^{-cn}+\mathbb E_{\mathrm{tuple,\,offset,\,original\,exterior}}\eta_E\big].
\]
This is valid for k=4 or larger fixed k. All actual dependence on receiver motion is furnished by the **same-field local Dyson gate** and geometric collar margin, not from equating receiver Hessians with start/background averages. The sole remaining physical probability requirements here are the original bulk shell pressure and original high-degree square-root Hellinger remainder at the targeted scale; no score or proof of either is inferred. A true action-shell average at the physical scale incurs \(B_N=\beta\log(2+\beta)\), and if one uses the influence upper bound on \(\eta_E\), its denominator is the actual \(m\asymp n/B_N\), not \(n/\beta\) in that version.
