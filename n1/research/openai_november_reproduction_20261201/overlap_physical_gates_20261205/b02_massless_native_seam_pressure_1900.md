# B02: massless Pf seam pressure at β=4log N via two-ended anchor and Gaussian bad-set comparison

The native gauge-half kernel is integrated over both seam cuts, n=2N³ crossing temporal links, with original AP, Wilson crossing action and smooth positive-type collar. Fix identical spatial boundary link arrays B on the two reflected halves, as small as desired but fixed, with two fixed nonparallel based plaquette holonomy axes on each cut. E.g. constant small SU(2) Pauli-axis rotations suffice. Place the homogeneous pulse shapes at fixed clock offsets away from crossing plaquettes; all other half links are identity except for B and the reflected B needed on the second cut. Reference V=z is identity on both seams. Divide out every factorized non-crossing half weight. Let the auxiliary crossing law \(\nu_\beta\) be normalized \(e^{-\beta E(V)}w(V)dV\), where E is crossing Wilson action and w is its actual product collar. Let \(p(a,b,V)\) be the actual massless adjoint Majorana Pfaffian oriented continuously from positive mass.

**Theorem.** If B and the fixed pulse amplitudes are sufficiently small, uniformly over admissible even N,
\[
\left|\frac1n\log\frac{K_0(a,b)}
 {Z_{\beta,B}\,p(a,b,z)}\right|
 \le C_B(\log\beta/\beta)^{1/3}+O(1/n)
\]
for large β. Here \(K_0=Z_{\beta,B}E_{\nu_\beta}p(a,b,V)\). In particular the error vanishes at physical \(\beta=4\log N\). No critical-mass/IR limit is taken in the proof. A uniformly negative center-pinned massless four-entry log cross contrast therefore transfers to the actual native full-Pf Haar formula, with no covariance assumption, and an exponentially rare half-bump witness is still allowed. The separate [interval sign certificate](b02_massless_brillouin_interval_1900.md) supplies the infinite center-pinned Hessian sign.

## 1. Two-ended massless determinant identity
Use \(W(t)=e^{-\gamma\,d(t,\mathcal A)}\), where \(\mathcal A\) is the union of finitely many seam-adjacent and pulse time slices on both cuts; support \(\mathcal A\) has bounded thickness independent of N. Full W is identity in spin/color/spatial variables. For any two admissible histories differing only in links touching \(\mathcal A\), uniform smooth-collar Wilson gap \(g>0\) and finite hopping give
\[
D(U_2)-D(U_1)=W K_{21}W,\quad
\|K_{21}\|_{\{1,\infty\}}\le C_g\|\Delta H_{21}\|_{\{1,\infty\}}.
\]
Here \(1,\infty\) denote trace/operator norms. Indeed resolvent identity for sign gives an integral of \(R_2(y)\Delta H R_1(y)\); insert \(W^{-1}R_2W,\ W^{-1}\Delta H W^{-1},\ WR_1W^{-1}\) after factoring W. Ensure \(\mathcal A\) contains both time endpoints of affected H hops and W=1 there. Conjugating H by either W changes it by O(γ) in operator norm because it is finite hopping and temporal distance changes by at most 1 at a hop. With γ small, each conjugated resolvent costs \(\le2/\sqrt{g^2+y^2}\); integrate their product. The same bound and bounded derivatives follow when varying small pulse amplitudes by differentiating the sign-resolvent formula. No weighted inverse of a globally varying H is invoked.

**Free AP lemma:** \(\|W D_f^{-1}W\|\le C_W\) uniformly in N. At fixed spatial k, \(D_f^{-1}=I-i\gamma\cdot s/(h+c)\), \(w_k=\sum_i(1-\cos k_i)\), \(c=w_k-\cos p\), \(r=|\sin k|\), \(z_0=\sqrt{1+r^2}=\cosh u\), \(\sinh u=r\). Away from small spatial k the symbol is uniformly bounded. At small k, \(h=\sqrt{z_0^2+w_k^2-2 w_k\cos p}\), and putting \(z_p=\cos p\),
\[
(h+c)^{-1}=\frac{h-c}{(z_0-z_p)(z_0+z_p)}
=\frac{z_0-w_k}{z_0(z_0-z_p)}+R(k,p),\qquad |R|\le C .
\]
The numerator of the remainder is the residual after linear interpolation of \(h-c\) at \(z_p=\pm z_0\), since its two endpoint values are \(2(z_0-w_k)\) and 0. The quotient is bounded by a second-z derivative on the real interpolation interval, uniformly bounded for small \(w_k\). The exact normalized AP time coefficient of \((\cosh u-\cos p)^{-1}\) is \([e^{-u j}-e^{-u(T-j)}]/[\sinh u(1+e^{-uT})]\) for \(0\le j\le T\), extended AP. Multiplying by any spatial sine removes the denominator bound since \(|\sin k_i|\le\sinh u\). The temporal sine is the difference of two adjacent shifts; differences of exponentials divided by \(\sinh u\) stay bounded, including at AP seam via exact extension. The \(u=0\) case is the limit, no temporal zero on AP. Therefore all free time entries are uniformly bounded for each spatial momentum. Since \(\sum_t W(t)^2=O(1)\), Hilbert-Schmidt in time gives the required bound in each k fiber and then in full spatial Fourier. This is a *two-ended* bound only.

The reference center-pinned D_ref for small B,a,b differs from D_f by \(W K_{\rm ref}W\) with \(\|K_{\rm ref}\|\le C_B[\|B-I\|+|a|+|b|]\). Choose these small enough for Neumann on \((W D_f^{-1} W)K_{\rm ref}\); D_ref invertible and \(G_{\rm ref}=W D_{\rm ref}^{-1}W\) uniformly bounded by two-ended Woodbury. For any seam V the same factorization applies. Writing \(d_x=d(V_x,\{\pm I\})\), adjoint centers are exactly equivalent so \(\|\Delta H\|\le C\max_x d_x\), \(\|\Delta H\|_1\le C\sum_x d_x\). Cyclic determinant gives
\[
\frac{p(a,b,V)}{p(a,b,z)}
=|\det(I+G_{\rm ref}K_{V,z})|^{1/2}.
\]
Positive orientation is valid by \(m\downarrow0\) of the nonnegative physical Pf, and reference Pf is positive from invertibility. Globally log ratio is at most \(C\sum_x d_x\) since \(|\det(I+A)|\le e^{\|A\|_1}\), interpreting zero as \(-\infty\). If all \(d_x\le \delta\), \(\|G_{\rm ref}K\|\le 1/2\) for small fixed δ, and log ratio is at least \(-C\sum_xd_x\) by convergent log series. This avoids any pointwise claim of inverse control on general rough seam histories.

## 2. Auxiliary pressure cost of all-near-+center
Normalize each collar factor by its value at identity. Then \(w\le1\) by positive type, and on a uniform δ near-one-site chart with same signs on each adjacent pair, \(w\ge e^{-C\delta^2 n}\) by smoothness and a local maximum at identity. Holonomy loop coercivity \(E\ge c_B\sum_xd_x^2\) follows by summing bounded length commuting discrepancies around two nonparallel based loops, as in the massive note. For same-center chart coordinates y near 0 (take quaternion exponential so \(d_x\asymp |y_x|\) and normal Haar \(h(y)\,dy\)), let
\[
 Q(y)=\sum_{\langle xy\rangle}c_0|y_x-\operatorname{Ad}_{B_{xy}}y_y|^2 .
\]
Each edge action is this quadratic times \(1+O(\delta)\) uniformly on \(|y_x|,|y_y|\le\delta\), by comparing exponential coordinates locally on the group with its chordal norm. Uniform Hessian gap \(Q\ge c_B'\sum|y_x|^2\) follows simply by the infinitesimal limit of the holonomy energy bound. Also \(\|Q\|\le C\).

Split seam sites into good \(|y_x|\le\delta\) around either center and bad set R. Two opposite-sign adjacent good sites give a crossing plaquette near −I, forbidden by the actual collar; over each connected good component, one common center sign. Thus ≤\(2^{2+6|R|}\) sign assignments (both disjoint cuts; degree at most 6). The auxiliary Haar is *not* separately center-flip invariant on every site: this count preserves the fundamental Wilson and collar. From \(E\ge c_B\sum d_x^2\) and keeping only the good-good action,
\[
 E\ge (1-\eta)(1-C\delta)Q_{\rm good}+\eta c_B'\sum_{x\notin R}|y_x|^2+c_B''\eta\delta^2|R|.
\]
Take small \(0<\eta<1/4\). The good Gaussian matrix J_R is the principal compression of \(J_\varnothing=(1-\eta)(1-C\delta)Q+\eta c_B'I\) with good-to-bad incident diagonal pieces removed. Difference has rank ≤C|R|; J_R still has spectrum in [c_B'η,C]. Principal compression determinant comparison uses Schur complement upper \(C I_R\); removal changes log determinant by at most \(C|R|\log(C/\eta)\) because of the floor. Using \(h(y)\le h(0)\) on good sites and integrating bad Haar by ≤1, total sector integral is bounded by the full \(J_\varnothing\) Gaussian integral times
\[
 4\,[C \beta^{3/2}\eta^{-C}e^{-c_B''\beta\eta\delta^2}]^{|R|}.
\]
Sum over all R via binomial bound.

For the all-near-+identity region \(A_\delta\) on both cuts, \(E\le(1+C\delta)Q\), each \(h(y)\ge h(0)e^{-C\delta^2}\), and every collar weight has the lower bound above. The Gaussian with quadratic \((1+C\delta)Q\) has covariance norm O(1/β) uniformly. Gaussian correlation (or Šidák coordinate boxes inside the site balls) gives truncated fraction at least \((1-Ce^{-c_B\beta\delta^2})^n\). Log determinants of the two *full* Gaussian matrices differ by \(O_B(n(\eta+\delta))\) using uniform original Q gap; no factor exponential with fixed nonshrinking exponent in n is lost. Therefore
\[
 -n^{-1}\log\nu_\beta(A_\delta)
 \le C_B(\eta+\delta)+C\beta^{3/2}\eta^{-C}e^{-c_B''\beta\eta\delta^2}
 +Ce^{-c_B\beta\delta^2}+n^{-1}\log4 .
\]
Taking δ=η=A_B(\log β/β)^{1/3} with sufficiently large fixed A_B proves the needed pressure cost. In particular this result is compatible with the earlier exponentially small *upper* bound on the probability of a fixed all-site locking event; the loss per seam area vanishes, actual probability need not be close to one.

## 3. Combining estimates and sign status
For the upper massless pressure estimate use globally \(p/p_{\rm ref}\le \exp(C\sum d_x)\) and E≥c_B∑d². The previous uniform Gaussian-volume partition bounds at β/2 and β give auxiliary energy concentration \(P(E\ge u)\le e^{C_B n-\beta u/2}\). Consequently \(\log E_\nu e^{C_B\sqrt{n E}}=O_B(n/\sqrt\beta)\), by splitting at \(C_B\sqrt{n/\beta}\) for √E and using a Gaussian tail for its excess. For the lower, integrate only \(A_\delta\), where \(\log(p/p_{\rm ref})\ge -C n\delta\), and use the new pressure cost bound. Divide by n. All constants are independent of pulse amplitudes inside the fixed small box and the original amplitudes are not leaked into the crossing Wilson/collar factors.

The same two-ended anchored determinant gives normalized uniform third derivative bounds for \(\log p_{\rm ref}\) with respect to pulse amplitudes: it is the log determinant of \(I+(W D_f^{-1}W)K_{\rm ref}\) relative to constant free Pf, one trace-class derivative leg O(n) and bounded operator inverse. Thus a sign-certified negative infinite free Hessian at m=0 yields a strict fixed finite cross contrast per area. Replacing B=I by irreducible small B changes that contrast per area by \(O(\|B-I\|)\), again by anchored differentiation, uniformly N. The theorem would then yield an actual massless native negative reflection square along β=4log N, at exact finite cutoffs; it still would not imply a cutoff-uniform magnitude for such half-bump witnesses under physical normalization. The original N48 and mixed-grid numerical diagnostics are superseded for the sign by the separate interval certificate. No assessment change.
