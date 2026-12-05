# Exact high-mode excision in the terminal physical source probability

A scope reduction of actual C14, not a uniform law for low eigenfunctions. Use the same overlap fine \(D\), actual gauge-covariant \(P=Q_b^\dagger Q_b\) of finite terminal rank \(r\), and \(t=(bc_b)^{-1}\) of the [actual terminal scalar criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f5a70c8095f2c7d8b055e1ace2926872500021e4/n1/research/overlap_adjoint_20261205/terminal_normalization_equivalence.md). No change to the chosen measure or original microscopic sign kernel. Let \(E_{\le a/b}\) be the orthogonal spectral projector of \(|D|\) at the indicated fine, scale-matched physical threshold, \(a>0\). \(E\) commutes with chirality and the quaternionic antiunitary because \(|D|^2=(D+D^\dagger)/2\), and with every analytic function of \(D\).

At \(0<m<1\) write \(X_m=D_m^{-1}-1\) as before and \(X_{m,\mathrm{lo}}=X_m E_{\le a/b}\), \(X_{m,\mathrm{hi}}=X_m(1-E_{\le a/b})\). These are both accretive and compatible with the charge. Define a positive *low-only comparator*, not a replacement law, by
\[
 L_m(U)=\operatorname{Pf}(CD_m)
        \sqrt{\det_{\operatorname{ran}P}\!\left(I+t P X_{m,\mathrm{lo}}P\right)} ,
\]
where the root is the positive oriented branch. Let \(H_m(U)=\operatorname{Pf}(C[D_m+tP])\) be the ordinary original terminal comparator (multiply by its specified harmless \(c_b^{r/2}\) factor if using the literal top-source coefficient instead).

**Claim.** For all originally admitted fields,
\[
 e^{-r/(2c_ba)} L_m(U) \ \le H_m(U)\
   \le e^{\,r/(2c_ba)+rt/2} L_m(U).
\]
The pointwise comparison, including both sides as finite *raw* quantities, extends to \(m=0\); after gauge integration it preserves all originally admitted sectors, including those giving zero original Pfaffian but nonzero terminal source. Hence the true terminal top-source ratio is bounded along the physical sequence if and only if the integrated \(L_0/Z_N(0)\) ratio is bounded, at fixed resolution and any fixed \(a>0\).

**Proof.** Normal GW \(D\) implies on each eigenvalue \(d\), \(\operatorname{Re}d=|d|^2,\ |1-d|\le1\), and
\[
 |m+(1-m)d|^2=m^2+(1-m^2)|d|^2 .
\]
It follows that \(\|X_{m,\mathrm{hi}}\|\le b/a\) uniformly \(m\), even if the low part has arbitrary zero modes. Compress \(I+t(X_{m,\mathrm{lo}}+sX_{m,\mathrm{hi}})\) to \(P\), for \(0\le s\le1\); it is strictly accretive with inverse norm at most one. Both determinant and its chosen root are positive by the matching quaternionic real-nozero homotopy, or by the exact local activity Pfaffian in its adapted basis. The modulus of the derivative of half its log determinant in \(s\) is at most \(rtb/(2a)=r/(2c_ba)\). This also makes no division by any *physical* covariance eigenvalue at \(m=0\). Next add the contact \(tI\) in the same compressed covariance to obtain \(I+tP D_m^{-1}P\); along the added contact the derivative of half log lies between zero and \(rt/2\) by accretivity and inverse norm. The determinant lemma for the true added positive scalar mass gives \(H_m\), with the physical Pfaffian sign fixed as at no activity.

For the massless extension, \(\operatorname{Pf}(CD_m)\) times the normalized low Pfaffian is rational in \(m\) at every fixed field, since \(E_{\le a/b}\) is fixed in \(m\) and a finite Gaussian source Pfaffian is a polynomial in entries of the covariance. The comparison just proved bounds it uniformly near zero by the finite continuous ordinary raw Pfaffian, so its apparent pole is removable. Thus the pointwise limiting low comparator exists including saturated fields and is nonnegative. For each finite cutoff dominated convergence follows from the matching norm bound of the exact finite Pfaffian \(H_m(U)\); no model for the low density or high-mode locality is substituted. The original physical top-source scalar is consequently captured within a deterministic cutoff-independent factor at fixed terminal ranks. This restricts the real analytical target to source overlap in the physical near-zero spectral window, not to near-zero counts alone, and supplies no estimate on that overlap yet.

**Neutral sector refinement.** At vacuum-positive fields the contact-subtracted low covariance is anti-Hermitian and chirality odd. Its compressed low comparator is precisely the product over physical quaternionic singular values \(s_j\) of the projected chirality block, \(\mathrm{Pf}(CD)\prod_j(1+t^2s_j^2)\). The neutral localized hierarchy can then be bounded by the same positive localized elementary symmetric coefficients already used in the exact contact source bounds. At nonzero index, nonneutral saturation remains visible in \(L_0\), with its actual projector \(P\) and no arbitrary truncation of spin, color, or physical observable. 


## Exact fine vacuum-null replacement

Let \(V_0=\ker D\), \(q=\dim_\mathbb C V_0\), \(E_0\) its projector, and \(\Pi_0=\lim_{m\downarrow0}m^{-q/2}\operatorname{Pf}(CD_m)>0\) with the true oriented massless reduced fermion factor. Put \(A=P E_0 P|_{\mathrm{ran}P}\), \(W=\mathrm{ran}(A)\). Then \(q,\dim W\) are even by quaternionic compatibility. If \(\dim W<q\), the low comparator vanishes at \(m=0\), because its determinant root grows at most \(m^{-\dim W/2}\) while its original vacuum factor vanishes like \(m^{q/2}\). If \(\dim W=q\), then the exact massless raw coefficient is
\[
 L_0(U)=\Pi_0\,t^{q/2}
      \det\nolimits_W(A)^{1/2}\,
      \det\nolimits_{W^\perp\cap\mathrm{ran}P}
       \left[I+tP_{W^\perp}X_{0,\mathrm{lo},\mathrm{reg}}P_{W^\perp}\right]^{1/2},
\]
where the regular massless covariance is taken only on \(0<|D|\le a/b\). In the compressed low matrix use \(X_{m,\mathrm{lo}}=(m^{-1}-1)E_0+X_{m,\mathrm{lo},\mathrm{reg}}\). The determinant Schur complement in \(W\) therefore has leading factor \(m^{-q}\det_W(tA)\); its inverse on \(W\) drives the bounded cross terms to zero. The regular massless compression is anti-Hermitian and quaternionic, so the second factor is finite, positive, and unambiguously agrees with the continued orientation. This formula also covers \(q=0\) with empty determinant. It quantifies the original low-window null-sector contribution through the actual eigenfunction overlap determinant; high modes are uniformly harmless above. The earlier zero-mode detection criterion \(\ker D\cap\ker Q_b=0\) is precisely the condition \(\dim W=q\), not an assumption that these fields are absent. A true C14 theorem now needs an integrated estimate for both this weighted spectral product and the vacuum-positive near-zero part on the same physical trajectory.


Independent scoped audit accepted the pointwise and integrated comparisons, the rational removal at physical zeros, and the exact kernel Schur formula. It also gives a useful unpolarized overestimate that still keeps eigenfunction weights. On vacuum-positive fields, for \(Y=P X_{0,\mathrm{lo}}P\),
\[
 \frac{L_0(U)}{\operatorname{Pf}(CD)}
 =\det(I+t^2Y^\dagger Y)^{1/4}
 \le\left(1+\frac{t^2\|Y\|_{\rm F}^2}{r}\right)^{r/4}.
\]
By rank-one decomposition \(\|Y\|_{\rm F}\le \|Y\|_1\le
 \sum_{0<|d|\le a/b}\frac{|1-d|}{|d|}\|Pv_d\|^2\), in an orthonormal spectral basis \(v_d\). In the saturated part \(\det_W(A)=\prod_{i=1}^q\cos^2\theta_i\), the principal angles \(\theta_i\) between the true kernel and retained terminal space. This is exact source resolution and carries geometric suppression independent of bare mode counts; it is not an estimate of either contribution in the interacting law.


### Suppression of truly localized low modes by the actual block profile

For a \(b^4\)-site cell the actual nested covariant averaging places the same coefficient \(b^{-2}\) on every fine site followed by an isometric color transport; different cells have disjoint fine supports. For any normalized fine vector \(v\), with an arbitrary support subset \(S\) of \(s\) fine sites and tail \(\|v|_{S^c}\|\le\epsilon\),
\[
 \|Pv\|=\|Q_bv\|\le \min\{1,b^{-2}\sqrt{s}+\epsilon\}.
\]
Indeed, on a cell the triangle and Cauchy–Schwarz inequalities give the \(b^{-2}\sqrt{|\mathrm{cell}\cap S|}\) bound times the norm of \(v\) in that cell; sum squared norms on disjoint cells, then use contraction of \(Q_b\) on the tail. A stronger version replaces \(s\) by \(\max_\mathrm{cell}|\mathrm{cell}\cap S|\). No average transport cancellation or deterministic source alignment is required. If normalized eigenvectors have tails uniformly bounded by \(C e^{-R/\ell}\) on distance-\(R\) shells about their centers (with the corresponding \(L^2\) tail bound), then the shell-wise \(L^1\) norm is at most \(C'\ell^2\) in dimension four; sum shells of width \(\ell\) using \(|S_j|^{1/2}\lesssim((j+1)\ell)^2\). This gives terminal overlap \(O((\ell/b)^2)\) in norm for such genuinely localized modes. For saturated kernel vectors \(v_i\), Hadamard's inequality in their actual orthonormal basis yields \(\det_W(A)^{1/2}\le\prod_{i=1}^q\|Q_b v_i\|\). Hence the same localization factors enter multiplicatively for true zero-mode saturation, not only for the vacuum-positive test. These deterministic estimates do not assert localization of physical gluino modes or the required integrated reduced-Pfaffian ratios. They distinguish rare localized dislocations from extended near-zero waves with comparable fine eigenvalues without modifying the projected source.
