# Actual finite-shell weak-coupling harmonic pressure coefficient

Use #253's kernel and #157's normalized positive body \(W\) at fixed lattice, real mass in its bare cap, fixed geometry/cuts/penalty \(k=\lambda\beta\), and the complete Haar prior. Source pin: October RG/Patch.lean lines 110–178, RG/Block.lean lines 26–69 at b379615f559643d30b49fb2e05e1efb83d755fc8. There is one literal October gauge block at outer ratio L in this conditional body. For L=9 the fermion body is the #157 collapsed composition of two ratio-three contacts; there is no composition of intermediate gauge blocks. Neither illustrative ratio need be chosen by the outer Calendar.

## Literal gauge saddle and tags

Fix a spanning forest of the fine graph rooted at every coarse site, one root per component, and fix its links to identity by a gauge transformation equal to 1 at each root. Root-covariance leaves the predictor density, \(W\), and fine action unchanged. This is exact Haar reduction: successively removing tree leaves replaces tree-link Haar variables by vertex gauge coordinates, and independently multiplying each remaining link on both ends by the resulting fixed group elements preserves its Haar measure. There is no extra gauge Jacobian. Exponential coordinates near the unit fixed field have the ordinary smooth product Haar density.

At \(V=1\), each tag's nonnegative cost is \(S_f(U)+\lambda\sum_e\operatorname{price}(Q_e^{-1})\). If it vanishes, \(U\) is flat. At every flat \(U\) both open source predicates, usesMin and usesBest, hold: contractible frame routes agree, the unique anchored minimizing frame is true transport, and all connectors equal straight coarse transport. Thus both tag factors are uniform and all tag predictions coincide. If coarse \(Q=1\), every coarse winding loop is trivial, hence fine flat holonomies are trivial; the fine gauge values at all coarse centers must agree since every coarse link is identity. Normalize the trivialization to 1 at those roots. The rooted slice therefore has just one zero-cost field, \(U=1\). To see the positive gap outside any fixed neighborhood, suppose costs of fields and tags there tend to zero. Compactness yields a flat cluster point. Near this point all cut predicates switch to their open minimum branches (minimum price is continuous; frame minimizers converge by compactness and uniqueness). The predictors there are continuous and coincide, so the cluster point must be the excluded fixed vacuum. All original fallbacks remain in the integral but are thus exponentially small at fixed volume.

For anchored frame infinitesimals \(f_x\) near zero and fine link infinitesimals \(A\), the original mean score's quadratic part averages \(\tfrac12|f_x+T^l_{xy}(A)-f_y|^2\) over all patch pairs and route orders \(l\). The Hessian in \(f\) is strictly positive on \(f_{\rm center}=0\) (complete graph Laplacian). The implicit-function theorem yields the smooth minimizing frame near the vacuum, since compactness forces every global minimizer into its local chart. The route-order average satisfies \(\bar T_{yx}=-\bar T_{xy}\). The literal linearization and bond optimum are
\[
 f_x=-\operatorname{mean}_y\bar T_{xy}+\operatorname{mean}_y\bar T_{0y},\qquad
 (PA)_e=\sum_x w(x)\bigl[f_{b,x}+T_{{\rm straight},b+x,e}(A)-f_{b+e,x}\bigr].
\]
Here \(b\) is the embedded fine base of \(e\), and \(w\) is the actual J-fold convolution; the bond minimizer at nonzero mean is exactly the normalized weighted quaternion mean. Hence \(P\) is the actual predictor differential, and all tags have identical predictions throughout the needed open chart. There is no Gaussian between-tag term.

## Normalized finite-volume Laplace coefficient

Use coarse Cartan probe \(V_e(h)=\exp(ihB_e\sigma_3)\). The second-order coefficient for the corresponding chord is unchanged since angle and chord have first derivative 1 and no second-order difference at zero. The joint quadratic action on the rooted slice is
\[
\tfrac12\|dA\|^2+\tfrac{\lambda}{2}\|PA-hB\|^2.
\]
The Wilson nulls are closed one-forms. A closed periodic form splits as a fine coboundary plus a constant harmonic form by cycle sums. On these forms, \(PA\) is the induced coarse-root coboundary plus \(L\) times the harmonic form because the connector depends only on endpoint transport. If \(PA=0\), coarse cycles kill the harmonic form and the gauge potential is common on the roots. After subtracting that common constant, a coboundary preserving all forest edges vanishes. Thus \(H=d^*d+\lambda P^*P>0\) on the rooted slice. Put \(m_B=\lambda H^{-1}P^*B\), and let \(J_W=D^2\log W|_{U=1}\) on the same slice.

Set \(h=y/\sqrt\beta\), \(A=x/\sqrt\beta\). The normalized conditional gauge law converges to \(N(ym_B,H^{-1})\), also with two \(y\) derivatives and the insertion \(\beta(W/W(1)-1)\). Indeed near the fixed vacuum the zero-source cost is bounded below by \(c|A|^2\) and the source changes it by at most \(C(|h||A|+h^2)\). Thus the scaled integrand is dominated by \(\exp[-c|x|^2+C|y||x|+Cy^2]\) on bounded \(y\) intervals. At most a fixed polynomial in \(x,y\) is incurred by two scaled derivatives of the actual noise exponent. Constant conjugation kills the first derivative of \(W\) at identity; its scaled second-order insertion is uniformly bounded by \(C'|x|^2\) on the same chart. Outside the local chart the fixed-volume strict gap survives an \(O(\beta^{-1/2})\) source change; at most polynomial powers of beta from derivatives and insertion leave the contribution exponentially small. This proves dominated convergence for the needed derivatives, not just convergence of pressure values. After common \(\beta^{-\dim/2}\) scaling, every true conditional denominator has a strictly positive Gaussian limit. Ordinary Haar factors at the saddle are common, and \(W(1)\) cancels in the full contrast.

For \(\Delta=\mathcal C_F-\mathcal C_G\), one obtains, in \(C^2\) in the real variable \(y\) on bounded intervals,
\[
 \beta\Delta(y/\sqrt\beta)\longrightarrow
 \tfrac12(E_{0}[x^TJ_Wx]-E_y[x^TJ_Wx])
 =-\tfrac{y^2}{2}J_W(m_B,m_B).
\]
The trace \(\operatorname{Tr}(J_WH^{-1})\) cancels between normalized expectations with the same covariance; it was not removed by changing the normalization. Thus the actual finite-shell integrated quadratic coefficient tends to \(-J_W(m_B,m_B)/2\).

## Nonzero harmonic channel and the parity stripe

For \(B_e=1\) on all temporal links and 0 elsewhere, the uniform fine toron \(A_0=1/L\), brought to rooted gauge, is a zero-cost linear solution, hence exactly \(m_B\) for every fixed positive \(\lambda\). Gauge invariance of \(W\) allows evaluating \(J_W\) in its original uniform representative. The adjoint charged angle of the fine link is \(t=2h/L\), so
\[
 \boxed{\lim_{\beta\to\infty}[h^2]\Delta
       =-2\,\partial_t^2\log W_{\rm AP}(0)/L^2.}
\]
The companion modular witness for \(N=6,L=3,m=1/2592\) gives \(-2\cdot546/9\equiv279\pmod{1201}\); for one outer \(N=18,L=9,m=10^{-6}\) gauge block with the collapsed fermion contact it gives \(-2\cdot927/81\equiv1578\pmod{1801}\). These are exact nonzero residues, not real-sign estimates.

The harmonic direction is not the full parity stripe. Coarse translation invariance makes the harmonic and nonzero transverse components orthogonal for the final quadratic form (the rooted choice can equivalently be made on its quotient; invariance refers to the original gauge-invariant form). The parity stripe has half-amplitude harmonic component, so the boxed contribution divided by four is known, but the remaining transverse contribution can in principle cancel it. This local result also does not control scaled \(y=t\,\mathrm{monitor}\to\infty\), uniformly growing volume, or the original outer reset budget. Next calculate the transverse term with the actual \(P\) and Wilson body Hessian, then seek uniform estimates.

## The leading connected three-mark, separately from the seagull

The same saddle proof controls normalized moments at \(y=0\) uniformly in \(\eta\in[0,1]\), since \(W^\eta\) is smooth, strictly positive and bounded at fixed volume. Write \(a_B=P^*B\), \(\Sigma=H^{-1}\), \(Y_B\) for the linear noise mark defined above, and \(X_{BB}\) for its seagull mark. Then
\[
 \sqrt\beta\,Y_B\to a_B^Tx,\quad
 \beta(\log W-\log W(1))\to\tfrac12 x^TJ_Wx,
 \quad x\sim N(0,\Sigma)
\]
jointly with the needed moments. The subtraction in the cumulant is essential. Wick contraction at centered Gaussian gives
\[
 \boxed{
 \lim_{\beta\to\infty}\beta^2\kappa_\eta(Y_B,Y_B,\log W)
   = a_B^T\Sigma J_W\Sigma a_B.}
\]
Indeed \(\operatorname{Cov}((a_B^Tx)^2,x^TJ_Wx)=2a_B^T\Sigma J_W\Sigma a_B\), with the disconnected product \((a_B^T\Sigma a_B)\operatorname{Tr}(J_W\Sigma)\) canceled by the actual mean subtraction. The use of \(1/2\) in the \(\log W\) jet removes the 2. In contrast \(X_{BB}=\sum_e B_e^2+O(|A|^2)\) because each scalar predictor part has zero first derivative at the vacuum. Hence \(k\kappa_\eta(X_{BB},\log W)=O(\beta^{-1})\) at fixed volume and has no leading slope. Multiplying the displayed connected three-mark by \(-k^2/2\) gives exactly the integrated coefficient already proved by the source-derivative argument. For the harmonic witness \(\lambda^2 a_B^T\Sigma J_W\Sigma a_B=4\partial_t^2\log W_{\rm AP}(0)/L^2\), an exact nonzero normalized physical coefficient.
