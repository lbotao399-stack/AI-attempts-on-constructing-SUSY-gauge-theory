# B08.5: the cluster-only pressure dominates the original linear rank-two deflation

Use the original admitted, normal adjoint AP overlap \(D\), the literal coisometry \(Q\), \(P=Q^\dagger Q\), \(A=D+\alpha P\), and \(a=b\alpha\in[a_-,a_+]\) as before. The physical body is the original nonnegative \(p_A=\operatorname{Pf}(\mathcal C A)\). Fix \(h\in(0,1]\), and use its genuine spectral cluster \(E=\mathbf1_{[0,h/b]}(|D|)\), \(H=1-E\), \(U=Q|_E\), \(V=Q|_H\), and \(d=\dim_{\mathbb C}E\), \(r=\operatorname{rank}_{\mathbb C}U\). Both dimensions are even under the original quaternionic reality. Define
\[
 m_h=(h+a)/b,\quad B_h=D+m_hE,\quad \rho=h/(h+a).
\]
Here \(B_h\) is the positive estimating contact which adds no mass on the genuine hard space, not the original physical pivot.

## Exact low Schur pressure including one removed singular pair

Set \(C_H=D_H+\alpha V^\dagger V\) and \(M=1+\alpha VD_H^{-1}V^\dagger\). The true low Schur is \(L=D_E+\alpha U^\dagger M^{-1}U\), with the original \(D_E\) untouched. Both \(M^{-1}\) and the Woodbury formula exist and
\[
 \|M^{-1}\|\le1,\qquad
 \|C_H^{-1}\|\le(b/h)(1+a/h).
\]
The standard full block factorization is exact:
\[
 A=
 \begin{pmatrix}1&\alpha U^\dagger V C_H^{-1}\\0&1\end{pmatrix}
 \begin{pmatrix}L&0\\0&C_H\end{pmatrix}
 \begin{pmatrix}1&0\\C_H^{-1}\alpha V^\dagger U&1\end{pmatrix}.
\]
The triangular factors and their inverses have norms bounded in terms of fixed \(h,a_\pm\), not \(N\) or any low inverse. Thus for \(g=b\sigma_{\min}(A)\) on regular original fields,
\[
 g^{-1}\le C_h\left(1+(b\,\sigma_{\min}(L))^{-1}\right)
\]
if \(d>0\), and \(g^{-1}\le C_h\) if \(d=0\). Here and below an empty hard block is omitted, with determinant one; the same estimate then follows from \(A=L\).

Write the \(d/2=k\) paired singular values of \(L\) in descending order as \(\ell_1,\ldots,\ell_k\). Each is at most \(m_h\); all after the first \(r/2\) are at most \(h/b\) by rank comparison to \(D_E\). The multiplicity statement uses the exact quaternionic symmetry of this Schur complement, not Hermiticity of \(L\). The two relevant coefficients are
\[
 |\det_{\mathbb C}L|^{1/2}=\prod_{j=1}^k\ell_j,\qquad
 {|\det_{\mathbb C}L|^{1/2}\over b\,\sigma_{\min}(L)}
     ={1\over b}\prod_{j=1}^{k-1}\ell_j.
\]
The second expression is the canonical nonnegative continuous extension if one pair, or more, is zero. The original physical orientation is the nonnegative half-root of its determinant, by the compatible strictly accretive regularization; no individual sign of \(C_H,L\) is inferred.

Since \(\det C_H=\det D_H\det M\), \(|\det M|^{1/2}\le(1+a/h)^{r_Q/2}\), and \(D_E+m_h I\) has every singular value at least \(m_h\), it follows that
\[
 \boxed{\quad
 \frac{p_A/g}{p_{B_h}}
 \le C(h,a_\pm,r_Q)\,\rho^{(d-r-2)_+/2}.
 \quad}
\]
For example the deflated term costs at most
\(\rho^{(d-r-2)_+/2}/(b m_h)\); the ordinary term costs at most \(\rho^{(d-r)/2}\). This proves the bound on all regular original fields without replacing the original angles or source. The exact rank-two minimum-Kramers shift price \(p_A/g\) is positive and extends at zero as the product of all paired singular values of \(A\) except the smallest, divided by \(b\). The estimate includes that extension: for each fixed field use \(A+\epsilon I\), \(D_H+\epsilon I\) in the hard formula, and comparison with the same \(p_{B_h}\); take \(\epsilon\downarrow0\) before any integration. The ordinary bound is continuous. The limiting estimates on norms and singular multiplicities use the *fixed original* \(E\); they do not require continuity of the spectral projection across varying gauge fields.

## Genuine normalized consequence and missing physical supplier

Let \(Z_A=\int p_A\,d\mu_g\) and \(Z_B=\int p_{B_h}\,d\mu_g\) use the exact same original gauge density. Thus
\[
 {\mathbb E}_A[g^{-1}]
 \le C_h\,{Z_B\over Z_A}\,
   {\mathbb E}_{B_h}\rho^{(d-r-2)_+/2}.
\]
The expectation on the left ignores exact-zero \(p_A\) histories by definition; the right also controls their raw deflated numerator when they have positive bare measure. The original pivot gap event has its actual angular inclusion
\(\{g<t\}\subset\{E\ne0,\ \mu_h\le C h^{-1}\sqrt t\}\) at \(t<c h^2\). For any measurable gauge event \(\mathcal F\),
\[
 \Pr_A(g<t,\mathcal F)\le C_h\,t\,{Z_B\over Z_A}\,
 {\mathbb E}_{B_h}\!\left[
  {\bf1}_{\mathcal F\cap\{E\ne0,\mu_h\le C h^{-1}\sqrt t\}}
  \rho^{(d-r-2)_+/2}\right].
\]
In particular a **bounded** relative filtered partition \(Z_B/Z_A\) is sufficient for the needed original gap tightness, without postulating a small-angle tail. A fixed \(p_{B_h}\)-probability of any fixed-good-capture set suffices for that ratio by the previous capture lower comparison; an independent partition argument could also do it. The original soft-taper mean-square error \(\mathbb E_A\min(1,\kappa^8/g^{10})\) is then \(O(\kappa^{4/5})\) as \(\kappa\downarrow0\): the bounded density tail \(\Pr_A(g<t)\le C_h t\) gives a dyadic bound with split at \(g=\kappa^{4/5}\) (or use \(\min(1,(\kappa^{4/5}/g)^{10})\le\kappa^{4/5}/g\)). No filtered partition ratio or physical mass closure is claimed. This isolates a true comparison without the all-mode bulk mass penalty, not a modification of the canonical measure.

The accompanying exact replay tests 42,606 paired-product configurations, including zero and capture-deficient pairs, and 252 four-dimensional cubic shell bounds for the localization companion. It checks algebra and shell counts only.
