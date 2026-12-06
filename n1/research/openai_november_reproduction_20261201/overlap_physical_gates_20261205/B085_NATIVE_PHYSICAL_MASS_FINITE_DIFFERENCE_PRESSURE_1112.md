# Physical-mass finite-difference supplier for the native annealed separated two-mass estimate

This is a new reduction of the 10:42 soft pressure, not an estimate of its expectation. Keep the actual massless AP contact \(A=D+\tau P\), \(\tau=2/(b-1)\), width \(b\asymp N\), fixed-rank real terminal \(P\), and the original single marked gauge history. Use the genuine physical \(D_m=mI+(1-m)D\) and *the same unmodified terminal* \(A_m=D_m+\tau P\). Put \(p_m(U)=|\operatorname{Pf}(CA_m(U))|\). All comparison masses are strictly positive and auxiliary; no physical vacuum, source derivative, contact, or sampled gauge law is replaced.

For any fixed integer \(k\ge3\), there is a fixed \(a_k>0\) and a cutoff-uniform \(C_{k,r}\) such that for large \(b\)
\[
 \mathcal P_k(U)\le C_{k,r}\,\mathcal W_k(U),\qquad
 \mathcal W_k(U)=\prod_{j=1}^k p_{m_j}(U)^{\,(-1)^{j+1}\binom kj},
 \qquad m_j=\frac{\sqrt{j\,a_k}}b .
\]
Here \(\mathcal P_k=\det[(A^\dagger A)^k+b^{-2k}I]^{1/(4k)}\) is the exact positive filtered pressure from 10:42. Products and ratios are evaluated pointwise on the *same* gauge link history. In particular \(\mathcal W_k\) is not a product of partition functions; no independence of histories is used. Every massive Pfaffian in \(\mathcal W_k\) is nonzero even at massless kernel strata.

**Fixed-terminal comparison without a volume penalty.** The GW circle gives \(\Re D=D^\dagger D\) and \(\|D\|\le1\). Write \(Y_m=(1-m^2)A^\dagger A+m^2I\), \(X_m=A_m^\dagger A_m\). Exact expansion with the two matrices in their literal order gives
\[
 X_m-Y_m=-\tau m(1-m)(D^\dagger P+PD)+(2m\tau+m^2\tau^2)P .
\]
Its range lies in \(\mathrm{im}\,P +D^\dagger\mathrm{im}\,P\), of rank at most \(2r\). Its norm is \(O(m\tau+m^2\tau^2)\). On the other hand \(\Re A_m=mI+(1-m)D^\dagger D+\tau P\succeq mI\), giving \(X_m\succeq m^2I\), and \(Y_m\succeq m^2I\) directly. Thus at the selected masses \(m\asymp b^{-1}\), \(X_m\) and \(Y_m\) are mutually bounded by a constant factor in Loewner order. Moreover \(Y_m^{-1/2}X_mY_m^{-1/2}-I\) has rank at most \(2r\). Its determinant is bounded above and below by constants depending on the fixed rank, not the fine volume. Using the unitary \(C\), for each of the selected masses,
\[
 p_m\asymp_{k,r}\det Y_m^{1/4}
   =\prod_{\ell}\sqrt{(1-m^2)s_\ell^2+m^2},
\]
with \(s_\ell\) the massless skew Takagi singular values counted once per pair. This bound uses neither an artificial scalar shift nor removal of the terminal; it has no extraneous \((1-m)^{O(b^4)}\) factor.

**High-order subtraction in the physical mass-squared variable.** For \(x>-1/k\) define
\[
 \Psi_k(x)=\sum_{j=1}^k(-1)^{j+1}\binom kj\log(1+jx)
   =(k-1)!\int_{[0,1]^k}\frac{x^k}{(1+x\sum_i t_i)^k}\,dt .
\]
The identity is the kth finite difference from zero, multiplied by \((-1)^{k-1}\); the term at zero is zero. On \(x>0\) this is strictly increasing, with \(\Psi_k(x)\sim(k-1)!x^k\) at zero and \(\Psi_k(x)=\log x + c_k +o(1)\) at infinity, because the signed binomial coefficients sum to one. Consequently there is \(d_k>0\) with
\[
 \Psi_k(d_k y)\ge F_k(y):=\frac1k\log(1+y^k),\qquad y\ge0.
\]
One proof is that \(\Psi_k^{-1}(F_k(y))/y\) is continuous and finite on \((0,\infty)\) and has finite positive limits at both ends by the displayed asymptotics. Take \(a_k=2d_k\) or any larger fixed constant.

For \(s_\ell>0\), put \(y=b^{-2}/s_\ell^2\) and \(x=a_k b^{-2}(s_\ell^{-2}-1)\). Since the signed exponents sum to one, the product formed from the square-root spectral surrogates for the massive Pfaffians equals \(\prod_\ell s_\ell \exp[\frac12\sum_\ell\Psi_k(x_\ell)]\). The high-order filtered budget equals \(\prod_\ell s_\ell \exp[\frac12\sum_\ell F_k(y_\ell)]\). For \(s_\ell\le 1/\sqrt2\), \(x_\ell\ge d_k y_\ell\), so the first exponent dominates. For \(s_\ell>1/\sqrt2\), including the possible \(s_\ell>1\) of the contacted operator, both \(y_\ell\) and \(|x_\ell|\) are \(O_k(b^{-2})\) and \(1+jx_\ell>0\) uniformly. Both \(F_k(y_\ell)\) and \(|\Psi_k(x_\ell)|\) are \(O_k(b^{-2k})\) by the integral formula and elementary logarithm bounds. Their sum over \(O(b^4)\) pairs is bounded. This proves the product comparison in the absence of zero singular values; it also proves it for arbitrary singular lists by continuity of the massive and filtered surrogate factors at \(s_\ell=0\). The determinant comparison is valid pointwise there as well, so the massless Pf is never divided out. The same asymptotics give an upper comparison of the surrogate to an order-\(k\) filtered pressure at a larger fixed factor times \(1/b\), if needed.

Combining with 10:42 gives, in actual separated scalar source units, \(\left|\partial_{st}\operatorname{Pf}(C\widetilde A_{sf+tg})|_0\right|\le C b^2\|f\|_\infty\|g\|_\infty\,\mathcal W_k\). At physical broad amplitude \(b\|f\|_\infty,b\|g\|_\infty=O(1)\), it is enough to bound \(\mathbb E_{w_{\rm nat}}\mathcal W_k\) in the original physical positive normalization (or the requested absolute marked normalization). There is still no proof of this annealed pressure. The new criterion uses ordinary, well-defined positive physical valence masses and high-order cancellation of the UV contribution while keeping their same-field covariance. Bounding each separate massive partition at its own mass, or using a single positive mass whose analytic UV price grows with volume, does not establish this criterion. Connected/mixed matching and B08.5 remain open; no score update.
