# Reflected terminal comparison: compensated path with an actual fluctuation/response test

Use the original C14 terminal projection \(P\) and its genuinely reflected-tree projection \(P^\theta\) on the **same** original AP overlap gauge history. Keep the physical \(m>0\), \(\tau=t\asymp 1/N\), original Wilson/collar measure \(w\), and the literal separated Majorana-converted left and right packets. Write \(\Delta=P^\theta-P,\ T_s=t(P+s\Delta),\ B_s=I+T_s\), \(F_s=D_m+T_s\), and \(q_s=p(F_s)>0\). This path is only a comparison of the two terminal conventions, not a substitute for the original one. Use the previous exact identity
\[
 (1+m)\operatorname{Re}F_s^{-1}=B_s^{-1}+(1+m)C_s,\quad C_s\succeq0.
\]

## Exact hard principal-angle factor, including widely separated terminal spaces

For equal rank \(r\), let \(\vartheta_j\) be the principal angles of the true two subspaces in the complex spin-color Hilbert space, counting multiplicity. On a nontrivial two-plane in their standard principal-angle decomposition, \(P+s\Delta=(1-s)P+sP^\theta\) has trace 1 and determinant \(s(1-s)\sin^2\vartheta_j\). On coincident subspaces the block contributes \(1+t\), with no extra factor; the common orthogonal complement contributes 1. Consequently
\[
 \frac{\det B_s}{(1+t)^r}
 =\prod_{j=1}^r\left[1+\frac{t^2s(1-s)}{1+t}\sin^2\vartheta_j\right],
 \quad
 0\le\log\frac{\det B_s}{(1+t)^r}
 \le\frac{t^2s(1-s)}{2(1+t)}\|P-P^\theta\|_{\rm HS}^2.
\]
This comparison is exact in the actual terminal paths and remains valid even on admitted configurations with order-one operator difference. It bounds only the explicit hard factor, not the propagated source nor the massless inverse.

## Remove the hard fluctuation before comparing the actual functions

Let \(\widehat\mu_s\) have normalized density proportional to \(w\,\widehat q_s\), with the pointwise compensated positive weight
\[
 \widehat q_s=q_s\left(\frac{\det B_s}{(1+t)^r}\right)^{-1/[2(1+m)]}.
\]
At both endpoints this is the exact original or actual reflected terminal law, since the correction equals 1 pointwise. At intermediate \(s\) it differs from the uncompensated distribution by a bounded factor \(e^{O(rt^2)}\), not by an unknown gauge normalizer. Differentiating cancels the hard term **before** taking any covariance:
\[
 \frac{d}{ds}\log\widehat q_s=\frac t2\,\chi_s,\qquad
 \chi_s=\operatorname{Tr}(\Delta C_s).
\]
In particular the Hellinger-vector path satisfies
\[
 \|\sqrt{d\widehat\mu_1}-\sqrt{d\widehat\mu_0}\|_2
 \le\frac t4\int_0^1 \sqrt{\operatorname{Var}_{\widehat\mu_s}\chi_s}\,ds .
\]
At fixed cutoff \(m>0\) all width derivatives are legitimate under the compact integral and literal finite row bounds. This form can detect a small law change even if a positive absolute upper envelope for \(\chi_s\) is large but nearly constant. No variance control is asserted.

Let \(R_s\) be the actual same-history **literal signed** reader using \(F_s^{-1}\) in the prescribed pointwise formula. For one separated pair its derivative is \(-t\langle f,F_s^{-1}\Delta F_s^{-1}g\rangle\), and the literal fixed coefficients and any independent contacts are carried linearly across. Since \(-P-P^\theta\preceq \Delta\preceq P+P^\theta\), define \(L_s=\|(P+P^\theta)^{1/2}F_s^{-*}f\|\) and \(J_s=\|(P+P^\theta)^{1/2}F_s^{-1}g\|\) for each pair, carrying its original norm weight in a sum if needed. The true endpoint comparison obeys
\[
 |\mathbb E_{\mu_1}R_1-\mathbb E_{\mu_0}R_0|
 \le t\int_0^1 \mathbb E_{\widehat\mu_s}(L_sJ_s)\,ds
 +\frac t2\int_0^1
      \sqrt{\operatorname{Var}_{\widehat\mu_s} R_s
             \operatorname{Var}_{\widehat\mu_s}\chi_s}\,ds .
\]
The second term comes from differentiating the *normalized* expectation, not replacing it by a pointwise minimum or dropping the genuine source response. It tests only the fluctuation of the compensated signed score in its own true native measure; the first still has both actual transported endpoints. A verified lower in the reflected theory transfers only if it dominates these physical-scale errors. This neither establishes such a reflected lower nor signs or bounds the unrestricted errors.
