# Sharp use of the joint adjoint-insertion error

At fixed cutoff let \((p,d)=(\mathcal P',\mathcal D')\) be the two actual adjoint thermal means as in [the audit](RG_ADJOINT_WARD_FINITE_WINDOW_SCOPE.md). The original \((P,D)\) obeys the joint error model \(|P-p|+|D-d|\le\epsilon\). If \(d>\epsilon\), the exact possible range of the original ratio \(P/D\) in this model is the min and max of
\[
 \frac{p-\epsilon}{d},\quad \frac{p+\epsilon}{d},\quad
 \frac{p}{d-\epsilon},\quad \frac{p}{d+\epsilon}.
\]
For any convex combination of the diamond vertices, the ratio is a convex combination of their ratios with denominator-weighted coefficients. Equivalently the error on \(P-q D\) is at most \(\epsilon\max(1,|q|)\), attained on a vertex. Thus an existence bracket requires original-coupling adjoint endpoint means \(p_L<-\epsilon,p_R>\epsilon\) and a denominator floor \(d>\epsilon\) throughout the window. If \(|p|\le\epsilon\), sign is not determined even at an exactly known positive \(d\).

The value comparison cannot establish uniqueness or a slope for the native mass ratio. At constant \(d>\epsilon\) consider the strictly monotone reference numerator \(p(h)=\sigma h\) and allowed original polynomial \(P(h)=\sigma h+\epsilon T_k(h/r)\) for \(|h|\le r\). Within \(|h|\le\min(r,\epsilon/(2\sigma))\) the alternating extrema of \(T_k\) force an increasing number of native zeros as \(k\) grows. Both are compatible with the exact error model. To derive a stable single root needs a true original mass derivative contrast, not differentiation of the clock-analytic approximation. No unrestricted adjoint endpoint means or denominator floor have been computed at the necessary precision.
