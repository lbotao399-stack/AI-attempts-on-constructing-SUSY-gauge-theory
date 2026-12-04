# High-order native thin-contact lower bound by an exactly contractive filter

Use the positive stationary **original** marked scalar kinetic annulus form \(\mathcal H_\nu\) and thin source from RG_NATIVE_THIN_CONTACT_POSITIVE_CONVOLUTION. This proof avoids any replacement of the thin source in the conclusion. Keep fixed integers \(r,k\ge1\) (difference order, filter order), spatial unit direction \(z\), and let \(\mathcal T\) shift by \(z\). Define
\[
 W=\frac{1+\mathcal T+\dots+\mathcal T^{L-1}}L,\quad
 Q=(W^*W)^r,\quad R_k=I-(I-Q)^k,\quad
 b=(1-\mathcal T)^r\delta_0,\quad c=R_k b.
\]
The star here inverts shifts; this is also the adjoint with respect to the stationary marked seminorm. Quotient the Hilbert–Schmidt seminorm by its null space if needed. Since \(\mathcal T\) is unitary, \(0\preceq Q\preceq I\) and \(0\preceq R_k\preceq I\) in that space. In particular
\[
 \mathcal H_\nu(b,b)\ge\mathcal H_\nu(c,c).
\]
This also holds in Loewner order for every finite family of source profiles filtered by the same \(R_k\); all cross terms are on one history before integration. Positivity here is **spectral**, not positivity of the spatial taps. Thus it supplies the feature the earlier Richardson construction did not provide.

Because \(R_k=\sum_{j=1}^k(-1)^{j+1}{k\choose j}Q^j\) has no constant term in \(Q\), every summand contains \(r\) forward \(W\) factors. Move them onto \(b\), leaving a convolution of unit \(\ell^1\)-mass, and use the exact telescoping
\[
 W^r b=L^{-r}(1-\mathcal T^L)^r\delta_0,\qquad
 \|c\|_1\le (2^k-1)(2/L)^r.
\]
The stencil sits in the spatial interval \([-rk(L-1),rk(L-1)+r]z\). The remaining scalar source comparison is therefore in the prior near-diffusive window once \(2rk(L-1)+r\le\min(\epsilon\sqrt T,N/4)\).

## Controlled normalized error on the true thin response

For a scalar Fourier character with phase \(\theta\) in direction \(z\), \(\widehat W=w(\theta)=L^{-1}\sum_{j=0}^{L-1}e^{ij\theta}\). Identity (1) of the previous note, or direct pair expansion, gives
\[
 0\le1-|w|^2\le\frac{L^2-1}{12}|1-e^{i\theta}|^2 .
\]
Indeed \((1/2)E|e^{iS\theta}-e^{iS'\theta}|^2\) equals the left side, and telescoping gives the variance factor. The resulting squared-filter deficit is
\[
 0\le 1-\widehat R_k^2
  =(1-|w|^{2r})^k[2-(1-|w|^{2r})^k]
  \le 2\left[\frac{r(L^2-1)}{12}|1-e^{i\theta}|^2\right]^k .
\tag{1}
\]
For the scalar comparator write \(\mathcal D(b)=D_1=\sum_{x,y}b_xb_y f(y-x)^2\). Its \(\widehat{f^2}\) is positive and has the Gaussian weighted-momentum bounds in RG_NATIVE_HIGH_ORDER_SIGNED_CONTACT. Combining (1) with the scalar dipole lower bound yields
\(0\le D_1-\mathcal D(c)\le C_{r,k}D_1(L^2/T)^k\), with exactly zero bias for \(L=1\). Explicitly the extra character power \(2k\) raises the Gaussian shell moment by \(T^{-k}\); the original character power \(2r\) gives \(D_1\asymp f(0)^2T^{-r}\) for unit \(z\). This is a scalar normalization comparison, not an approximation of native thin values from above.

The original field-entry bound for the annulus and the signed \(\ell^1\) estimate now give
\[
 \mathcal H_\nu(b,b)\ \ge\ \mathcal H_\nu(c,c)\
 \ge D_1\left[3\nu(1)-C_{r,k} C_M
 \{(L^2/T)^k\mathbf1_{L>1}+(T/L^2)^r E_T\}\right].
\]
Choose \(L\) of order \(\sqrt T E_T^{1/(2(k+r))}\) if at least 2, otherwise take \(L=1\). In the latter case \(T^r E_T\lesssim E_T^{k/(k+r)}\); in the former the two errors balance at that same order. For the admitted strict strip and \(T=\beta^\gamma,\ 0<\gamma<1/2\), \(E_T\to0\), the enlarged filter fits the required window for fixed \(r,k\), its physical support shrinks, and a nonnegative mark whose mass dominates the indicated error gives a nontrivial lower bound on the **true microscopic** same-history thin scalar response. The full original scalar kinetic resolvent on that same thin input dominates the annulus by positive forms. For \(T\) too small or \(E_T\) not small, use the explicitly stated finite-window inequalities rather than the asymptotic claim.

The same spectral inequality in the marked Hilbert seminorm also bounds the matrix gap above by
\[
 0\preceq \mathcal H_\nu(b,b)-\mathcal H_\nu(c,c)
 \preceq 2\left[\frac{r(L^2-1)}{12}\right]^k
   \mathcal H_\nu((1-\mathcal T)^k b,(1-\mathcal T)^k b),
\]
in the finite-family Gram interpretation. This singles out an exact \(k\)-derivative native quantity for a two-sided comparison, without claiming to estimate it. The argument requires genuine positive translation stationarity of the whole mark. It makes no inverse comparison for a fixed anchored law, no signed Pfaffian lower bound, no contact reconstruction outside the scalar kinetic Hessian and no score claim.
