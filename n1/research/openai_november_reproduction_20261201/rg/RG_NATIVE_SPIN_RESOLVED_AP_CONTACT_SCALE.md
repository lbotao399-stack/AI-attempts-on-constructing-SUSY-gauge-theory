# Native spin-resolved AP contact scale and the antipodal comparison factor

Retain the original flat periodic-spatial, AP-temporal Wilson–Majorana field, equal spatial source sites and Wilson conventions of RG_NATIVE_AP_WILSON_CONTACT_OBSTRUCTION. Let \(N\ge4\) be even and \(m=\mu/N,\ |\mu|\le1\). Write \(s=t/N\), assume a fixed \(\delta\le s\le1/2\) with \(\delta>0\), and set \(h=\nu^2/N^2\) in the comparison scalar kinetic form, \(0\le\nu\le\nu_*\) fixed (AP invertibility allows \(h=0\)). Normalize \(L=2\sum_{\rho}(1-\cos p_\rho)\). All quantities here are the actual fixed-field **independent onsite bare mass** Hessians, not a gauge average or the electric/magnetic Ward mark.

For spatial momentum \(k\) use the earlier \(w=1+m+\sum_i(1-\cos k_i)\), \(v^2=\sum_i\sin^2 k_i\), \(\cosh E=(w^2+1+v^2)/(2w)\), and write \(y=NE\). Define
\[
 D_s(y)=\frac{\int_s^{1-s}e^{-uy}\,du}{1+e^{-y}},\qquad
 C_s(y)=\frac{e^{-sy}+e^{-(1-s)y}}{1+e^{-y}} .
\]
The scalar and temporal-gamma components of the exact original Wilson inverse at the equal spatial sites are
\[
 A=N^{-3}\sum_k \frac{N(w-\cosh E)}{2w}\frac{E}{\sinh E}D_s(y),
 \qquad B=N^{-3}\sum_k\frac{1}{2w}C_s(y).
\]
The two actual spin-channel sums \(B\pm A\) are positive. In fact, in every spatial mode, using the exact identity \((w-\cosh E)^2+v^2=\sinh^2 E\),
\[
 \frac{C_s(y)}{2w}-
 \left|\frac{N(w-\cosh E)}{2w}\frac{E}{\sinh E}D_s(y)\right|
 \ \ge\ \frac{e^{-(1-s)y}}{w(1+e^{-y})}.
\]
This is the backward AP image, valid by continuity at the massless zero mode. At \(k=0\), \(E=|\log(1+\mu/N)|\), so \(y\le2,\ w\le5/4\); this single mode gives \(B\pm A >N^{-3}/32\) for both signs. No cancellation among the nonzero modes can reduce that bound. For the upper bound, \(B\pm A\le2 B\) and \(E\ge c|k|\) on the centered spatial cube: near the origin use the sine-square term in \(2\sinh(E/2)=\sqrt{(w-1)^2+v^2}/\sqrt w\), and away from it there are no doublers for \(|m|\le1/4\) and the parameters range over a compact set. Consequently the sum is bounded by a summable exponential in \(|Nk|\) when \(s\ge\delta\). It follows, uniformly in the indicated real masses, that
\[
 -H_{\rm Pf}(0,t)=6(B+A)(B-A)\asymp_\delta N^{-6}.
\]
The \(6\) is the original Majorana half times the spin-color degeneracy. Equivalently this is a positive product of the two actual spin channels, not a positive spinless resolvent.

The scalar AP lower-form block at the same sites is
\[
 K_N=N^{-2}\sum_k \tfrac12 \frac{E_K}{\sinh E_K}D_s(N E_K),
 \qquad \cosh E_K=1+\frac{\nu^2/N^2+2\sum_i(1-\cos k_i)}2 .
\]
It obeys \(K_N\asymp_{\delta,\nu_*}N^{-2}(1-2s)\) for \(s<1/2\), including \(t=N/2-O(1)\): the upper bound uses \(D_s(y)\le(1-2s)e^{-\delta y}\) and \(E_K\ge c|k|\); the lower follows from the nonnegative summands and the zero mode with bounded \(NE_K\). Thus the tight size comparison to the actual scalar cross coefficient \(H_{\rm kin}=3K_N^2\) requires the additional factor
\[
 \frac{-H_{\rm Pf}}{H_{\rm kin}}\asymp_{\delta,\nu_*}
 \frac{1}{N^2(1-2s)^2}\qquad(\delta\le s<1/2).
\]
At the antipode the scalar cross coefficient vanishes **exactly**, while the spin product still has the uniform \(N^{-6}\) margin. This rules out any uniform two-sided comparison with only the engineering factor \(N^{-2}\) up to the antipode, even after correcting the overall sign and using the actual scalar regulator. It also exhibits specifically the temporal gamma channel that is missing from the scalar cross-reading.

## Explicit physical-limit coefficient

Set \(\omega_n(\xi)=\sqrt{\xi^2+4\pi^2|n|^2}\), \(n\in\mathbb Z^3\). Uniformly for \(|\mu|\le1,\ \nu\in[0,\nu_*]\) and \(\delta\le t/N\le1/2\),
\[
 N^3 A=\tfrac{\mu}{2}\sum_{n\in\mathbb Z^3}D_s(\omega_n(\mu))+O_\delta(N^{-1}),
 \quad N^3 B=\tfrac12\sum_{n\in\mathbb Z^3}C_s(\omega_n(\mu))+O_\delta(N^{-1}),
\]
\[
 N^2 K_N=\tfrac12\sum_{n\in\mathbb Z^3}D_s(\omega_n(\nu))
             +O_{\delta,\nu_*}((1-2s)N^{-1}).
\]
The \(D_s\) integral fixes the massless \(\omega=0\) values without division by zero. To justify the remainders on \(|k|\le\epsilon\), use the expression for \(\sinh(E/2)\) and the Lipschitz Euclidean norm to get \(|NE-\omega_n|\le C(1+|n|)^2/N\), and Taylor the remaining smooth factors: \(N(w-\cosh E)=\mu+O((1+|n|)^2/N)\), \(w^{-1}=1+O(1/N+|k|^2)\), and \(E/\sinh E=1+O(|k|^2+N^{-2})\). The same estimate for \(NE_K\) follows using the scalar \(\sinh(E_K/2)\) formula. Both the actual and limiting arguments are bounded below by \(c|n|\), and \(C_s,D_s\) and their first derivatives are bounded by \(C_\delta e^{-c_\delta |n|}\) between the arguments (with an extra \(1-2s\) for \(D_s\)). Sum the exponentially weighted polynomial errors. Outside the small cube each contribution is exponentially small in \(N\), and so is the missing infinite-lattice tail. The limits describe the full finite physical-time AP image, not merely its forward pole.

The replay uses directed actual Wilson Fourier data at even \(N=4,6,8\) with zero and nonzero signed physical masses, scalar comparison masses 1 and 2, all positive times through the antipode, and both raw spin channels. It checks the exact channel-margin identity up to rounding enclosure, the finite zero-mode floor and scaled bounds at the indicated finite tests. These are fixed-field mathematical statements, not a physical Ward endpoint or score.
