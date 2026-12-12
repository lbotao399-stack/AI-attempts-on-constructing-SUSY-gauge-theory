# R182: a positive transfer model blocks inversion of the time differences

D06 Issue #300 / PR #303, original Wilson–Majorana research. This file is
a counterexample **to a proof inference**, not to Wilson or D06.
At fixed \(0<q<1\), take the positive two-state transfer \(T_q=\operatorname{diag}(1,q)\)
and the off-diagonal unit insertion \(A=\sigma_x\), centered exactly in
the thermal trace. Its reflected square and actual connected covariance
on the circle of period \(N\) are both
\[
 g_q(t)=\frac{q^t+q^{N-t}}{1+q^N},\quad 0\le t<N .
\]
Every coupled matrix element has a nonzero log gap. Multiply by a small
amplitude \(\delta_N\) by inserting \(\sqrt{\delta_N}A\) on each side.
For \(N=k^4,\ \ell=k^2,\ q=1-1/\ell,\ \delta_N=1/k\), all tested
fixed-distance reflected squares tend to zero, and the full covariance
is at most \(\delta_N\). The exact weighted first and higher variation
bounds are \(O_j(\delta_N)\) by (4) of
[the signed argument](signed_temporal_variation182.md). The pointwise
\(d^j|\Delta^j|\le C_j\delta_N\) follows either by the same transfer
derivative bound or directly by \(u^j e^{-u}=O_j(1)\). Nevertheless its
time absolute sum is at least a constant times \(\delta_N\ell\to\infty\):
the geometric series has total \((1+q)(1-q^N)/((1-q)(1+q^N))\).

Even a nonzero time Fourier component at an intermediate scale grows.
For \(z=e^{2\pi i/\ell}\) and \(\ell\mid N\), direct summation gives
\[
 \sum_{t=0}^{N-1}\delta_N g_q(t)z^t
  =\delta_N\,\frac{1-q^N}{1+q^N}\,\frac{1-q^2}{|1-qz|^2}
  \ \gtrsim\ \delta_N\ell .
\]
With \(q=1-1/\ell\) the numerator \(1-q^2\ge1/\ell\), and
\(|1-qz|^2=(1-q)^2+2q(1-\cos(2\pi/\ell))\le(1+4\pi^2)/\ell^2\);
the finite-temperature ratio is bounded below as \(N/\ell\to\infty\).
This detector has exact zero average. Controlling the differentiated
observable is not control of the original physical normalization.

A distinct **mixed** example also makes the covariance itself have
exact time mean zero. Use the tensor product of the \(r=1-1/N\) and
\(s=1-1/N^2\) factors, \(c_N=\sum_t g_r(t)/\sum_t g_s(t)\), and
\(A=\sqrt{\delta_N}(\sigma_x^{(1)}+\sqrt{c_N}\sigma_x^{(2)})\),
\(B=\sqrt{\delta_N}(\sigma_x^{(1)}-\sqrt{c_N}\sigma_x^{(2)})\).
Then \(G_{AB}=\delta_N(g_r-c_Ng_s)\); both self-reflected squares have
the plus sign instead. The mixed correlation has zero average
identically; both insertions have no zero transfer-gap entry.
Uniformly for \(t/N\to x\), \(g_r(t)\to(e^{-x}+e^{-(1-x)})/(1+e^{-1})\),
\(g_s(t)\to1\), and \(c_N\to2\tanh(1/2)\). The resulting nonconstant
continuous profile minus its mean has strictly positive absolute
integral. Thus the weighted variations still tend to zero while
\(\sum_t|G_{AB}(t)|\asymp\delta_N N\).
The exact rational tests compute these mixed covariance coefficients
without introducing rounded eigenvalues or amplitudes.

If a chosen comparison problem already has a summable leading profile
with positive transfer, tensor with an independent slow factor and use
the sum of the two centered insertions. Covariances add exactly; the
small factor need not appear in the leading pointwise profile. This
explains why free Gaussian summability does not fix the inference.
One possible missing input is quantitative small-\(|\log(\lambda_k/
\lambda_i)|\) reflected power mass for the actual prelimit word,
including the zero and near-zero thermal windows: tightness in the
ordered \(R\)-limit alone is insufficient. None of these toys
identifies a slow mode of the physical Wilson transfer.
