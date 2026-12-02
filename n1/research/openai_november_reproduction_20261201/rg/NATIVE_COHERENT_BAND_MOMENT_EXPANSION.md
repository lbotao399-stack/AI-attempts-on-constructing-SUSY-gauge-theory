# Coherent low-band leakage by a finite centered spectral expansion

Use the same adjacent-slice operators \(W,W',D,D',J\) as in [row-weighted spectral leakage](NATIVE_ROW_WEIGHTED_SPECTRAL_LEAKAGE.md). Fix \(a>d\ge0\), \(P'=1_{[a,\infty)}(W')\), and an arbitrary coherent column matrix \(G\) supported on the left in \(Q=1_{[0,d]}(W)\). No commutation of \(G\) with \(W\) is needed. Put \(c=d/2\) and \(A=P'(W'-c)^{-1}\) on high support (zero elsewhere). The identity \(P'=A(W'-W)+A(W-c)\) iterates to
\[
 P'G=\sum_{n=0}^{m-1}A^{n+1}(W'-W)(W-c)^nG+A^m(W-c)^mG .
\]
This follows by substituting \(P'(W-c)^n G=A(W'-W)(W-c)^nG+A P'(W-c)^{n+1}G\) at each step. The final term has norm at most \([d/(2a-d)]^m\|G\|_{\rm HS}\), since the centered factor has low-band norm at most \(d/2\). Apply the actual difference \(((D')^\dagger J+J^\dagger D)/2\) to every successive column. The same high-side factorization and \(\sup_{\lambda\ge a}\sqrt\lambda/(\lambda-c)^{n+1}=\sqrt a/(a-c)^{n+1}\) show
\[
 \|P'G\|_{\rm HS}
 \le \tfrac12\sum_{n=0}^{m-1}
  (a-c)^{-n-1}\big[\sqrt{2a}\|J(W-c)^nG\|_{\rm HS}+\|J^\dagger D(W-c)^nG\|_{\rm HS}\big]
  +[d/(2a-d)]^m\|G\|_{\rm HS}.
\]
Thus a genuinely coherent original \(G=QC\) can be tested via finitely many curvature-weighted centered moments, without pinching or assuming that its eigencomponents remain orthogonal. For a fixed band ratio it takes \(O(\log N)\) terms to push the truncation error below any given inverse power. The same proof allows positive-law RMS norms across backgrounds by Minkowski. If there is no initial band restriction, the displayed identity still holds with the actual remainder \(\|A^m(W-c)^mG\|\) in place of the geometric estimate. This does not bound the marked moments at the physical current scale by itself.
