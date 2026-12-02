# Mesoscopic mixed odd defects on the original thermal history

Retain the [actual mixed half-step setup](ODD_MIXED_HALFSTEP_NATIVE_TEST.md), with the same \(B,T=B^\dagger B,T'=BB^\dagger,U,O,X,Z=\operatorname{Tr}T^N\) and the common physical positive support. For \(1\le\ell\le N/2\), use \(B_\ell=B T^{(\ell-1)/2}=U T^{\ell/2}\) and
\[
 E_\ell=XB_\ell-B_\ell O,\qquad
 Z M_\ell=\|(T')^{(N-\ell)/2}E_\ell\|_{\rm HS}^2
               +\|E_\ell T^{(N-\ell)/2}\|_{\rm HS}^2.
\]
No transfer is replaced: the powers are of the original \(T\) on the same two arcs. The previous mixed square calculation applies with half-step spectral labels \(\lambda_i^{\ell/2}\) and endpoint weights \(\lambda_i^{N-\ell}+\lambda_j^{N-\ell}\). In particular \(M_\ell\ge\tfrac12\|X-UOU^\dagger\|_\rho^2\); minimizing over all Hermitian \(X\) gives the Sylvester map \((T')^\ell X_*+X_*(T')^\ell=2B_\ell OB_\ell^\dagger\). The excess from any constrained trial is exactly
\[
 M_\ell(X,O)-M_\ell^*
 = C'_{X-X_*}(0)+C'_{X-X_*}(\ell).
\]
Indeed after completing the square its spectral factor is \((\lambda_i^{N-\ell}+\lambda_j^{N-\ell})(\lambda_i^\ell+\lambda_j^\ell)/(2Z)\), precisely the sum of the two Gram weights. The unconstrained optimizer is not assumed local.

Let \(q_O\) be the original normalized native zero-clock spectral law and \(g=|\log\lambda_i-\log\lambda_j|\) under that law. Writing \(K(g,\ell)=\cosh[(N/2-\ell)g]/\cosh(Ng/2)\), direct substitution gives
\[
 \frac{M_\ell^*}{C_O(0)}
  =\mathbb E_{q_O}\!\left[(1+K(g,\ell))\tanh^2(\ell g/2)\right].
\]
The ratio of the one-\(\ell\)-clock defect spectral weight \(1-K(g,\ell)\) to the displayed integrand is \(\tanh((N-\ell)g/2)/\tanh(\ell g/2)\), between \(1\) and \((N-\ell)/\ell\) by monotonicity and concavity of \(\tanh\) for positive arguments. Equal labels contribute zero to both. At an even midpoint \(M_{N/2}^*=C_O(0)-C_O(N/2)\) exactly.

Since \(1+K(g,\ell)\ge1\), any trial with finite \(M_\ell\) certifies the low-gap and midpoint bounds
\[
 q_O(g\ge\Lambda/N)\le \frac{M_\ell}{C_O(0)\tanh^2(\ell\Lambda/(2N))},\qquad
 \frac{C_O(N/2)}{C_O(0)}
 \ge \operatorname{sech}(\Lambda/2)
 \left[1-\frac{M_\ell}{C_O(0)\tanh^2(\ell\Lambda/(2N))}\right]_+ .
\]
For odd \(N\), use the nearest integer, whose \(\cosh\) numerator only increases the bound. If \(\ell/N\to0\) and \(M_\ell\le c(\ell/N)^2 C_O(0)\) with fixed \(c>0\), choose \(\Lambda=4\sqrt c\) to obtain a limiting midpoint ratio at least \((3/4)\operatorname{sech}(2\sqrt c)\). For \(c=0\) all positive spectral weight is at zero gap. A fixed macroscopic \(\ell/N\) permits a fixed normalized error threshold. The general upper calibration \(M_\ell^*\le\ell^2M_1^*\) follows from the decrease of \(K\) in the clock and \(\tanh(\ell u)\le\ell\tanh u\). This does not provide a favorable approximation by a feasible local trial or show that the exact intrinsic optimized defect is small. Absolute source normalization and the actual tuned-history mixed norm estimate remain open.
