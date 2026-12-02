# Fixed-volume Ward row margins need not be uniform on the logarithmic ray

This finite positive-transfer comparator isolates a limitation of extrapolating a fixed-\(N\) flat comparison. It is not a sign prediction for the interacting Wilson–Majorana histories.

For \(t=N/3\) use the complete AP two-clock kernel
\[
 K_N(E,t)=\frac{e^{-Et}+e^{-E(N-t)}}{1+e^{-EN}},\qquad
 d_N(E)=-\partial_0^c K_N(E,t)
 =\sinh(E)\frac{e^{-Et}-e^{-E(N-t)}}{1+e^{-EN}}>0.
\]
Take \(E_\pm=\log 2\pm a/\beta\) for fixed \(a>0\). The two trial rows share the same full reading \(p=9K_N(E_+,t)+K_N(E_-,t)\), but their electric readings are \(Q_+=9K_N(E_+,t)\) and \(Q_-=K_N(E_-,t)\). Each reading is a positive sum of exact transfer doublets, with the two source planes exchanging assignments between rows. Both AP images remain in every term.

Use the normalized derivative row matrix with rows \((\partial_0^c p/p,\partial_0^c Q_\pm/p)\). Its determinant has the sign of \(d_N(E_-)-9d_N(E_+)\). At fixed \(N\), sending \(\beta\to\infty\) gives
\[
 -s_N\begin{pmatrix}1&0.9\\1&0.1\end{pmatrix},\qquad
 s_N=\frac34\frac{1-2^{-N/3}}{1+2^{-N/3}} .
\]
It has negative determinant and its smallest singular value exceeds \(0.8s_N/\sqrt{2.82}>1/4\) for \(N\ge36\) (use determinant over the Frobenius bound, with strict inequality). On any ray \(\beta\to\infty,\ \beta=o(N)\), the ratio of derivative kernels is
\[
 \frac{d_N(E_-)}{d_N(E_+)}
  = \exp\!\left(\frac{2aN}{3\beta}\right)(1+o(1)),
\]
since both energies approach \(\log 2\) and the second arcs remain exponentially suppressed relative to the first. The determinant is eventually positive, in particular for \(4\log N\). At \(\beta=bN\) the crossover in the limiting row sign is at \(b=2a/(3\log9)\); equality needs the lower-order terms. Thus a uniform singular margin of the compact leading matrix and an \(O(\beta^{-1})\) absolute bound on the separate energy shifts do not control the orientation of the actual normalized rows. Both common full norms agree exactly in this example, so the issue is the relative gap shift of the competing channels. A sufficient replacement would control their difference at scale \(1/N\) with a small enough coefficient, or prove the required running-scale orientation separation directly.
