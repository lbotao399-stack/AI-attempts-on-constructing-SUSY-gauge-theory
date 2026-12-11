# B08.5 research: signed Schur counts for the clipped physical mass contrast

2026-12-11, 02:12 UTC checkpoint. Finite-matrix comparison on a separated hard block of the actual Hermitian soft-coordinate representation. No change to the physical regulator, gauge law, sources, or score. This compares a clipped contrast, not the full ambient signed response.

Fix the same transported reference frame and marked soft projection \(P\) at both ends of a physical edit. Write one endpoint as
\[
 A=\begin{pmatrix}D&C\\C^*&H\end{pmatrix},\quad
 K=D-CH^{-1}C^*,\quad M=CH^{-2}C^* .
\]
Assume only \(\operatorname{spec}(H)\cap(-\delta,\delta)=\varnothing\) at this endpoint. Set \(0<u<\delta\), \(G_\pm=I+(1\mp u/\delta)^{-2}M\); thus \(I\le G_-\le G_+\). The hard block may have both signs. No inverse of the full massless \(A\) is used.

For \(|x|\le u\) the exact Schur map of \(A-xI\) is
\[
 K(x)=K-x[I+C H^{-1}(H-xI)^{-1}C^*].
\]
The bracketed form lies between \(G_-\) and \(G_+\): on each signed hard eigenvalue \(h\), the ratio to \(h^{-2}\) is \(h/(h-x)>0\), and \(1/(1+u/\delta)\le h/(h-x)\le1/(1-u/\delta)\); these bounds imply the stated squared bounds. For \(0<t<u\), Sylvester inertia gives the exact hard-subtracted count
\[
 n_{|\cdot|>t}(A)-\dim H=n_+(K(t))+n_-(K(-t)).
\]
This includes threshold zeros with strict counting, so no exceptional configurations are dropped. For \(K_\pm=G_\pm^{-1/2}K G_\pm^{-1/2}\), that count lies between \(n_{|\cdot|>t}(K_+)\) and \(n_{|\cdot|>t}(K_-)\). In particular signed physical Schur return is inside \(K\) before any norm bound.

Use the actual Cayley physical mass contrast \(f(t)=\frac14\log[(t^2+a^2)/(t^2+b^2)]\), \(0<a<b\), and \(g(A)=f(\min(|A|,u))\). The hard-subtracted clipped trace \(F_u(A)=\operatorname{Tr}g(A)-\dim H\,f(u)\) is bracketed by \(\operatorname{Tr}g(K_+)\) and \(\operatorname{Tr}g(K_-)\), by integrating the above strict counts against \(f'(t)\), starting at \(\dim P\,f(0)\). This does not identify the original hard subspace with a spectral subspace of \(A\).

For \(G\ge I\), the positive and negative absolute eigenvalues each contract under \(K\mapsto G^{-1/2}KG^{-1/2}\): compare strict inertia of \(K\mp tG\) and \(K\mp tI\) at each threshold. For nonsingular \(K\), their summed logarithmic loss is exactly \(\log\det G\). Since \(0\le t f'(t)\le1/2\), even after clipping,
\[
 0\le\operatorname{Tr}g(K)-F_u(A)\le\tfrac12\log\det G_+.
\]
For singular \(K\) the inequality follows by continuity from nonsingular Hermitian perturbations of \(K\) with \(H,C\) fixed. This bound can be sharpened by retaining the two generalized spectra instead of their log determinant envelope.

Consequently for two actual endpoints with one frame and one clipping threshold, write \(d_i=\frac12\log\det(G_{+,i})\). Then
\[
 \Delta\operatorname{Tr}g(K)-d_1\le\Delta F_u(A)
 \le\Delta\operatorname{Tr}g(K)+d_0 .
\]
The additive comparison \(|\Delta\operatorname{Tr}g(K)|\le\|K_1-K_0\|_1/(4a)\) follows from the eigenvalue trace-norm perturbation inequality and \(|g'|\le1/(4a)\) off the corners. Keep the signed form if available. With a spectral reference at endpoint 0, \(C_0=0\) and \(d_0=0\): the upper estimate costs no leakage metric at the reference endpoint. The effective edit is then exactly the projected edit minus the genuine quadratic hard return. Under common gauge conjugation of the endpoints and frame all spectra, counts and determinant costs are unchanged; the frame cannot be arbitrarily reset between endpoints.

Integer diagnostic: 98,000 real \(3\times3\) hard/soft threshold cases with both signs of the hard block, checked against sign variations of the independent exact characteristic polynomial. Both inertias and the metric count ordering were tested, 294,000 checks total, including 2,984 Schur threshold singularities. The argument above, not the diagnostic, handles complex Hermitian matrices and higher rank.

Remaining native burden: prevalence of controlled hard separation in the unconditioned original law, actual projected/return source cost under the marked measure, and the high-frequency residual \(f-g\). In particular a finite clipped bound does not certify B08.5. The comparison uses neither an inverse on a kernel nor a clipped law in place of the true ensemble.
