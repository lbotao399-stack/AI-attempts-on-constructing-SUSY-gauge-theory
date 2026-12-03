# Ratio-three coherent curl increments and true conditional projection

Work on the same [fixed flat toron](RG_COMPACT_TORON_LOW_CURVATURE_VARIANCE.md), with charge-sector covariant shifts \(T_\mu\). The ratio-three block average obeys the exact operator identity
\[
 F_{3L}=F_L\,G_L,\qquad G_L=\prod_\mu(1+T_\mu^L+T_\mu^{2L})/3.
\]
Thus the larger curl average is the parallel-transported mean of 81 smaller subbox averages on the **same field**, not 81 new plaquette draws. For an anchored smaller subbox inside the larger one, volume overlap is exactly \(L^4\); the trace of the single-site cross covariance is
\[
 \operatorname{Tr}\operatorname{Cov}(C_L,C_{3L})
   =\frac3\beta((3L)^{-4}-n_{\rm harm}/N^4)
   =\operatorname{Tr}\operatorname{Var}(C_{3L}),\qquad 3L\le N.
\]
Indeed on nonzero Fourier modes the trace of the exact curl projector is three, and character orthogonality reduces the cross trace to the overlap of the two box weights (remove any harmonic, where both factors are one). This also applies to any constituent subbox after its transport. Hence
\[
 \operatorname{Tr}\operatorname{Var}(C_L-C_{3L})
   =\frac3\beta[L^{-4}-(3L)^{-4}].
\]
The full matrix cross covariance need not equal the full variance because the curl projector depends on momentum direction; equality of traces does not imply independent increments.

For true conditional projection, take the **decimated** coarse field. At a coarse momentum let the alias block be indexed by fine \(p\), exact field coordinates \(C_p\) with native covariance \(\beta^{-1}P_p\), and coarse mark \(Y=\sum_p F(p)C_p\) in a unitary alias convention with its common factors absorbed into \(F\). Then the physical retained covariance is \(\beta^{-1}G\) with \(G=\sum_p |F(p)|^2P_p\) and the exact conditional expectation is
\[
 \mathbb E[C_p\mid Y]=\overline{F(p)}P_p G^+Y .
\]
The conditional covariance between alias entries \(p,q\) is
\[
 \beta^{-1}\{\delta_{pq}P_p-\overline{F(p)}F(q)P_pG^+P_q\}.
\]
The inverse is the Moore–Penrose inverse in the actual range, including possible rank defects at special torons. In contrast, if one conditions on **all** overlapping coarse-filter translates at the original spatial resolution, every nonzero-filter mode is exactly recoverable; multiplying by the filter response is not conditional elimination. These are exact positive Gaussian same-history mark formulas, not an interacting signed coarse law.

An exact diagnostic of matrix nonorthogonality is \(N=4,L=1\), trivial toron and one real color. In the convention \(q_\mu=z_\mu-1,\ F_3=\prod_\mu(1+z_\mu+z_\mu^2)/3\), the \((12,13)\) component of \(\beta\,\operatorname{Cov}(C_1,C_3)\) is \(-67/248832\), whereas \(\beta\,\operatorname{Cov}(C_3,C_3)\) there is \(145487/705438720\). Their difference is \(-41929/88179840\), obtained by summing \(q_2\overline q_3/\lambda\) over fourth roots of unity with the corresponding filters. The increment is correlated even though the two total traces match.
