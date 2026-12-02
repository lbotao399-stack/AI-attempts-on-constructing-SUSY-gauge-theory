# A uniform odd spectral exclusion in the compatible strict subpole strip

Use the original positive AP transfer on the physical Gauss space,
with fermion parity decomposition \(T=T_+\oplus T_-\).
On the compatible strict subpole cubic tori of
[the original winding theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/subpole_winding.md#L4-L9),
take \(-b/\beta\le m\le0\), \(b<b_{\rm pole}\).
Its unmarked temporal half difference and
[the original parity identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_winding.md#thermal-parity-and-energy)
give
\[
 p_-=\operatorname{Tr}T_-^N/Z_{\rm AP}
     =(1-Z_{\rm P}/Z_{\rm AP})/2
 \le C_c e^{-cN/\beta},\qquad 0<c<b_{\rm pole}-b.
\]
This is a native parity probability, not a pointwise statement
about the signed fine Pfaffian.

For any bounded parity-odd Hermitian canonical mark \(O\) on the
same transfer (or exactly polar transported to it), its reflected
positive norm at time \(d\) is an even/odd sum of the two trace
orientations. Schatten Hölder inside these parity sectors gives
\[
 H_N(d)\le \|O\|^2\big[p_-^{d/N}+p_-^{1-d/N}\big].
\]
In fact, for the portion on \(|E|\le\gamma\) a stronger bound
is uniform in \(0\le d\le N\):
\[
 H_N(d;|E|\le\gamma)
 \le \|O\|^2p_-\big[e^{d\gamma}+e^{(N-d)\gamma}\big].
\]
For every indexed pair \(i\) even, \(j\) odd in this band,
both oriented Boltzmann factors
\(\lambda_i^{N-d}\lambda_j^d\) and
\(\lambda_j^{N-d}\lambda_i^d\) are bounded by
\(\lambda_j^N\) times the corresponding indicated exponential,
since \(|\log(\lambda_i/\lambda_j)|\le\gamma\).
Summing over \(i\) costs at most \(\|O\|^2\); then sum odd states.
No comparison of hypothetical low-energy eigenspaces is needed.

In particular at any clock the true moving band
\(\gamma=K\log N/N\) is at most
\(2C_c\|O\|^2 N^Ke^{-cN/\beta}\); even
\(\gamma=\eta/\beta\) is suppressed if \(\eta<c\).
This is an upper bound for bounded native odd canonical marks
and for polynomial-norm sums with their actual prefactor, not
merely fixed-support Euclidean fields. For a literal Euclidean
finite stencil, first identify its bounded canonical odd mark
and apply at its actual translated lags. The result does not
cover the unknown tuned history, different spin closure, or
unbounded marked transfer factors without further estimates.
