# Native full-slab odd trial from the same even AP source

Let \(T=F^\dagger K F\) be the positive full Wilson slab, including its actual spatial factor \(F\) and electric kernel \(K\). Take a gauge-independent on-site odd involution \(O\) with \(O^\dagger O=I\); for example the local color-singlet three-Majorana involution in the original Fock convention. It commutes with the pure electric kernel; if Gauss projection is included it also commutes with that projection by gauge invariance. For actual even columns \(\psi\) carrying the unchanged opposite AP arc,
\[
 A=K^{1/2}F\psi,\quad D=K^{1/2}[F,O]\psi,\qquad
 \langle O\psi,TO\psi\rangle_{\rm HS}=\|OA+D\|^2_{\rm HS}.
\]
The odd and even equal-time norms are the same. Thus the true bulk spatial factor remains in the signed overlap \(2\operatorname{Re}\langle OA,D\rangle\), and the extra square is nonnegative. If the signed overlap divided by \(\|T\|\|\psi\|^2\) is bounded below by \(-\epsilon\) (including the factor 2), then the odd full-slab Rayleigh ratio is at least \(u_{\rm even}-\epsilon\). Alternatively \(\|D\|\le\eta\|A\|\), \(\eta\le1\), gives \(u_{\rm odd}\ge(1-\eta)^2 u_{\rm even}\). Combining with the [full-slab propagation assay](ODD_NATIVE_FULL_SLAB_RAYLEIGH_ASSAY.md) specifies the needed actual signed endpoint insertion at accuracy \(O(\log N/a)\). The overlap has not been bounded at that scale and no normalized odd separated norm on the tuned trajectory follows yet.
