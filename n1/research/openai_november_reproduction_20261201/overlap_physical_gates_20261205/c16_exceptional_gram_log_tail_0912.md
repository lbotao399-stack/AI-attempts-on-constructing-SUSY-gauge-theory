# Native second-block exceptional-space Gram and logarithmic pressure criterion

2026-12-11 09:12 UTC. Fixed-history source Schur reduction on the physical overlap second-block quadratic form. No score change.

Set \(A=D_m+\frac34Q_{12}^\dagger Q_{12}\), with \(D_m=mI+(1-m)D\), \(0\le m<1\). All rows and matrices come from the same gauge history. Let \(E\) be the orthogonal projector onto the exceptional sites isolated by the local curvature estimate, \(F=I-E\), and suppose the latter estimate gives \(FAF|_{F}\) a uniform accretive inverse. This input is conditional on the verified curvature comparison applying to the actual collar. Put
\[
 Ju=u-(FAF|_F)^{-1}FAu\quad(u\in E),\qquad H=EAJ.
\]
Then \(FAJ=0\), \(EJ=I_E\), and \(H=J^\dagger AJ\) exactly. In particular its real part, as an operator on \(E\), is the native Gram
\[
 G=\operatorname{Re}H
   =mJ^\dagger J+(1-m)(DJ)^\dagger(DJ)
                  +\tfrac34(Q_{12}J)^\dagger(Q_{12}J).
\]
The formula keeps the actual extension \(J\), not a free block or the minimum of a substituted energy. Accretivity of \(H\) follows without dropping any off-diagonal block. The \(E\)-space rank is bounded by the spin-color dimension times the number of exceptional sites.

Compare with \(A+E\) as an auxiliary regularization only. Its Schur matrix is \(H+I_E\), with the identical hard block and identical off-diagonal source transports. The algebraic determinant ratio is \(\det H/\det(H+I_E)\). When \(G>0\), factor \(H=G^{1/2}(I+iK)G^{1/2}\), \(K\) Hermitian, to get \(|\det H|\ge\det G\); the semidefinite case follows by a limit. Also \(H(H+I)^{-1}\) is a contraction by accretivity. If \(\|A\|\) and \(\|(FAF|_F)^{-1}\|\) are uniformly bounded, choose a fixed \(C\ge1+\|H\|\). Thus
\[
 0\le \log\frac{|\det(H+I)|}{|\det H|}
 \le r\log C+\int_0^1 n_G(t)\frac{dt}{t},\qquad
 n_G(t)=\#\{\lambda(G)<t\}.
\]
Null values are allowed as an infinite upper bound; no inverse of \(H\) is used to define \(G\).

For the vacuum Pfaffian use its original charge-conjugated skew form and orientation. On a sector where the two weights are nonnegative in that common orientation, the exact Pfaffian ratio has modulus equal to the positive square root of the determinant ratio, by the Pfaffian-square identity. Let \(\mathbb E_R\) be the normalized auxiliary law formed by the actual collar/gauge weights and actual Pfaffian of \(A+E\); on this sector
\[
 0\le \log(Z_R/Z_A)\le
  \tfrac12\log C\,\mathbb E_R r+
  \tfrac12\int_0^1 \mathbb E_R n_G(t)\frac{dt}{t}.
\]
Jensen gives the inequality; the first identity is a change of weight, not a replacement of the physical measure. For example, a bound \(\mathbb E_R n_G(t)\le K V\beta^{-1}t^\alpha\) for \(0<t<1\), with fixed \(\alpha>0\), would pay the log tail at \(KV/(\alpha\beta)\), including at zero mass. Merely bounding the expected number \(r\) does not pay this integral. A sector with a positive auxiliary probability of exact exceptional zeros would obstruct this sufficient bound even if its vacuum contribution vanishes.

At nonzero sources the hard integration is a single skew Schur elimination in the original oriented Majorana form. Keep the affine transformed sources and the hard source-contact term. The remaining exceptional coefficient is the unnormalized Grassmann polynomial on \(E\), and remains defined at singular \(H\); dividing individual insertions by the Pfaffian would discard null saturation. The vacuum pressure bound above does not itself estimate those marked coefficients or establish second-scale admissibility. In particular it does not close C16.
