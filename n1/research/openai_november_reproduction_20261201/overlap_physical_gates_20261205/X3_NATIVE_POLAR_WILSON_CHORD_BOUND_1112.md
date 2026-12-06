# X3: native Wilson kinetic upper bound by a true contacted source and a smeared plaquette chord

Retain the capped adjoint AP donor, actual Wilson subtraction one, and original absolute odd-source law. Write \(L_\mu=I-T_\mu\), \(S_\mu=(T_\mu-T_\mu^\dagger)/2\), \(W_\mu=L_\mu^\dagger L_\mu/2\), \(W=\sum_\mu W_\mu\), \(A=\sum_\mu\gamma_\mu S_\mu\), \(X=W-I+A\), \(B=(X^\dagger X)^{1/2}\), \(D=(I+XB^{-1})/2\). The seam and actual \(U\)-dependent \(T_\mu\) are unchanged. Denote the signed spin curvature of the 10:42 note by \(\mathcal S=\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[S_\mu,S_\nu]\).

## An inequality on the original polar factor

By \(-A^2=2W-\sum_\mu W_\mu^2-\mathcal S\), the exact identities are
\[
 B^2=I+\sum_{\mu<\nu}\{W_\mu,W_\nu\}-\mathcal S+[W,A],
\quad
 \{W_\mu,W_\nu\}
 =L_\mu^\dagger W_\nu L_\mu
 +\tfrac12\big[L_\mu^\dagger[L_\mu,W_\nu]+[W_\nu,L_\mu^\dagger]L_\mu\big].
\]
Each displayed \(L_\mu^\dagger W_\nu L_\mu\) is positive. This second identity is an exact symmetrization, not an approximation by commuting covariant shifts. The residual commutators, including \(\mathcal S\) and \([W,A]\), are finite sums of bounded local stencils times unequal-direction shift commutators. Each unequal-direction shift commutator is a difference of the two actual paths to the same site. Their AP signs agree and the discrepancy is a transported adjoint plaquette rotor chord, bounded by \(C(1-\tfrac12\operatorname{ReTr}U_p)^{1/2}\). No bound on the field reader has been used.

Take \(e_U(x)\) to be the sum of the scalar plaquette defects in a fixed-radius neighborhood, sufficiently large to include each plaquette at either end of every residual kernel block. Since the number and range of stencils are bounded, the absolute quadratic form of their total is at most \(C\sum_x\sqrt{e_U(x)}\,\|v(x)\|^2\): for each supported block, multiply the finite block bound by the two site norms and use \(2ab\le a^2+b^2\), enlarging the same neighborhood at both endpoints. Thus with \(M_a\) denoting multiplication by \(a(x)=\sqrt{e_U(x)}\), there is a volume-uniform operator inequality \(I-B^2\preceq C M_a\).

Let \(K=(I+B)^{-1/2}\). Functional calculus gives \(I-B=K(I-B^2)K\preceq C K M_a K\). The scalar function \((1+\sqrt z)^{-1/2}\) is analytic on a neighborhood of the uniform positive spectrum of \(X^\dagger X\). The same finite-range contour/weighted Schur estimate as in 10:42 gives \(\|K(x,y)\|\le C e^{-c d(x,y)}\), with no overlap Dirac gap assumption. Cauchy in its row sum therefore gives
\[
 \langle v,(I-B)v\rangle\le C\mathcal L_U(v),\qquad
 \mathcal L_U(v)=\sum_{x,y}\sqrt{e_U(x)}\,e^{-c d(x,y)}\|v(y)\|^2 .
\]
Only the *lower* edge of \(B\) matters; no upper comparison of \(B\) with \(I\) is inferred.

## Actual reader and exact original saturation

Taking the real part of \(X=(2D-I)B\) yields \(W=I-B+DB+BD^\dagger\). The overlap is normal (the unitary polar factor and its adjoint commute), so \(\|D^\dagger v\|=\|Dv\|\). Using \(Q_U(v)=2\langle v,Wv\rangle\) proves
\[
 Q_U(v)\le C\big(\mathcal L_U(v)+\|v\|\,\|Dv\|\big).
\]
This uses a linear smeared plaquette *chord*, distinct from the squared-defect term in the prior bound on \(\|Av\|^2\), and applies to arbitrary spin content. The positive Wilson terms do not have to be bounded as separate unweighted residues. For the actual contacted source equation \(\mathscr A_{m,\tau}v=j\), \(m\ne1\), use
\[
 Q_U(v)\le C\Big(\mathcal L_U(v)+
 |1-m|^{-1}\|v\|\,\|j-mv-\tau Pv\|\Big).
\]
For the literal Pf-saturated column replace \(j\) inside this same contraction by \(\operatorname{Pf}(\mathcal C\mathscr A_{m,\tau})j\); the ordered cofactor equation extends this replacement to singular strata and there is no Pf division. For matrix readers sum along their actual columns (equivalently use their Hilbert–Schmidt norm by Cauchy). Every estimate is pathwise and can be integrated under the same original absolute law, without conditioning the reader away or changing the normalization. In particular the annealed source residual can be paid by its two genuine \(L^2\) norms, leaving just the one original-reader-weighted plaquette-chord moment. Cauchy against the exponential kernel also shows \(\mathcal L_U(v)\le C\|v\|\sqrt{\mathcal E_U(v)}\) with the genuine squared-curvature moment from 10:42.

On the actual event of the 10:12 nearest-link gap, the inequality says that a genuinely overlap-soft reader with \(\|Dv\|/\|v\|=o(\sqrt{\log N}\,N^{-2})\) must carry \(\mathcal L_U(v)/\|v\|^2\gtrsim\sqrt{\log N}\,N^{-2}\). It does not imply a lower bound on \(\|Dv\|\), any comparison after reweighting by an uncontrolled \(\|v\|^2\), or a signed X3 amplitude. The remaining target is the reader-weighted chord moment or a cancellation in the signed spin sector, not nearest-link \(O(N^{-2})\) softness. No gate or score change.

Companion replay: 8,208 exact modular anticommutator, AP-shift and polar-square identities. Analytic locality and the native weighted inequality are not inferred from the algebra fixture.
