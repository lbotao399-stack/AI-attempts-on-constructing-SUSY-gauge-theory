# Genuine nonflat quadratic four-plus-four split at the native AP overlap resonance

Keep \(D=(1+V)/2\), \(V\) the polar unitary of the native Wilson kernel at mass \(-1\), periodic gauge links, AP fermions, and the temporal wrap seam with adjoint rotation \(\pi\) around \(e_3\) from B085_NATIVE_AP_RESONANT_CLIFFORD_SLOPES.md. Use temporal circumference \(n\equiv2\pmod4\) (in particular \(n=42\) or any cofinal multiple of 3 with this parity). All spatial widths may be \(n\); spatially translation invariant links preserve their exact zero-momentum sector. Define for \(t\in\{0,\dots,n-1\}\)
\[
 U_1(t)=\exp_{\rm adj}(\eta\cos(\pi t/2)L),\qquad
 U_2(t)=\exp_{\rm adj}(\eta\sin(\pi t/2)L),\qquad L v=e_1\times v .
\]
This means actual fundamental link angle half the displayed adjoint angle. Other links stay at the base AP resonance. These are genuine gauge links on one period; in the temporally untwisted charged frame the two generator profiles extend antiperiodically, as conjugation by the seam sends \(L\) to \(-L\). They give nonidentity temporal-spatial plaquettes for every sufficiently small nonzero \(\eta\), and remain strictly inside the original plaquette collar by continuity. Gauge fields and Wilson kernel have not been replaced by a continuum approximation.

The \(e_1\) color line is pointwise unaffected by both transverse rotations, and its temporal rotation \(-1\) on the seam cancels the fermionic AP sign. Consequently its four constant Dirac spinors remain exact zero modes of \(D(\eta)\). The other two color axes form an independent \(e_2,e_3\) block; their axes do not mix with \(e_1\) at any order. At \(\eta=0\) its soft block consists of the four constant \(e_2\) spinors, and the rest of the *entire* complementary space has a true finite-\(n\) gap, by the base flat Fourier calculation. On this soft block the order-one Schur derivative vanishes by charge and mode orthogonality.

## Actual quadratic overlap Schur coefficient

Let \(M(\eta)=M_0+\eta H+\eta^2 B+O(\eta^3)\). In the spatial zero mode, taking the spatial shift exponential literally gives
\[
 H=L\otimes[\gamma_1 c(t)+\gamma_2 s(t)],\qquad
 B=-L^2\otimes I/2,\qquad (c,s)=(\cos,\sin)(\pi t/2).
\]
Here \(B\) is the ordinary Wilson Laplacian contribution, since \(c^2+s^2=1\); it must be included. On temporal shape \((c,s)\) with AP sign, the forward shift has matrix \(T=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) in that coordinate order. The neutral block \(e_3\) in these two shapes has spatial momentum zero and temporal momenta \(\pm\pi/2\); its Wilson block is \(T\otimes\gamma_0\), unitary with \(|M_0|=1\). Acting on a constant normalized \(e_2\) soft vector, \(H\) lands precisely in this neutral two-shape subspace, with coefficient \(1/\sqrt2\) to each of its normalized shapes. The polar first derivative has the same support because the base polar and adjoint preserve each temporal Fourier block. Every second-order compression path has only one \(H\)-intermediate (the \(B\)-term has none), so no other temporal mode can enter. For those paths the derivative of the inverse square root is exactly the usual expansion about identity: every leg at which it is evaluated has \(|M_0|=1\). This does not assume the rest of the hard block is unitary.

For explicit finite replay one may thus use the \(n=2\) reduced color-time-spin matrices, including both charged shapes to write the reverse paths. On charged \(e_2\), \(M_{0,C}=-\begin{pmatrix}0&1\\1&0\end{pmatrix}\otimes I_4\); on neutral \(e_3\), \(M_{0,N}=T\otimes\gamma_0\). The \(\gamma\) matrices are Hermitian, Euclidean anticommuting. In this replay \(H=\begin{pmatrix}0&-1\\1&0\end{pmatrix}_{\!C,N}\otimes[\operatorname{diag}(1,0)\otimes\gamma_1+\operatorname{diag}(0,1)\otimes\gamma_2]\), \(B=I/2\). The soft map is the normalized charged constant \((1,1)/\sqrt2\). Its matrix elements through the neutral modes are exactly those of general \(n\equiv2\bmod4\); this temporal reduction is only for replay, not a lattice substitution. Let
\[
 X=M_0^\dagger H+H^\dagger M_0,\qquad
 Y=M_0^\dagger B+B^\dagger M_0+H^\dagger H.
\]
Then the first two coefficients of \(D\) are
\[
 D_1=(H-M_0X/2)/2,\qquad
 D_2=[B-HX/2+M_0(-Y/2+3X^2/8)]/2 .
\]
On the neutral intermediate \((Q D_0 Q)^{-1}=I-M_{0,N}\). Multiplying these blocks gives the true Schur coefficient on the four spinors of \(e_2\):
\[
 P D_2 P-PD_1Q(QD_0Q)^{-1}QD_1P
 =-\frac38\gamma_1\gamma_0\gamma_2.
\]
In particular the off-diagonal hard-axis correction is retained; this is not merely \(P D_2 P\). The Clifford triple has square \(-I_4\) and is unitary. The exact Schur factorization and its two triangular factors tending to identity imply that the four nonzero soft singular values in this color block equal \((3/8)|\eta|^2+O_n(|\eta|^3)\) at fixed \(n\); the remaining four resonant modes on \(e_1\) are exact zeros. The Q pivot stays invertible for sufficiently small \(\eta\) at each \(n\). No uniform chart radius or estimate for all volumes proportional to a fixed angle is inferred.

The original flat collective linear slope therefore can genuinely split into different soft orders on nonflat admitted fields. The four remaining exact modes here are still two Kramers doublets, **not** the isolated single-doublet chart required for the existing dressed Gram criterion. This computation uses bare overlap and does not replace the actual positive contact by zero on a physical source path. In particular it does not establish transversality, same-normalizer chart abundance, or control of an integrated B08.5 inverse pressure. The exact dyadic replay verifies the genuine AP temporal shape reduction across \(38\le n\le 322\) and the complete compressed coefficients, with 26,744 comparisons.