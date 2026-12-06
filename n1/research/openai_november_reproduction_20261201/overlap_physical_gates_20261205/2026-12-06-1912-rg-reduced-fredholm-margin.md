# B08.5: a localized Fredholm criterion for the reduced four-zero-mode Pfaffian

Take a fixed bounded-diameter, cap-admitted native SU(2) link defect, extended in a flat identity exterior, on increasing even AP tori. Assume its actual overlap index is \(4\) or \(-4\) for all sufficiently large torus sizes (as in the previously constructed embedded defect). Denote the massless flat and defect overlap operators by \(D_{0,N}\) and \(D_N\), respectively, and the difference by \(\Delta_N\). Let \(W\) be a fixed real exponential distance weight about the defect support. The bilateral gapped Wilson-sign resolvent gives \(\Delta_N=W T_N W\), where after embedding centered torus fundamental domains in \(\mathbb Z^4\), \(T_N\) converges in operator norm to \(T_\infty\). To see this, choose \(W\) with exponent smaller than the resolvent decay rate: \(T_N(x,y)\) then has uniformly exponentially summable tails in both arguments. Each fixed entry converges by local polynomial approximation of the uniformly gapped Wilson sign (the AP seam recedes). This argument uses no gap for \(D_N\) itself.

Write \(S_{0,N}(z)=[D_{0,N}+z(1-D_{0,N})]^{-1}\) and
\[
M_N(z)=I+(1-z)W S_{0,N}(z) W T_N .
\]
For finite \(N\) the AP reference has no zero and the determinant ratio is exactly \(\det M_N(z)\); cyclically permute the localized factors in the determinant. The normalized oriented Pfaffian ratio \(F_N(z)=\operatorname{Pf}(CD_{N,z})/\operatorname{Pf}(CD_{0,N,z})\) squares to \(\det M_N(z)\). Both \(M_N(0)-I\) and \(M_N'(0)\) converge in trace norm. Indeed the free AP weighted kernels \(W S_{0,N}(0)W\) and \(W S_{0,N}(0)(1-D_{0,N})S_{0,N}(0)W\) have uniformly bounded site blocks by four-dimensional momentum sums of \(|p|^{-1}\) and \(|p|^{-2}\), respectively. Each fixed entry converges by removing a small ball around \(p=0\) and bounding its uniformly small contribution by annular counting; products with \(W\) are trace summable. Also \(S_{0,\infty}(0)W\) and \(W S_{0,\infty}(0)\) are bounded (the flat inverse maps exponentially localized sources to \(\ell^2\), using the \(|p|^{-2}\) Fourier norm sum). Infinite-volume holomorphic dependence at zero is *not* required; the two convergent finite-volume jets suffice.

Let \(M=M_\infty(0)\), \(M'=\lim M_N'(0)\), \(D=D_{0,\infty}+W T_\infty W\). The compact Fredholm kernel \(U=\ker M\) corresponds exactly to \(\ker_{\ell^2}D\): for \(v\in U\), set \(\psi=-S_{0,\infty}(0)W T_\infty v\), so \(v=W\psi\) and \(D\psi=0\). Conversely any such \(\psi\) gives \(v=W\psi\) by Fourier inversion on the exponentially localized right-hand side. The flat operator has no \(\ell^2\) null vector. The left kernel has analogous coordinates: each \(\phi\in\ker D^\dagger\) gives \(l^\dagger=\phi^\dagger W T_\infty\) with \(l^\dagger M=0\). This assignment is injective (otherwise \(\phi^\dagger D_{0,\infty}=0\)); it is onto by normality of \(D\) and the Fredholm index zero of \(M\). The derivative on the obstruction block is exactly nondegenerate:
\[
l^\dagger M'v
=\phi^\dagger\Delta_\infty\psi
-\phi^\dagger(1-D_{0,\infty})\psi
=-\phi^\dagger(1-D)\psi=-\phi^\dagger\psi .
\]
Here use \(\phi^\dagger\Delta_\infty S_{0,\infty}(0)=-\phi^\dagger\), understood first on the dense Fourier domain and then as a bounded vector functional, and \(S_{0,\infty}(0)W T_\infty v=-\psi\). The physical kernel is chiral and \(D\) normal, so the last form is the nondegenerate physical kernel metric.

**Criterion.** If \(\dim\ker M=4\), then \(F_N(z)=z^2 A_N+O_N(z^4)\) with \(\inf_{N\gg1}A_N>0\) in the positive real-mass orientation. To prove it, finite native index forces \(\dim\ker M_N(0)\ge4\); norm convergence and the isolated Fredholm zero singular space give eventual equality and convergence of right and left kernel projections to those of \(M\). Choose convergent rank-four partial isometries \(J_N:U_N\to L_N\) between these right/left spaces. Then \(M_N(0)+J_N\) converges in its trace-class perturbation of \(I\) to an invertible operator. Its determinant converges to a nonzero limit. The exact finite-rank identity
\[
\det M_N(z)=\det(M_N(z)+J_N)
 \det_{U_N}\!\big[I-P_{U_N}(M_N(z)+J_N)^{-1}J_N\big]
\]
gives leading determinant order four: the small matrix starts at zero and its derivative is \(J_N^* P_{L_N} M_N'(0)|_{U_N}\), converging to the preceding invertible physical Gram pairing in the chosen bases. Thus \(|A_N|^2\) has a nonzero positive limit. Orientation gives \(A_N>0\); exact mass parity applies because the complex nullity is four. This makes no assertion that \(D_N\) or the infinite ambient \(D\) has a gap on its hard continuum modes.

There is a finite route to certify the hypothesis: approximate the trace-class perturbation \(M-I\) on a radius-\(R\) finite patch, with surrounding identity. Bilateral weights and flat Fourier entry bounds give a norm tail \(C_S e^{-cR}\). If the finite fifth smallest singular value (including the external identity value \(1\)) exceeds the sum of this tail and the certified numerical matrix error, then \(\dim\ker M\le4\). The pinned native index and norm convergence already imply \(\dim\ker M\ge4\). No such numerical singular certification has been performed on the candidate defect, so the margin is a proof criterion rather than a proved property of that defect. Conditional sector phase estimates can use it; no ambient weights, signed rate, or milestone score follows.
