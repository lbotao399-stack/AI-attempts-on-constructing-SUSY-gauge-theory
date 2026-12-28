# Exact all-color E-mirror source-first × stationary-first BCH piece

Use the actual h_E source convention, prior signed exact source tensor construction, actual first Wilson stationary flat Hessian, and original centered classical Taylor expansion (9.22) of primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02. This calculates one exact required part of the remaining \(K_1^O:K_1^S\) term: the contribution to the ordinary left-coordinate stationary Hessian from BCH acting on its known quadratic action. The genuinely cubic stationary action derivative remains separate; do not equate this to the entire K1 term.

In unit quaternion Lie variables, write the prescribed Cartan affine background as \(\epsilon b l_x e\), with \(b=t_s/4\), \(l_{(i,x)}=-x_1\) for i=0, \(-x_2\) for i=3, zero otherwise. The original h_E uses the ordinary left exponential Hessian at this background. The centered stationary action is expressed in absolute logarithms via \(A_2+A_3+A_4+\cdots\), with \(A_2(X)=X^T K_0 X/2\). For a left tangent h,
\[
 X=\log(e^h e^{\epsilon B})=h+\epsilon B+\epsilon[h,B]/2+\cdots .
\]
The quadratic form supplies the term \(\epsilon h^T K_0 M h\), \(Mh=[h,B]/2\). Terms of order epsilon h² in the BCH logarithm itself multiply the background in the quadratic form and thus have at least two powers epsilon; no linear-background Hessian term is missing. Since \(B_x=b l_x e\) and \(J_e h=e\times h\), \(M_x=-b l_x J_e\) is skew. Consequently the exact contribution to the left stationary Hessian at order epsilon is
\[
  (K^{S,\rm BCH}_1)_{xy}=(K_0M+M^TK_0)_{xy}
      =-b(l_y-l_x)(K_0)_{xy}J_e .
\]
K0 is the actual flat color-scalar stationary Hessian, not the bare coarse Wilson action. The background is the standard lifted affine test; its explicit l_x values are used only on the finite pair support of the literal source derivative, so no arbitrary finite-period affine gauge field enters this piece.

The complete physical source Hessian at this mirror background is the signed rank-six clover derivative square because L_i=0. Its first-background derivative is nonzero only on the perpendicular colors. The same exact signed loop incidence calculation in the complete source lower-note gives scaled integer first coefficients r0,r1 (scale8), with r1 multiplying i in one helicity, equivalently \(J_e\) in the transverse real plane. Thus each ordered link pair contributes to \(K_1^O\) a color matrix \(8b/t_s² \cdot (a_0b_1-a_1b_0)J_e/64\), with the L1 positive and L2 negative sign. In the contraction with \((K^{S,\rm BCH}_1)_{yx}\), trace over the two perpendicular colors gives \(\operatorname{Tr}(J_e²)=-2\), while the parallel color vanishes. Thus the exact sparse integer tensor for the full contraction has ordered pair contribution
\[
 -2\,\operatorname{sgn}(L)(a_0b_1-a_1b_0)(l_y-l_x)
\]
at the actual midpoint difference \(2y+e_j-(2x+e_i)\) and component ij. The physical common scale is again \(8b²/(64t_s²)=1/128\). This derivation establishes the relative sign without a per-helicity phase convention. If the definition of J_e is simultaneously reversed both matrices change sign and the contraction is unchanged.

The attached checker constructs every such pair from the literal 24-clover loops. The sparse tensor has 172 nonzero entries. Signed permutation group average of this coefficient tensor against the exact covariant flat K0 yields 264 terms and then 72 sign-collapsed cosine/sine products, with exact reality and reflection parity tests. This is exactly the prior accepted directed all-mode sum algorithm, with only the finite source tensor changed. It evaluates the whole \(K_1^O:K_1^{S,\rm BCH}\) in the prescribed left-coordinate representation, not only a Fourier block. The group average applies to the final stencil coefficient, not to the fixed affine field. The explicit coordinate difference l_y-l_x ensures the tensor has a usual finite Fourier symbol despite the affine background; no ordinary diagonal Fourier assumption on the remaining curved cubic response is made.

For structural L3,J6,κ1, n32, the directed full discrete coefficient lies in [0.1552032439889391,0.15520324398960691]. This is a definite nonzero part of the remaining term. It is coordinate-specific, not separately a gauge-invariant physical effect: the genuine cubic stationary output \(D^3A_3(0)[B,h,h]\) must be added in the same centered logarithmic representation. Only the sum is the actual left-coordinate K1. The checker uses the same outward Machin π, trigonometric polynomial remainder, exact integer source and permutation weights, directed flat alias covariance, and full discrete orbit count as the independently verified previous all-color lower source term. No selected continuum coefficient or complete h_E follows.

## Independent audit
Independent 944_ward_math: narrow ACCEPT BCH K1 coordinate piece. Left log h+[h,B]/2 gives M=−b l J_e, Hessian K0M+MᵀK0=−b(l_y−l_x)K0_xy J_e; O1 pair coefficient (a0 b1−a1 b0)J_e, transposed yx gives +b(l_y−l_x) and TrJ²=−2. Common 1/128 correct. Independent directed n32 replay 172/264/72, 4844 orbits weight1048576, exact interval. Coordinate piece only, centered cubic retained.
