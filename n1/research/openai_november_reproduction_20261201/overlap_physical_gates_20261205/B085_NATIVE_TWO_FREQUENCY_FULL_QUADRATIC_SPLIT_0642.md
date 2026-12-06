# Full quadratic splitting on a two-frequency native AP cap chart

The preceding one-frequency calculation leaves the color parallel to its transverse generator exactly free. Two distinct AP temporal frequencies remove this artificial degeneracy without turning on a constant axial perturbation. This is a statement about bare overlap on an actual admitted chart, not about a dressed or Haar-averaged lower bound.

Use the same flat adjoint \(\pi\) seam, spatial momentum zero and Wilson mass \(-1\). On \(n=6\bmod12\), \(n\ge42\), use \(\omega=\pi/2\), \(\nu=\pi/6\): both are exact neutral AP frequencies, with disjoint pairs \(\{\pm\omega\}\), \(\{\pm\nu\}\). For actual spatial links choose
\[
 \begin{split}
 U_1(t)&=\exp_{\mathrm{adj}}(\eta[\cos(\omega t)L_1+\cos(\nu t)L_2]),\\
 U_2(t)&=\exp_{\mathrm{adj}}(\eta[\sin(\omega t)L_1+\sin(\nu t)L_2]),\qquad
 L_i y=e_i\times y.
 \end{split}
\]
All other links are as in the flat chart. The underlying fundamental exponent uses half the adjoint angle. Both transverse generators flip under conjugation by the seam, which is consistent with the actual AP profiles. These are real, locally nonflat links and are strictly cap-admitted for sufficiently small \(\eta\); the charged constant modes are still the eight-complex soft space *at* \(\eta=0\). Spatial translation invariance restricts their Schur calculation to spatial zero momentum only, not to a different gauge field.

For one frequency \(\theta\), write \(N=uI+vJ\) for the neutral Wilson block on the normalized cosine/sine pair, \(u=-\cos\theta\), \(v=\sin\theta\), \(J=T\otimes\gamma_0\) with \(T_{12}=1,\,T_{21}=-1\), hence \(J^2=-I\). Write \(B=(\gamma_1,\gamma_2)^{\mathsf T}/\sqrt2\), including the overall signed generator map if needed, so \(B^*B=I\) and \(B^*JB=\gamma_1\gamma_0\gamma_2\). On that charged color the relevant bare Wilson soft block is \(-I\); the quadratic Wilson coefficient is \(I/2\), not zero. With the same polar expansion as the one-frequency proof,
\[
 \begin{split}
 D_{1,PQ}&=B^*(N-I)/4,\quad D_{1,QP}=(I-N)B/4,\\
 D_{2,PP}&=(1-u)I/8-(v/4)B^*JB,\quad (D_{0,QQ})^{-1}=2(I+N)^{-1}.
 \end{split}
\]
Indeed \(Y_{PP}=-I+B^*B=0\), and \(X_{PQ}X_{QP}=2(1+u)I\), which gives the stated second-order coefficient. Since
\[
 (I-N)^2(I+N)^{-1}=(u-1)I+\frac{v(u-1)}{1+u}J,
\]
the exact quadratic Schur coefficient on this color is
\[
 -\frac{v(u+3)}{8(1+u)}\,\gamma_1\gamma_0\gamma_2.
\]
The scalar term cancels; for \(\pi/2\) this is the original \(-3/8\). All neutral intermediates have unitary Wilson block at bare mass \(-1\), so the polar formulas have only unit-modulus intermediate legs. \(\pi/6\) gives the second coefficient \(-(9+4\sqrt3)/16\).

The order-two cross terms of the polar and Schur compression vanish: every ordered pair with two first tangents joins disjoint neutral AP Fourier pairs at the intermediate slot, and all base factors preserve those pairs. A direct mixed Wilson second derivative from the exponent contains averages of a product of the two distinct frequencies and has zero charged-constant compression. The first variation of the polar factor of that second derivative uses only its soft compression. This keeps the true cross terms rather than assuming the two fields can be superposed in the operator. The remaining diagonal terms act on \(e_2\) for \(L_1\) and \(e_1\) for \(L_2\), respectively. Hence all eight bare soft singular values are quadratic and nonzero at small \(\eta\ne0\), four with each displayed coefficient in absolute value, plus an \(O(|\eta|^3)\) error uniform in this invariant block, as follows.

**Finite exact harmonic block and uniform remainder.** At zero spatial momentum take the six temporal harmonics \(e^{ik\pi t/6}\) with \(k\) even modulo 12 on each of \(e_1,e_2\), and the six with \(k\) odd modulo 12 on \(e_3\). The first set has periodic fermionic time in the charged color frame, the second has the neutral AP sign. Multiplication by each odd-profile transverse generator sends allowed charged harmonics into allowed neutral harmonics and conversely. Thus the actual link exponentials and their inverses preserve this space, not just their first two coefficients. The temporal shift preserves it as well. It is a reducing 72-dimensional spatial-zero-momentum block for the literal Wilson operator and its polar overlap. For all \(n=6\bmod12\), the normalized basis is orthonormal separately on each color, and the matrix entries equal their \(n=6\) values: parity-allowed inner products have six-periodic summands, including after applying the link exponentials. The hard overlap gap among the other 64 block modes at \(\eta=0\) is bounded below independently of \(n\). Analyticity of this single finite matrix makes the stated quadratic remainder and small-\(\eta\) radius uniform **within this block**. On the entire original torus the complementary flat gap is only of order \(1/n\); the full polar operator changes in norm by \(O(|\eta|)\) by its uniformly gapped Wilson contour. Therefore \(|\eta|\le c/n\), with small fixed \(c\), also protects the remainder of the entire bare donor spectrum at order \(1/n\). This proves neither a uniform full-spectrum radius, control of the physical source/contact deformation, native probability lower bounds, nor a score change.

Independently built exact arithmetic in Q(√3,i) checks 2,176 matrix components for the two actual AP frequencies, including the soft compression and complementary Schur correction.
