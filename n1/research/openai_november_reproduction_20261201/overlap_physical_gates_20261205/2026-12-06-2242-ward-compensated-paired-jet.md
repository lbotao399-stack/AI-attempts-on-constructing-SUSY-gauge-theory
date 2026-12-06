# Ward: paired soft-jet suppression by an inversion-even chart tangent

Use the exact native two-mirrored-spatial-link AP conditional chart, identity pinned exterior, small symmetric log-coordinate chart centered at flat identity, and original positive Pfaffian times Wilson–Haar/collar. The two links of the same direction have disjoint touching plaquettes. Their Lie algebra coordinates \(u,v\in\mathbb R^3\) are sent by full inversion to \((-v,-u)\). Set \(a=(u-v)/\sqrt2\), \(b=(u+v)/\sqrt2\), so inversion acts as \((a,b)\mapsto(a,-b)\). Use the genuine equivariant tangent \(X=a\cdot\partial_a\), i.e. \(\dot u=(u-v)/2\), \(\dot v=-(u-v)/2\). A smooth even cutoff equal to one near the origin can be included if a tangent supported inside the coordinate chart is desired. No change of measure or averaging of different physical Ward backgrounds is used.

At massless infinite fixed-patch reference, write \(T(a,b)=\Delta D (I+S_0\Delta D)^{-1}\), with the anchored free massless inverse \(S_0\) and exact native \(\Delta D\). The fully two-leg dressed kinetic jet \(J_X(a,b)\) is the zero-in/zero-out Fourier contraction of \(\partial_X T\). This is a genuinely anchored analytic function of these finite link parameters (take a fixed smaller chart if needed). Massless GW makes the zero jet chiral-odd, and inversion sends it to its conjugate by \(\gamma_5\); equivariance of \(X\) gives \(J_X(a,-b)=-J_X(a,b)\). Also \(J_X(0,b)=0\) identically, because the tangent itself vanishes. The double fundamental theorem of calculus implies
\[
 \|J_X(a,b)\|\le C|a||b|,\qquad
 J_X(a,b)=\sum_{r,s}a_r b_s B_{rs}+O\bigl(|a||b|(|a|+|b|)\bigr).
\]
Here \(B_{rs}\) is the exact zero jet of
\[
 \partial_{a_r}\partial_{b_s}D
  -(\partial_{a_r}D)S_0(\partial_{b_s}D)
  -(\partial_{b_s}D)S_0(\partial_{a_r}D)
\]
at zero. The identity is obtained by expanding \(T=\Delta D-\Delta D S_0\Delta D+\cdots\), then differentiating in the tangent direction. No cross term has been put to zero by replacing the native dressing.

Each variable link has six independent plaquette incidences; the Wilson chart Hessian is \(hI_6\), \(h=3/2\) in generators \(T_a=-i\sigma_a/2\) and plaquette cost \(1-\operatorname{Re}\operatorname{Tr}(U_p)/2\). The weighted anchored Taylor/Laplace estimate on the original chart law gives the uniform real tensor statement
\[
 \mathbb E[J_X\otimes J_X]=
  \frac1{\beta^2 h^2}\sum_{r,s} B_{rs}\otimes B_{rs}+O(\beta^{-3}).
\]
One can apply arbitrary fixed real readouts to the complex matrix entries. In the leading scaled Gaussian, a,b are independent with covariance \(h^{-1}I\), giving the tensor. The degree-five corrections to the integrand and the first odd density correction integrate to zero by parity on the symmetric scaling domain, leaving the stated error; the finite sixth moment is \(O(\beta^{-3})\). In particular every paired squared real readout is \(O(\beta^{-2})\), even if the displayed coefficient is zero. This is a full power of beta smaller than the raw radial tangent's explicitly nonzero \(4/(3\beta)\) variance.

Use the earlier anchored AP comparison pointwise before gauge integration: the native finite jet differs from the massless infinite jet by \(C(N^{-3}+|m|)\|X_{\rm coord}\|=C(N^{-3}+|m|)|a|\) on the fixed chart. This follows from linearity in tangent insertions and the uniform localized Wilson-sign and free-resolvent comparisons; the harmless literal derivative factor \(1/(1-m)\) is included. The correction to the integrated paired tensor is therefore \(O((N^{-3}+|m|)\beta^{-3/2}+(N^{-3}+|m|)^2\beta^{-1})\), by Cauchy–Schwarz and the true chart second/fourth moments. At \(\beta=4\log N\), \(m=O(1/N)\), this is smaller than \(\beta^{-3}\). The bound uses the same physical gauge integration for both paired factors, not a product of independent means. If paired unscreened coefficients multiply a marginal free four-cycle estimate \(O(\log N)\), this compensation gives \(O(\log N/\beta^2)\), whereas uncompensated \(O(1/\beta)\) alone would be order one. This statement only concerns a term for which those paired factors can in fact be extracted.

It is a nontrivial tangent: at \(b=0\), \(a\ne0\), scaling a changes a Wilson plaquette, and its compensated literal free kinetic symbol is nonzero at generic unequal momenta. Its integrated Wilson-action derivative is \(3/\beta+O(\beta^{-2})\) on the same chart, by \(X S_W=h|a|^2+O(|(a,b)|^3)\) and genuine Laplace parity. No nonzero value for the new squared-jet coefficient, representation of the full Ward row as this tangent, ambient law, or scoring claim.

## Additional exact color selection for the leading tensor

The zero jet \(F(u,v)\) of the unmarked T itself obeys \(F(-v,-u)=-F(u,v)\) by the same GW/inversion argument. The two isolated one-link jets \(F(u,0)\) and \(F(0,u)\) agree by translation invariance of the zero-in/zero-out contraction for the same oriented link direction. Consequently \(F(u,0)=-F(-u,0)\) and both isolated second Taylor derivatives vanish. The remaining mixed Taylor bilinear \(L(u,v)\) satisfies \(L(v,u)=-L(u,v)\), since inversion is negative swap and L is quadratic. Substituting \(u=(a+b)/\sqrt2\), \(v=(b-a)/\sqrt2\) gives \(L(u,v)=L(a,b)\); differentiation by \(X=a\partial_a\) leaves it unchanged. Thus the whole leading B is alternating in its color arguments: it vanishes for collinear a,b independent of the spin readout. By global adjoint covariance, \(\wedge^2\mathbb R^3\cong\mathbb R^3\), and the unique adjoint component of \(\operatorname{End}(\mathbb R^3)=1\oplus3\oplus5\) is the skew generator. Consequently \(B(a,b)=S\otimes\operatorname{ad}(a\times b)\) for a single (possibly zero) spin matrix S in the stated coordinate normalization. Chiral oddness remains on S. This reduces any direct numerical computation of the leading coefficient to one pair of distinct unit color arguments. This extra selection uses exact infinite zero jet and does not assert that S is nonzero.