# A rough-slice test for loss of the screened polar dressing

A deterministic local curvature criterion makes the screened polar
cubic approach the undressed root cubic. This identifies an observable
event to test in the actual native AP state; it does not assert that
the event is typical there.

Use the graph \(\Omega\), \(D_U,L_U,G_U\), and mass \(\mu=\ell^{-1}\)
of SCREENED_GREEN_CUBIC.md. Tile its cube into rectangular boxes with
side lengths between \(R\) and \(2R\), \(R\) above a fixed constant.
Use disjoint interiors and keep only intra-box edges in the estimates.
Suppose each box \(B\) has a site \(x_B\) with at least two closed
paths based there, of bounded length, contained in the box. Write
their adjoint holonomies \(H_{B,j}\). The assumed geometric test is
\[
 \sum_j(1-H_{B,j})^*(1-H_{B,j})\succeq\tau I_3
 \qquad\text{for every } B,\qquad 0<\tau\le 1 .
\]
For example, for two proper rotations of angles \(\alpha_j\) about
unit axes \(n_j\), the matrix is
\(4\sum_j\sin^2(\alpha_j/2)(I-n_jn_j^T)\).
Its smallest eigenvalue is at least
\(4\min_j\sin^2(\alpha_j/2)(1-|n_1\cdot n_2|)\).
This follows by diagonalizing the sum of two axial rank-one
projectors. Thus two transverse plaquette rotations of angle
comparable to \(\beta^{-1/2}\) in each box suffice with
\(\tau\asymp\beta^{-1}\).

## Covariant spectral gap from a single tag per box

For a real adjoint site section \(f\), telescope its covariant
differences on a closed path, transporting each difference to the
base site. Orthogonality of the transports and Cauchy–Schwarz give
\[
 \|(1-H_{B,j})f(x_B)\|^2
 \le \operatorname{len}(j)\sum_{e\text{ on path }j}
                   \|(D_U f)_e\|^2 ,
\]
with repetitions counted. Therefore
\(\tau\|f(x_B)\|^2\le C\sum_{e\subset B}\|(D_U f)_e\|^2\).
The scalar norm section \(h(x)=\|f(x)\|\) has ordinary edge
differences bounded by \(\|(D_Uf)_e\|\).
On a three-dimensional Neumann box of comparable side lengths,
\[
 |h(x)-h(y)|^2\le C\sum_{e\subset B}|(d h)_e|^2
\]
uniformly in \(x,y,R\): Cauchy–Schwarz on the zero-mean space
bounds the constant by
\((e_x-e_y)^TL_B^+(e_x-e_y)\), and the product-cosine eigenbasis
and three-dimensional shell count give
\(\max_x (L_B^+)_{xx}=O(1)\). No bound on individual covariant
links is imposed. Taking \(y=x_B\) and summing over \(x\in B\)
shows
\[
 \sum_{x\in B}\|f(x)\|^2\le C R^3\tau^{-1}
           \sum_{e\subset B}\|(D_U f)_e\|^2 .
\]
Summing disjoint box energies yields
\(\lambda_{\min}(L_U)\ge c\tau/R^3\) on the tagged event. Neither
the orientation nor the color frames of tags need be fixed.

## Consequence for the screened polar mark

If \(\lambda_{\min}(L_U)\ge\lambda_*>0\), positive spectral
calculus gives \(G_U^2\preceq(\mu^2+\lambda_*)^{-1}G_U\).
The same heat-kernel domination as in SCREENED_GREEN_CUBIC
bounds the diagonal of \(G_U\) by a constant. Consequently the
quantitative bound holds at every root,
\[
 \|b_r\|_{\rm HS}^2\le
 {C\over \ell(\ell^{-2}+\lambda_*)}.
\]
The pinned rectangular polar map is uniformly Lipschitz along
\(\sqrt\theta E_r+s\sqrt{1-\theta}\,b_r\), \(0\le s\le1\), since
the positive root block keeps its Gram at least \(\theta I\)
throughout. Its value at \(s=0\) is \(E_r\). Thus for the
screened polar cubic \(W_r^{\rm pol}\) and undressed local cubic
\(W_r^{\rm loc}\),
\[
 \|(W_r^{\rm pol}-W_r^{\rm loc})(U)\|^2
 \le C_\theta\min\{1,\,1/[\ell(\ell^{-2}+\lambda_*)]\}.
\]
For polylogarithmic \(R,\beta\) and \(\tau\asymp\beta^{-1}\) the
tagged bound on the right tends to zero. The unpinned averaged
screened mark itself tends to zero in norm on the same event,
by the corresponding bound on its individual CAR rows.

This comparison is transferable to an exact AP observable if the
tagged event can be estimated at one slice. Let \(p_{\rm bad}\)
be the expectation of its complement as a gauge-invariant
multiplication projection in the original positive canonical
thermal state of the signed Wilson–Majorana functional. It is
not a probability under a replaced positive classical measure.
Writing \(T\) for the physical one-step transfer and \(Z=\operatorname{Tr}T^N\),
the previous pointwise inequality and \(\|W_r^{\rm pol}-W_r^{\rm loc}\|\le2\)
give
\[
 {\operatorname{Tr}(T^N (W_r^{\rm pol}-W_r^{\rm loc})^2)\over Z}
 \le C_\theta\big[p_{\rm bad}+\min\{1,R^3/(\ell\tau)\}\big].
\]
For a self-adjoint mark \(D\) its genuine separated paired
trace satisfies
\(\operatorname{Tr}(T^{N-u}D T^u D)\le\operatorname{Tr}(T^N D^2)\)
for every \(0\le u\le N\), by arithmetic–geometric mean on each
pair of transfer eigenvalues and trace symmetry. Thus the
normalized separated diagonals of the two unitary cubics differ
by at most a constant times the square root of the last bound,
by Cauchy–Schwarz in the native heated quadratic form.
This is an absolute comparison, not a claim about a
polynomially rescaled source when its physical signal is smaller.

The result gives a diagnostic direction: a rough slice with
abundant noncommuting adjoint holonomies can force the screened
polar observable back to a local contact rather than enhance
propagation. The needed signed-state event estimate, the
interacting local odd spectrum, and X3 remain open.

For the higher screened powers \(b_{r,s}=\sqrt V(\mu^2G_U)^sE_r\),
the deterministic squared estimate improves by the factor
\((\mu^2/(\mu^2+\lambda_*))^{2s-2}\), since these powers commute
and are positive. For the specified polylogarithmic tags this
can make the good-event part smaller than any chosen inverse
power by choosing a fixed \(s\) large enough. The complement
term \(p_{\rm bad}\) does not improve through this operation.
