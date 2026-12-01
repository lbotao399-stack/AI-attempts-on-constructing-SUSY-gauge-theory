# Global tree-averaged cubic and the flat transfer current

The Coulomb optimum at flat links can be achieved by a globally smooth
gauge-invariant odd unitary, without a global gauge slice. The averaged
screened probe is a different way to control the rough-field mark cost.

Fix a finite connected supported graph and root \(o\). Let \(T\) range
over spanning trees with probability proportional to
\(\prod_{e\in T}c_e\), \(c_e>0\). Let \(R_x(T;U)\) be adjoint transport
from \(x\) to \(o\) along the tree path. The arithmetic average of the
whole tree cubic is an odd self-adjoint contraction and agrees with
the original cubic at flat links. Every whole tree cubic is exactly
root-independent: changing root is a common proper rotation of the
three CAR rows, by uniqueness of path transport on that tree.
Averaging paths separately and then normalizing, below, is a different
construction and need not retain root-independence.

At flat links the mean signed \(o\leftarrow x\) path is the electrical
unit current for \(c\). Indeed, its divergence is fixed by the endpoints.
For any circulation \(z\), pair the mean path with \(z_e/c_e\) and
delete the selected edge \(e\) on the path. For each two-component
spanning forest separating the endpoints, reinserting any crossing
edge restores a tree with weight \(c_e\) times the forest weight.
The remaining sum is the signed crossing number of the circulation
over the cut, which is zero. This characterizes the unique
weighted gradient current. The common root part in the flat derivative
drops from the rotation-invariant cubic. Thus the flat derivative
is \(c\,d(d^*c\,d)^+q\) in the conventions of the derivative constraint
\(d^*B=q\) (a simultaneous reversal does not change the result).
For uniform \(c\) this is \(dL^+q\), the established unweighted
Coulomb optimum; nonuniform \(c\) minimizes the weighted electrical
norm, not the unweighted one.

For a global unitary, define \(A=[f_x\,\mathbb E_T R_x(T;U)]_x\) as a
three-row rectangular matrix and \(Q=(AA^*)^{-1/2}A\). Choose
\(p_o=f_o^2=\theta\in(0,1)\) and distribute the rest constantly over the
other sites. The root matrix is the identity in every tree, so
\(AA^*\succeq\theta I\) uniformly. Under gauge transformations \(A\)
transforms by a left proper root rotation and right inverse local
rotations. \(Q\) has the same covariance and orthonormal rows. Its
cubic is an exactly gauge-invariant self-adjoint odd unitary supported
on the graph. At flat links the derivative of \(AA^*\) vanishes
because the derivative of each \(R_x\) is skew. The derivative of the
normalized cubic is therefore exactly the same optimal flat response
as the whole-tree average, for this \(f\). Its flat constant-mode
overlap stays positive (\(\sqrt{1-\theta}\) for the rows in a whole
torus; an additional constant volume-fraction factor on a fixed
physical box). The \(\Theta(1)\) derivative cost for diffuse anchored
smears follows from the earlier formula \(D_f\): the upper bound
uses bounded diagonal of \(L^+\); the lower for the uniform
off-root profile on a torus follows from the nonzero constant
diffuse fraction and positive mean of the nonzero inverse
eigenvalues. In any case the uniform upper suffices here.

There is a useful all-field upper, though not proved uniform in
volume. Put \(\pi_e(x)=\mathbb P_T(e\in{\rm path}_T(o,x))\). The
Frobenius norm of the derivative of the transporter in one native
adjoint direction is at most \(\sqrt2\) if the link is on the
path and zero otherwise. Hence
\[
 \|\partial_{e,j}A\|_{\rm HS}^2
 \le 2\sum_x p_x\pi_e(x)^2.
\]
For the real row polar factor \(A=M Q\), \(M=(AA^*)^{1/2}\), the
component perpendicular to the row space satisfies
\(\partial Q(1-Q^*Q)=M^{-1}\partial A(1-Q^*Q)\).
The parallel component \(S=(\partial Q)Q^*\) is skew and satisfies
\(MS+SM=(\partial A)Q^*-Q(\partial A)^*\).
Diagonalizing \(M\succeq\sqrt\theta\,I\) bounds the norm of each
component by \(\theta^{-1/2}\|\partial A\|_{\rm HS}\).
Product differentiation and the CAR row norms then give
\[
 \sum_{e,j}(\partial_{e,j}W)^2
 \ \preceq\ {36\over\theta}\sum_x p_x\,
 \mathbb E_{T,T'}|{\rm path}_T(o,x)\cap{\rm path}_{T'}(o,x)|\,I ,
\]
with independent \(T,T'\). No replacement of the original signed
normalization is involved in passing this deterministic bound to the
positive native AP state. No size-independent bound on the path
intersection, interacting low-gap overlap, or continuum closure
follows from this construction.
