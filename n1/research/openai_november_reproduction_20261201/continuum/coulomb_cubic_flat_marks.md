# Flat Coulomb optimum for cubic dressing marks

The linear electric-mark cost of single trees is not forced by
gauge equivariance. At the flat configuration the exact minimal
normalized Fock trace of the sum of squared derivatives is
\(\Theta(1)\), not \(\Theta(N)\), for a constant smear in three
spatial dimensions. A local perturbative Coulomb dressing attains
it. The comparison is at identity, not at the signed interacting
measure or a uniform physical volume neighborhood.

Let \(V=N^3\); orient the lattice edges and let \(d\phi\) have
components \(\phi_{\rm tail}-\phi_{\rm head}\). Write
\(L=d^*d\) and \(L^+\) for its zero-mean inverse extended by zero
on constants. Use Lie generators with adjoint Casimir 2.
Suppose \(W(U)\) is any differentiable gauge-equivariant operator
with flat value \(W(1)=i\Gamma_1\Gamma_2\Gamma_3\), with
\(\Gamma_a=\sum_x f_x\gamma_{x,a}\) for normalized real \(f\).
Set \(B_{e,j}=\partial_{e,j}W(1)\), a self-adjoint operator, and
let \(q_{x,j}\) be minus the local matter rotation derivative
of \(W(1)\) at site \(x\) about color axis \(j\).
Here equivariance means \(W(U^g,g\gamma)=W(U,\gamma)\)
as an identity in canonical rows. Differentiating along flat
pure gauge tangents \(A=d\phi\) gives exactly
\[
 d^* B_{\cdot,j}=q_{\cdot,j},\qquad \sum_x q_{x,j}=0 .
\]
Use the normalized full Fock matrix-trace inner product. For
axis \(j=3\), put
\(\widetilde\gamma_{x,a}=\gamma_{x,a}-f_x\Gamma_a\).
The common rotation term drops, giving, up to a common sign,
\[
 q_{x,3}=if_x(\widetilde\gamma_{x,2}\Gamma_2+
                    \widetilde\gamma_{x,1}\Gamma_1)\Gamma_3 .
\]
Orthogonality of color Clifford rows yields
\[
 \sum_{j=1}^3\langle q_{x,j},q_{y,j}\rangle
   =6(\delta_{xy}p_x-p_xp_y),\qquad p_x=f_x^2 .
\]
In fact each fixed axis gives the same expression with coefficient
2: products across colors have trace zero, and a same-color pair
contributes \(\delta_{xy}-f_x f_y\) before multiplying by the two
\(f\)'s.

In the finite-dimensional Hilbert space of edge operators
\(B=dL^+q+B_\perp\) with \(d^*B_\perp=0\), orthogonally. Thus
\[
 \sum_{e,j}\operatorname{tr}_{\rm Fock}(B_{e,j}^2)
 \ \ge\ 6\left[\sum_x p_x(L^+)_{xx}-p^TL^+p\right] .
\]
The extra term above this minimum is exactly
\(\sum_{e,j}\|B_{\perp,e,j}\|_2^2\); this identity distinguishes
the excessive transverse tree derivative from the forced
longitudinal one. For constant \(f=V^{-1/2}\) the minimum is
\(6V^{-1}\operatorname{Tr}L^+\). The Fourier eigenvalues of
\(L\) are \(4\sum_{i=1}^3\sin^2(\pi k_i/N)\); bounding the
centered Fourier mesh by integer radial shells gives
\(\operatorname{Tr}L^+\le C N^2\sum_{1\le r\le C'N}1
=O(V)\). Conversely each nonzero eigenvalue is at most 12 and
there are \(V-1\) of them. The minimum is bounded above and below
by strictly positive constants uniformly at large \(N\).

## Local attainment

In a neighborhood of the flat links (in the finite lattice for
each fixed \(N\)), choose \(k(U)\) so that
\(d^*\log(U^{k(U)})=0\), with mean-zero \(\log k\) fixing
the left constant gauge factor near identity. The logarithm is
taken only in this local chart. The derivative in mean-zero
gauge directions is \(L\), so the finite-dimensional implicit
function theorem gives a unique local solution modulo constant
gauge. Indeed near identity every gauge transform decomposes
uniquely as \(h\exp(\phi)\) for constant \(h\) and mean-zero
\(\phi\), and the slice condition is invariant under constant
conjugation. Consequently \(k(U^g)g=h\,k(U)\) for small
transformations remaining in the chart, with common constant
\(h\). Define rows
\(\Gamma_a(U)=\sum_x f_x(\operatorname{Ad}_{k_x(U)}
\gamma_x)_a\). Their top product is equivariant locally and an
odd unitary pointwise. Linearization gives
\(\log k(U)=-L^+d^*A+O(A^2)\), with \(A=\log U\);
the sign in the definition of \(q\) then gives precisely
\(B=dL^+q\). Thus the trace minimum is achieved locally.
This derivation does not assert a chart of uniform radius, a
localization compatible with physical OS support, or bounds
on the canonical AP weighted state. In particular a finite
flat trace cost is not an \(O(N^{-1})\) transfer-gap estimate.

## Operator bounds at the flat point

The minimizing Coulomb derivative has the same two-eigenvalue Clifford
structure as the tree derivative, with the edge split replaced by a
real response row. This upgrades its flat normalized trace estimate
to a pointwise Fock operator bound. Write \(z_x=(dL^+)_{ex}\),
\(\bar z=\sum_x p_xz_x\), and
\(v_e=\sum_x p_x(z_x-\bar z)^2\). The common rotation determined by
\(\bar z\) drops out of the cubic. If \(v_e>0\), the remaining three
rows \(v_e^{-1/2}\sum_x f_x(z_x-\bar z)\gamma_{x,a}\) are orthonormal
CAR rows perpendicular to the three \(\Gamma_a\). The proof of the
edge-square identity in tree_dressed_cubic.md therefore applies
with \(w(1-w)\) replaced by \(v_e\). For \(v_e=0\) the derivative
is simply zero. On the flat Fock space this yields
\[
 4D_f I\ \preceq\ \sum_{e,j}B_{e,j}^2\ \preceq\ 12D_f I,\qquad
 D_f=\sum_e v_e=\sum_x p_x(L^+)_{xx}-p^TL^+p .
\]
The last equality uses \((dL^+)^*dL^+=L^+\). For constant \(f\)
we get an order-one bound for every flat Fock state, not just the
normalized Fock trace. It remains a statement at the flat point.
In particular it does not guarantee a neighborhood of uniform size
or a comparable estimate under the original signed AP histories.
