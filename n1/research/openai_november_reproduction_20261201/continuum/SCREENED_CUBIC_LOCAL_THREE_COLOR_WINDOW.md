# The screened Gram tests a local three-color diffusive window

The screened odd cubic needs more than a low eigenvalue of the spatial
adjoint covariant Laplacian. Its unpinned overlap cutoff is equivalent
to positive weight in **all three root colors** in a fixed diffusive
spectral window. The comparison below is uniform over arbitrary gauge
fields, without asserting a one-slice occupation probability.

Let \(\Omega\) be the cubic spatial torus or a free cubic box of side
\(\ell\asymp N\), \(V=|\Omega|\), \(L_U=D_U^*D_U\) the original
spatial adjoint covariant graph Laplacian and \(E_r\) the root color
inclusion. Let \(K_t=e^{-tL_U}\), and write polarization in the
three-dimensional root fiber before making any estimates. Put
\[
 b_{r,s}=\sqrt V(1+\ell^2L_U)^{-s}E_r,\qquad S_{r,s}=b_{r,s}^*b_{r,s},
 \quad s\ge1\ \text{integer}.
\]
Define the local spectral matrix and local heat matrix
\[
 M_r(A)=V E_r^*{\bf1}_{[0,A/\ell^2]}(L_U)E_r,\qquad
 H_r=V E_r^*K_{\ell^2} E_r.
\]
All three matrices transform by conjugation at \(r\), not by a choice of
gauge. These are multiplication observables before the native AP trace.

## Uniform tail at the spatial diffusion scale

The gauge heat kernel is bounded blockwise by the scalar walk kernel
on the same graph, because each path carries an orthogonal holonomy.
For every \(t>0\) the same torus Fourier basis or free-box cosine basis
as for the screened Green bound gives
\[
 \|E_r^*K_t E_r\|\le C[(1+t)^{-3/2}+V^{-1}].
\]
The free-box eigenvectors have squared point amplitudes at most
\(C/V\), and summing \(\exp(-ct|k|^2/\ell^2)\) gives the bound for
\(t\ge1\); for \(t<1\) use the scalar contraction.

By positive spectral calculus, on \([0,\lambda]\) the function
\(e^{-L_U/\lambda}\) is at least \(e^{-1}\), so
\[
 \|V E_r^* {\bf1}_{[0,\lambda]}(L_U) E_r\|
 \le C\bigl[1+(\ell^2\lambda)^{3/2}\bigr].
\]
This is a local matrix bound, not just global eigenvalue counting.
On the dyadic shells \(\ell^2\lambda\asymp 2^j A\), the factor
\((1+\ell^2\lambda)^{-2s}\) gains \((2^j A)^{-2s}\).
Thus for \(A\ge1\),
\[
 0\preceq S_{r,s}-V E_r^*(1+\ell^2L_U)^{-2s}
                    {\bf1}_{[0,A/\ell^2]}(L_U)E_r
 \preceq C_s A^{3/2-2s}I .
\]
The heat analogue has bound \(Ce^{-A/2}I\), from the same shell
sum with \(e^{-\ell^2\lambda}\). These two bounds are for the
actual rough link field and external cutoff \(A\) independent of \(\ell\).

## Equivalence of nondegenerate cutoffs at fixed thresholds

If \(M_r(A)\succeq\eta I\), then
\[
 S_{r,s}\succeq (1+A)^{-2s}\eta I,\qquad H_r\succeq e^{-A}\eta I.
\]
Conversely, \(S_{r,s}\succeq\kappa I\) implies
\(M_r(A)\succeq(\kappa/2)I\) once the uniform tail is at most
\(\kappa/2\), because the lower-window multiplier is at most one.
The same converse holds for \(H_r\) with its heat tail. Thus a
positive original AP occurrence probability for any one of
these fixed-threshold events transfers to appropriate
fixed-threshold events for the other two. This statement uses
operator order or pointwise inclusion of gauge-invariant
multiplication projections, never an absolute Pfaffian law.

The unpinned antisymmetrized three-row CAR cubic has
\(\|W(b_{r,s})\|=\sqrt{\det S_{r,s}}\) pointwise. This follows
by rotating the real Gram fiber to orthogonal columns and
multiplying the norms of the corresponding anticommuting
Clifford generators, or by exterior multilinearity at singular
Gram. An arbitrarily strong one-color mode is therefore not
a substitute for the all-color lower in the preceding criterion.

For example, take diagonal Abelian links on the periodic cubic torus
with a quantized uniform \(12\)-flux whose adjoint charged plaquette
phase is \(\alpha\), where \(\alpha\to0\) but
\(\ell|\alpha|\to\infty\). A fundamental torus construction uses
\(U_2(x)=\exp(i\sigma_3\pi m x_1/\ell^2)\), and the seam link
\(U_1(\ell-1,x_2)=\exp(-i\sigma_3\pi m x_2/\ell)\), with the
remaining \(U_1\) and all \(U_3\) equal to identity; take even
integer \(m\) (so the corner matches) and
\(|\alpha|=2\pi |m|/\ell^2\). The plaquettes are oriented up to a
common sign. The neutral section has a constant zero mode.
On the charged real plane each \(12\) holonomy has
\((1-H)^*(1-H)=4\sin^2(\alpha/2)I\).
Summing the four-edge telescoping inequality over all base sites
gives a lower bound \(c\alpha^2\) on the charged Laplacian.
It follows that for any fixed \(A\), \(M_r(A)\) has rank at most
one at large \(\ell\), although the full Laplacian has eigenvalue
zero and all plaquette angles tend to zero. In this example the
charged Gram eigenvalues tend to zero by the uniform tail bound,
so the unpinned determinant vanishes in the limit.
This is a deterministic admissible spatial geometry, not a
statement about its distribution in the interacting AP histories.

The actual missing estimation problem now has a precise local form:
under the native one-slice thermal state, bound the chance that the
diffusive return heat matrix is nondegenerate in all three root colors,
and control the actual time-transfer defect of an overlapping odd
probe. Neither follows from a scalar heat diagonal or a single cheap
adjoint eigenmode. No X3 closure or score change.
