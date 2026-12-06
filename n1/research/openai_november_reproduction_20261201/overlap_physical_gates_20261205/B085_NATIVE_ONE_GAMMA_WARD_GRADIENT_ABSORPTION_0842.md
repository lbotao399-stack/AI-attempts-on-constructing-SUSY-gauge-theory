# Native Ward one-gamma term is a genuine gradient: reduce unknown sign to C2

Use the original admitted AP Wilson shifts \(T_i\), \(a_i=I-T_i\), \(d_j=(T_j-T_j^\dagger)/2\), \(L_i=I-(T_i+T_i^\dagger)/2\), \(L=\sum_i L_i\), and the same native Wilson dressing \(J=(1+|M|)^{-1/2}(1-D^\dagger)\) as B085_NATIVE_SOURCE_PIN_CACCIOPPOLI_0812.md. In the exact decomposition of \(M^\dagger M-I\), the actual one-gamma term is \(C_1=\sum_{i\ne j}\gamma_j [L_i,d_j]\); the sum is over ordered distinct directions. Keep the original projected source \(\Omega\), positive raw weight \(Ww/Z_A\) (\(w=p_A\) or \(D_2\)), and the original retained positive \(G_+\). No relation between the actual \(\Omega\) and the chirality matrix is used.

## Exact complete contraction, including the AP and native transport

One has \(L_i=a_i^\dagger a_i/2\), \(d_j^\dagger=-d_j\), and \([a_i^\dagger,d_j]=[a_i,d_j]^\dagger\). This gives the exact full one-gamma insertion,
\[
  \gamma_j[L_i,d_j]=\frac12
        (a_i^\dagger\gamma_j[a_i,d_j]+[a_i,d_j]^\dagger\gamma_j a_i).
\]
In particular one is not estimating a linear-in-curvature scalar modulus by discarding the native Wilson gradient. For \(Y=J\chi_e\Omega^{1/2}\) (the actual spatial/time localization \(\chi_e\) can also be replaced by the identity),
\[
 \operatorname{Tr}(C_1 YY^\dagger)
      =\operatorname{Re}\sum_{i\ne j}
       \langle a_i Y,\gamma_j[a_i,d_j]Y\rangle_{\mathrm{HS}}.
\]
The true unitaries and orientation are kept even for links wrapping the temporal AP seam. The identity holds before any sign averaging and on gauge histories with exact zero overlap singulars.

The commutator \([a_i,d_j]=-\tfrac12([T_i,T_j]-[T_i,T_j^\dagger])\) consists only of actual oriented two-path plaquette differences. Write \(U_{\exp}^2\) for the same smoothed true plaquette-chord square as in the cited Caccioppoli proof, enlarged by a finite geometric support if needed. The weighted Schur and graph estimates proved there give, for every original vector \(u\),
\[
 \sum_{i\ne j}\|[a_i,d_j]Ju\|^2\le C\langle u,U_{\exp}^2u\rangle,\qquad
 \sum_i\|a_i Ju\|^2\le C\big(\langle u,Lu\rangle+\langle u,U_{\exp}^2u\rangle\big).
\]
Indeed the first is exactly a finite local path insertion on the uniformly exponentially local \(J\). The second expands the true \([T_i,J]\) by the ordered Wilson contour; it does not assume that \(J\) and the gradient commute. Set \(K=\operatorname{Tr}(L\chi_e\Omega\chi_e)\) and \(E=\operatorname{Tr}(U_{\exp}^2\chi_e\Omega\chi_e)\). Applying Cauchy–Schwarz to the actual signed sum and \(2ab\le\epsilon a^2+\epsilon^{-1}b^2\) shows
\[
 \left|\operatorname{Tr}(C_1J\chi_e\Omega\chi_e J^\dagger)\right|
 \le C\sqrt{(K+E)E}\le \epsilon K+C_\epsilon E.
\]
This is a pointwise bound on the complete contracted spin-one term, not a statement that its signed average vanishes. The first estimate also survives the original weighted sum over windows: for arbitrary nonnegative genuine window weights \(a_e(U)\), if \(K_{\rm phys},E_{\rm phys}\) are the respective \(\sum_e a_e\) integrals under the *same* \(Ww/Z_A\), then the absolute value of the entire signed C1 integral is at most \(C\sqrt{(K_{\rm phys}+E_{\rm phys})E_{\rm phys}}\). This joint estimate applies even when the windows do not overlap sparsely. There is no reference denominator, source normalization, nor change of the raw trace before integration.

## What the original local inequality now needs

Let \(X_{e,2}=-\operatorname{Tr}(C_2J\chi_e\Omega\chi_e J^\dagger)\). Absorb separately the \(C_0\) gradient bound from the preceding note and the exact \(C_1\) bound above, choosing their kinetic fractions to sum to less than one. Then the actual local covariance identity and native AP capacity estimate give
\[
 c\,\operatorname{Tr}(\Omega J_e^2)+
     \operatorname{Tr}(G_+J\chi_e\Omega\chi_e J^\dagger)
 \le C\|\chi_e D\Omega^{1/2}\|_{\mathrm{HS}}^2+
    C R^{-2}\operatorname{Tr}(w_{e,R}\Omega)+
    C\operatorname{Tr}(U_{\exp}^2\chi_e\Omega\chi_e)+X_{e,2}.
\]
The coefficient of \(X_{e,2}\) remains exactly one by using the capacity only on the surviving positive multiple of \(K\), rather than rescaling the full inequality. Thus full native \(C_1\) is no longer an independent unknown signed term in the physical trace gate. This does not depend on the outer centered/staple decomposition; if that decomposition is subsequently used on \(C_2\), keep its genuine moving pivots and Stein derivatives. The scalar and one-gamma absorption cost is quadratic in the actual plaquette chord and evaluated on the actual source \(E\), not a bound obtained from a bulk or bare angular average. We do not claim this cost is \(O(b^{-2})\) at the physical coupling.

For contrast the still-needed two-gamma contraction also has the exact ordered alternative
\[
 \operatorname{Tr}(C_2YY^\dagger)
   =\left\|\sum_i\gamma_i d_iY\right\|_{\mathrm{HS}}^2-\sum_i\|d_iY\|_{\mathrm{HS}}^2 ,
\]
since the sum of \(\gamma_i d_i\) is anti-Hermitian. This compares a genuine signed cancellation of directional energies, not a vanishing spin trace. The immediate positive upper bound on \(X_{e,2}\) by the separate directional energy does not have a proven small coefficient or physical suppression. The same-law even/bivector contraction and soft/window-weighted quadratic curvature expectation remain open; no B08.5 gate or score.

Replay: 359,424 exact site–spin–color modular checks on actual AP stencil paths and noncommuting adjoint fixtures. The checker verifies both exact spin decompositions; the analytic local curvature bounds use the true admitted gap and graph commutators established in the preceding note.
