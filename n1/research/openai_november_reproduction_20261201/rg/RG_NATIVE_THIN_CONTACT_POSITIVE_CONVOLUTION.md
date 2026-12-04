# Same-history transfer from a mesoscopic signed source to the actual thin source

Let \(F_U=\int_T^{2T}e^{-ht}e^{-tL_U}\,dt\) be the original native AP scalar adjoint kinetic annulus from RG_NATIVE_MESOSCOPIC_SIGNED_CONTACT. Its positive quadratic form on real scalar multiplication profiles is
\[
 \mathcal H_U(f,g)=\operatorname{Tr}(F_U A_f F_U A_g),\qquad
 A_f=\operatorname{diag}(f(x)I_3).
\]
Use the same assertions for \(F_U=(h+L_U)^{-1}\) where indicated. This is not the physical Wilson–Majorana Pfaffian/contact Hessian. For positive marks below, no gauge histories are changed, resampled, or made independent.

Fix a spatial translation \(\mathcal T_z\) of profiles (the temporal version requires the usual AP seam conjugation), \(r\ge1,\ L\ge1\). For arbitrary real test profiles \(f_j\), define the thin profiles \(b_j=(1-\mathcal T_z)^r f_j\) and the actual mesoscopic divided differences \(c_j=L^{-r}(1-\mathcal T_z^L)^r f_j\). Thus for \(f_j\) a site delta the question is about its original microscopic \(r\)th signed stencil. Let \(w_n\) be the law of \(n=S_1+\cdots+S_r\) with independent integers uniform on \(\{0,\ldots,L-1\}\). These are only positive deterministic stencil coefficients, not a law for physical paths. The exact factorization gives
\[
 c_j=\sum_n w_n\mathcal T_z^n b_j.
\]
For every fixed native field \(U\), all the same-history cross terms are retained:
\[
 \left[\sum_nw_n\mathcal H_U(\mathcal T_z^n b_i,\mathcal T_z^n b_j)
             -\mathcal H_U(c_i,c_j)\right]_{ij}
 =
 \frac12\left[\sum_{n,n'}w_nw_{n'}\,
 \mathcal H_U((\mathcal T_z^n-\mathcal T_z^{n'})b_i,
              (\mathcal T_z^n-\mathcal T_z^{n'})b_j)\right]_{ij}\succeq0.
 \tag{1}
\]
To see the matrix sign, \(\mathcal H_U(f,g)\) is the real Hilbert–Schmidt inner product of \(F_U^{1/2}A_fF_U^{1/2}\) and \(F_U^{1/2}A_gF_U^{1/2}\); (1) is its exact mean-square difference. This certifies quadratic combinations of mixed channels as a Gram comparison, not entrywise mixed signs.

## Native marked transfer, with a usable failure condition

Let \(\nu\ge0\) be the old marked law at the same fine scale. When the whole original mark is stationary under shifts by \(z\), covariance of the annulus under simultaneous spatial translation of the field and profile makes each diagonal translated Gram on the left of (1) identical after integration. Hence
\[
 [\mathcal H_\nu(b_i,b_j)]\succeq [\mathcal H_\nu(c_i,c_j)]
 \qquad (\mathcal H_\nu=\int\mathcal H_U\,d\nu).
 \tag{2}
\]
For a nonstationary marked law the conclusion is instead exact with the thin Gram measured under the convex average of the translated original measures \(\bar\nu=\sum_nw_n(\mathcal T_z^{-n})_*\nu\), using the convention \(\mathcal H_{U}(\mathcal T_z^nf,\mathcal T_z^ng)=\mathcal H_{\mathcal T_z^{-n}U}(f,g)\). In particular, an independently validated comparison \(\bar\nu\le K\nu\) gives \(\mathcal H_\nu(b)\succeq K^{-1}\mathcal H_\nu(c)\) for any common test family. A weaker \(\bar\nu\le K\nu+\xi\) with \(\xi\ge0\) keeps the true correction \(\mathcal H_\xi(b)\) on the right. This is a claim on the actual marked laws, not an estimate of \(K\) from unmarked Wilson translation invariance. Translating only the gauge action while leaving a pinned probe fixed does not show stationarity of its mark. One can use the shifted average as the actual conclusion where the physical observable already has the required translation averaging; do not interchange that average with an anchored conditional sign test.

For the delta profile \(b=(1-\mathcal T_z)^r\delta_0\) and \(c=L^{-r}(1-\mathcal T_z^L)^r\delta_0\), RG_NATIVE_MESOSCOPIC_SIGNED_CONTACT gives in its admitted strict strip the scalar microscopic normalization \(D_1>0\) and
\[
 \mathcal H_\nu(c,c)
 \ \ge\ D_1[3\nu(1)-
 C_r C_M\{(L^2/T)\mathbf1_{L>1}+(T/L^2)^r E_T\}]
\]
for fixed neighboring \(z\) (use the earlier notation and hypotheses). With the same optimized integer stride as there, this supplies a **one-sided bound on the actual native thin contact**, via (2), with relative error \(O_r(E_T^{1/(r+1)})\) instead of the direct microscopic \(O_r(T^r E_T)\). The \(L=1\) case already works when the balanced stride would lie below one. At \(T=\beta^\gamma\) this handles all \(0<\gamma<1/2\) provided the original nonnegative mark mass dominates the stated error and the lattice window admits the stencil. The full lower-form resolvent Hessian on the *same thin profile* is at least its annulus by the proven positive source-form decomposition. The new lower bound does not identify the thin Hessian with the microscopic scalar comparator from above.

## Quantitative positive gap identity

Under the same positive stationarity assumption the entire matrix gap between thin and mesoscopic forms admits the upper bound
\[
 0\preceq \mathcal H_\nu(b,b)-\mathcal H_\nu(c,c)
 \preceq \frac{r(L^2-1)}{12}\,
          \mathcal H_\nu((1-\mathcal T_z)b,(1-\mathcal T_z)b).
 \tag{3}
\]
Here matrix notation means the displayed family of profiles. In the integrated positive seminorm translations are isometries. Telescoping and the triangle inequality give \(\|(\mathcal T_z^n-\mathcal T_z^{n'})b\|_\nu^2\le(n-n')^2\|(1-\mathcal T_z)b\|_\nu^2\), including the linear combinations of the \(b_j\). Inserting in (1) yields the factor \(\mathrm{Var}(n)=r(L^2-1)/12\). Equation (3) isolates the additional genuine thin derivative bound needed for a two-sided result, with the true covariance intact; it does not supply that bound. With \(L>1\) the constant is sharp as an operator inequality on arbitrarily fine periodic grids: on a character of angle \(k\to0\), \((1-|\sum_nw_ne^{ikn}|^2)/|1-e^{ik}|^2\to\mathrm{Var}(n)\).

The previously extrapolated high-order signed coefficients do not automatically satisfy (2). A positive average over genuinely longer strides cannot cancel their leading Taylor bias. Applying (2) to a specified higher-order centered combination would require a separate trigonometric contraction bound for its multiplier relative to the thin derivative; (1) as proved applies to a single positive stride, not arbitrary signed linear combinations. More fundamentally, (1) is nonnegative before integration and can reverse under a signed measure. No claim is made about a signed Pfaffian measure or physical Ward denominator, interacting tuning, or score credit.
