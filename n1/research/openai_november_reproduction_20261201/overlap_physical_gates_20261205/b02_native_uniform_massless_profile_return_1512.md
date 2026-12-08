# B02: uniform massless two-step deletion of the sharp negative-square profiles

Let \(K\) be the original reflected conditional operator on the common half marginal \(\mu_0\), at literal \(m=0\), \(\beta=4\log N\), with both actual AP cuts and the full native Haar/Wilson/collar/Pfaffian law. Let \(A\) be the union of the prepared sharp gauge-orbit profiles in [the massless negative-square construction](b02_massless_native_negative_square_1900.md), within sufficiently small link radius \(c/N\). Write \(P_A\) for multiplication by the indicator. Then
\[
 \operatorname*{ess\,sup}_{Q\in A}K^2 1_A(Q)\le e^{-c_1V\log N},
 \quad
 \|K-(1-P_A)K(1-P_A)\|_{2\to2}\le 2e^{-c_2V\log N},
 \qquad V=N^4 .
\]
This includes arbitrary normalized ordinary \(L^2(\mu_0)\) tests. It bounds how far deleting the known witness supports moves the operator, not the sign of the complementary operator.

## Real multi-link determinant pressure

At any actual positive-weight anchor \(U\) vary selected links by exponential coordinates \(b_e x_e\), with all \(b_e\le b\) sufficiently small. Let \(d_{\rm var}\) be the number of real coordinates. In scaled variables the complex operator continuation is holomorphic on a polydisc of fixed radius \(R>1\): for backward transports use inverse rather than conjugation; the finite Wilson stencil perturbation in operator norm is \(O(b)\), and the anchor Wilson gap lets one continue the sign on the same fixed Riesz contours. The relative determinant \(f(z)=\det(D(z)D(U)^{-1})\) has \(f(0)=1\), and \(\log\sup|f|\le J\le CV-2\log p_0(U)\) by the uniform operator bound and the actual determinant. On real admitted points the positive Pf ratio is \(|f|^{1/2}\); no branch of the complex square root is needed.

For the total-degree Taylor polynomial \(P_d\), Cauchy's bound on each common radial line \(t\mapsto f(tx)\) gives a uniform real cube remainder \(Ce^J R^{-d}\). The tensor Legendre evaluation bound is \(\|P_d\|_\infty\le L_d\|P_d\|_2\), where \(L_d^2\le\binom{d+3d_{\rm var}}{3d_{\rm var}}\). In fact under normalized Lebesgue the sum of the squared basis values is at most \(\sum_{|\alpha|\le d}\prod_j(2\alpha_j+1)\); the binomial bound follows from \(2n+1\le\binom{n+2}{2}\). Since \(P_d(0)=1\),
\[
 \mathbb E |P_d|^{1/2}\ge
 \|P_d\|_2^2/\|P_d\|_\infty^{3/2}\ge L_d^{-2}.
\]
Take \(d=C_0(J+d_{\rm var})\) rounded up for a sufficiently large fixed \(C_0\). The uniform remainder is \(<L_d^{-4}/4\), since the logarithm of \(L_d^2\) is \(O(d_{\rm var}[1+\log(1+d/d_{\rm var})])\). The square-root triangle inequality and the real product Haar Jacobian prove
\[
 \mathbb E_{\text{real Haar cube}}[p_0(U_{\rm new})/p_0(U)]
 \ge \exp\{-C d_{\rm var}[1+\log(1+J/d_{\rm var})]\}.
\]
The parameter cube is always chosen so all real points stay admitted; only the analytic majorant uses complex coordinates. Haar conversion only costs \(e^{O(d_{\rm var})}\).

## A uniform true row lower and its use in the reverse row

Denote by \(Z_0(Q)\) the massless integral over the other half and both real seam Haar layers, with fixed \(Q\)-only gauge factors stripped off. For \(Q\in A\) choose its prepared gauge frame, fill the opposite half with free links and use compensating seam phases so the flat background is gauge-equivalent to actual free AP. The finitely many small spatial slab deviations of \(Q\) (including the noncommuting prepared boundary and pulse) have the slab-localized donor difference \(W B W\), with \(\|B\|\le C a\) and \(\|B\|_1\le C N^3\) for fixed sufficiently small profile amplitude \(a\). Here \(W\) decays from the fixed number of time layers; the free restricted AP inverse has \(\|W G_f W\|\le C\) by the same time-column estimate used in the [native seam proof](b02_massless_native_seam_pressure_1900.md). Woodbury gives an anchor hard determinant modulus cost \(e^{O(N^3)}\), not a uniform physical mass gap. For the further uniform \(O(1/N)\) orbit-tube residual, the full coherent inverse has norm \(O(N)\) and trace norm \(O(V)\): free \(\|G_f\|_2\le CN^2\) (Schatten-2), \(\|G_fW\|_{\rm op}\le C\sqrt N\), and \(\|G_f W\|_2\le C N^{3/2}\) by the AP Fourier columns, so the Woodbury correction has Schatten-2 norm at most \(CN^2\). The trace bound follows from the rank \(12V\). A sufficiently small tube radius then makes the last perturbation Neumann-small and costs at most \(e^{O(V/N)}\) in its relative determinant. The resulting \(p_0(U_*)\ge e^{-CV}\), using the free AP Fourier log bound. All anchor affected plaquettes have fixed collar margin; the \(\beta\)-weighted bare action on the active set is \(O(V)\). Undoing the \(Q\)-half gauge only Haar-translates the two seam variables in the conditional integral and never changes the spin prescription.

Around this anchor vary **all** opposite-half and seam links in a product cube of radius \(c/\beta\). Its ordinary Haar volume is at least \(e^{-CV\log\beta}\). The affected bare likelihood loses only \(e^{O(V)}\), and the total-degree pressure above costs \(e^{O(V)}\), since \(J=O(V)\). Thus \(Z_0(Q)\ge e^{-CV\log\beta}\) uniformly for \(Q\in A\). No tree-gauge entropy coefficient is needed for this row bound.

For a genuine native row sample \(U=(P,Q,V_\partial)\) with \(Q\) fixed in \(A\), write \(H_Q=-\log p_0+\beta E_{\rm active}-\sum_{\rm active}\log w_p\); all terms are nonnegative after normalizing \(w_p(I)=1\). The actual conditional density is \(e^{-H_Q}/Z_0(Q)\) against normalized product Haar. The fixed \(Q\)-only contribution omitted here is \(O(V)\) for these profiles. Now hold the sampled \(P\) fixed, and vary all \(Q\) and seam links around this **actual** anchor. Choose each radius \(b_e=(c/\beta)\min(1,\min_{p\ni e} w_p(U))\) over affected plaquettes. A sufficiently small fixed \(c\) and smooth collar derivative bound keep each factor within relative \(1/2\); the Wilson loss is at most \(e^{O(V)}\). The sum of log inverse radii is at most \(CV\log\beta+C\sum_{\rm affected}-\log w_p\), using bounded multiplicity. The determinant estimate then proves
\[
 -\log Z_0(P)\le C_1 H_Q(U)+C_2 V\log\beta.
\]
This bound uses the actual sampled anchor, not a uniform geometric assumption on \(P\).

## Uniform return at zero mass

In [the uniform bare cap comparison](b02_native_bare_odds_reflection_transfer_1242.md), \(\nu(A\mid P)\le e^{-\kappa V\log N}\) for every opposite half, with only the Pfaffian removed from the exact likelihood identity. Since \(Z_{\rm bare}(P)\le1\) and \(p_0\le1\),
\[
 K1_A(P)\le e^{-\kappa V\log N}/Z_0(P).
\]
Fix a small \(a_0>0\) with \(C_1a_0<\kappa/4\). Under the actual row started at any \(Q\in A\),
\[
 \Pr(H_Q>a_0V\log N\mid Q)
 \le e^{-a_0V\log N}/Z_0(Q)
 \le e^{-a_0 V\log N/2}.
\]
On its complementary event the reverse-row bound gives \(K1_A(P)\le e^{-\kappa V\log N/2}\), for large cutoff. Averaging the sampled seams and opposite half proves the advertised two-step bound. Finally the [native return test](b02_native_cofactor_second_moment_return_1212.md) gives \(\|KP_A\|^2\le\operatorname*{ess\,sup}_A K^2 1_A\); selfadjointness and the triangle inequality give the all-cross norm. This quantifies why the strict negative square on the sharp supported witnesses does not by itself obstruct asymptotic positivity for a limiting smooth class. No general positivity claim or scoring change is made.
