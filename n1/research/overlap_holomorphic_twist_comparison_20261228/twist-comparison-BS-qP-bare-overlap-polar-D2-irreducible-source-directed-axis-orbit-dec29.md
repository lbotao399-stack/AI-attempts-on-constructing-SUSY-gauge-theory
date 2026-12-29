# Bare overlap irreducible two-gauge polar derivative: exact AP source fixture and second Ward check

Scope: actual microscopic free mass-one Wilson-overlap/clover/centered-stencil **irreducible hard spin source arm** of the ordinary qP grade-two local current spectator response. This is a concrete original-regulator-style fixture, not the full selected overlap history, not a full qP ordinary or physical coefficient. Keep the actual relative P test, odd source order and original low external amputation convention; strip the common raw gauge/current/coupling factors as explicitly indicated. The auxiliary heat-regulator comparison did not supply this microscopic \(D''\) term.

## 1. Actual polar second derivative in ordered link charts

Use the same flat mass-one Wilson \(A(p)=W(p)+i\gamma\cdot\sin p\), \(\omega(p)=\sqrt{W^2+\sum\sin^2 p}\), \(W=\sum(1-\cos p)-1\), \(V=A/\omega,D=(1+V)/2\), as the previous accepted bare hard response. Write \(K=A^\dagger A\), \(f(K)=K^{-1/2}\). Both gauge directions are genuine left antihermitian link log variations; the coupling multiplying each is stripped. Let direction X have gauge momentum k, axis ν and adjoint color generator \(T_X\); direction Y has momentum \(\ell\), axis μ and generator \(T_Y\). For order XY write \(p=q+k+\ell,r=q+\ell\). First Wilson variations are the actual midpoint
\[
 X=L_\nu(p,r)=\gamma_\nu\cos((p_\nu+r_\nu)/2)-i\sin((p_\nu+r_\nu)/2),\quad
 X^\dagger_{\rm spin,color\ stripped}=-\gamma_\nu\cos((p_\nu+r_\nu)/2)-i\sin((p_\nu+r_\nu)/2)
\]
and Y similarly at \((r,q)\), axis μ. The minus in the stripped adjoint is due to the antihermitian color generator. For brevity denote the latter spin matrices \(X^\sharp,Y^\sharp\); denote the flat \(A^\dagger\) by \(A^\ast\).

When axes coincide the same link log varies twice. The mixed Wilson derivative in each of the ordered color products \(T_XT_Y\) and \(T_YT_X\) is
\[
 Z=-\tfrac12\delta_{\nu\mu}\big[\cos((p_\nu+q_\nu)/2)-i\gamma_\nu\sin((p_\nu+q_\nu)/2)\big],
\quad Z^\sharp=-\tfrac12\delta_{\nu\mu}\big[\cos((p_\nu+q_\nu)/2)+i\gamma_\nu\sin((p_\nu+q_\nu)/2)\big].
\]
Indeed the mixed derivative of the link exponential is \(\{T_X,T_Y\}/2\), and both backward and forward inverse exponents have the same second sign. The adjoint reverses the color order, but the actual Z coefficient is common to the two ordered products. There is no such term for different link axes. This is not the square of a continuum linear gauge vertex.

At flat the exact divided differences are
\[
 f^{[1]}(\omega_a^2,\omega_b^2)=-{1\over\omega_a\omega_b(\omega_a+\omega_b)},\quad
 f^{[2]}(\omega_a^2,\omega_b^2,\omega_c^2)=
 {\omega_a+\omega_b+\omega_c\over
   \omega_a\omega_b\omega_c(\omega_a+\omega_b)(\omega_b+\omega_c)(\omega_a+\omega_c)}.
\]
They follow by elementary differences of \(x^{-1/2}\) and continuous extension at repeated eigenvalues (all Wilson polar masses are positive in the flat fixture). Put
\[
 K_X=X^\sharp A_r+A_p^\ast X,\quad K_Y=Y^\sharp A_q+A_r^\ast Y,\quad
 K_{XY}=Z^\sharp A_q+A_p^\ast Z+X^\sharp Y .
\]
The ordered coefficient of the full irreducible overlap Hessian is
\[
 \boxed{
 D''_{XY}(p,r,q)=\tfrac12\left[
 Z/\omega_q+
 X f^{[1]}(\omega_r^2,\omega_q^2)K_Y+
 A_p f^{[1]}(\omega_p^2,\omega_q^2)K_{XY}+
 A_p f^{[2]}(\omega_p^2,\omega_r^2,\omega_q^2)K_XK_Y
 \right].}
\]
The opposite order interchanges the gauge directions and uses \(r=q+k\). Summing the two includes the entire \(D''\) in the chosen log chart. There is no extra factorial; this is the mixed derivative, with each link second coefficient \(Z\) already containing its half. This is a direct actual polar functional-calculus differentiation, not a numerical model of \(D''\).

## 2. Exact second gradient Ward in the same log chart

A periodic site gauge transformation \(h_x=e^{tH_x}\) on a link \(U=e^{s a}\) gives by BCH through \(ts\)
\[
 \log(h_x e^{sa}h_{x+\nu}^{-1})
 =s a+t(H_x-H_{x+\nu})+\tfrac{ts}{2}[H_x+H_{x+\nu},a]+\cdots.
\]
For an actual periodic gauge parameter of momentum ℓ the pure-gauge tangent in the midpoint convention is \(-i\hat\ell_\mu H\), and the tangent of the varied link a gains \(\cos(\ell_\nu/2)[H,a]\). Differentiate exact microscopic covariance \(D(U^h)=\mathcal H D(U)\mathcal H^{-1}\) twice, retaining this moving tangent. At the stripped ordered spin matrices, the two color products give
\[
 -i\sum_\mu\hat\ell_\mu D''_{XY,\nu\mu}(p,q+\ell,q)
 =-D'_\nu(p,q+\ell)+\cos(\ell_\nu/2)D'_\nu(p,q),
\]
\[
 -i\sum_\mu\hat\ell_\mu D''_{YX,\mu\nu}(p,q+k,q)
 =D'_\nu(p-\ell,q)-\cos(\ell_\nu/2)D'_\nu(p,q).
\]
Here \(D'=(L+V_p L^\sharp V_q)/(2(\omega_p+\omega_q))\) is the prior exact stripped first vertex, with \(L^\sharp=\gamma\cos+i\sin\) without the adjoint color minus. The two signs arise from \(H D'-D'H\) and the ordered decomposition of \([H,a]\), not an independent choice of longitudinal completion. These identities verify the genuine moving-link second Ward, not an unrestricted high physical SUSY action.

The directed checker verifies all 128 complex matrix entry differences at an actual N8 AP external q, two nonzero allowed periodic gauge shifts, four axes and two color orders, containing zero within the stated interval bound \(10^{-25}\). This is finite directed verification of the analytic identity in a nontrivial mode configuration, not a proof of the entire operator construction by finite testing.

## 3. Irreducible local-current source arm

On a regular centered flat AP germ \(S=-(D^{-1}-1)C^{-1}\), the irreducible part of \(S''S(q)^{-1}\) is exactly
\[
 R^{(2)}_{XY}=-D_p^{-1}D''_{XY}(p,r,q)(1-D_q)^{-1}.
\]
This does NOT include the sequential \(D' D^{-1}D'\) terms or derivative of an independent varying exterior amputation; those actual terms remain in the complete source. There is no inverse \(1-D\) of a hard mode. No division is made at a singular interacting body.

Use literal P source rows \(xx,b_{22}\), \(xy,b_{12}\), \(yy,b_{11}\), \(xv,b_1\), \(xz,b_2\), \(yz,b_1\), \(yu,b_2\) with coefficients \(-1/12,1/6,-1/12,-1/6,1/6,1/6,-1/6\) as in previous ordinary calculation. The high output colors d,e,F have targets \((y,v,c_{111})\) respectively the three fixed slots; F is the unchanged P spectator, d the incoming soft spin, e the local-current background spin. The actual gauge propagating from P's clover to this irreducible vertex has the same midpoint \(G_\nu(k)\), curvature derivatives \(c_N,c_M\), and hard centered derivative \(s_N\) as the accepted previous bare fixture. Use the actual gamma row \(B_\mu=(\gamma_\mu)_{1,s_e}\) for the ordinary local current background, not the earlier separate a² artifact. For first responding P spin the outgoing odd order is \((e,d,F)\), for the second it is \((e,F,d)\) after the odd interchange. With color generators \((T_e)_{AC}=\epsilon_{A e C}\), the literal sums for orders XY (gauge from P first), YX (background first) are respectively
\[
 \sum_{A,D,C}\epsilon(A,F,D)(T_D T_e)_{Ad},\qquad
 \sum_{A,D,C}\epsilon(A,F,D)(T_e T_D)_{Ad},
\]
with the corresponding reversed source-color epsilon and final odd permutation for the second responding slot. The finite exact color checker evaluates all 20 nonzero grouped weights. For \((d,e)=(1,2),(2,1)\), order XY combines the four rows with signs \((-1,+1,-1,+1)/3\) on \((\text{spin }2,c_N c_M),(\text{spin }3,c_N^2),(\text{spin }3,s_N c_N),(\text{spin }2,s_N c_M)\); order YX is the same sign tuple divided by 6. For \((d,e)=(0,2),(2,0)\), only spin 2 with curvature derivative \(c_N\) remains, weights \(+1/3,+1/6\). These rows are independently derived from literal P and SU2 color, not fitted to an ordinary result.

Take actual periodic gauge k on side N with k=0 harmonic omitted and AP exterior base \(q_0=(\pi/N,\ldots,\pi/N)\), background base \(\ell_0=0\). Each exterior spin polynomial of degree d (respectively e) uses the actual p_m or p_n null-direction Taylor coefficient of the finite spin/gauge symbol in q (respectively ℓ) through its degree. Grade l=0 constant is a formal background jet, not a globally periodic pure-gauge transformation. Use coefficient extraction in the truncated ring \(u^{d+1}=v^{e+1}=0\) and Fourier conversion \((-i)^{d+e}\) for the polynomial divided by its degree factorial. The ordinary D'' itself is the mixed derivative of *two distinct gauge variations* above; the separate Taylor factors describe the physical exterior jet derivatives, with no extra factorial. Sum both order responses multiplied by \(G_\nu(k)B_\mu\) and the preceding literal co/odd-color row over ν,μ, the four possible d,e assignments and the admitted k, divided by \(N^4\). All common raw gauge normalization, current Maxwell amplitude, \(g^2/4\) of the two raw covariant vertices and LLC physical charge/field factors are **stripped**. This defines an explicit bare dimensionless irreducible source diagnostic, not a renormalized physical coefficient.

## 4. Directed finite axis block and floating full sums

On N4 the eight actual periodic axial modes \(k=\pm(\pi/2)e_i\), \(i=1,\dots,4\), with the identical AP external base and same literal source, give the directed partial sum
\[
 \Re I_{4,\mathrm{axis}}^{(D'')}\in
 [-0.00017939059656550037810271480829693459,
 -0.00017939059656550037810271478307079121].
\]
The imaginary interval is contained in \(\pm1.27\times10^{-29}\). This includes all four exterior assignments and both actual color orders for that explicitly held eight-mode block. Exact interval arithmetic of the finite Taylor coefficients (including square-root derivatives through total order3) computes this enclosure; it is not the full finite-mode sum.

The separate floating exact-order Taylor jet code sums ALL nonzero k for exploratory N4,6,8,12. Totals:
\[
 -0.0004719945758106877,\quad -0.0004981423192230586,\quad
 -0.0002773930744306894,\quad +0.000010788649185807 .
\]
They are numerical finite fixtures, not directed enclosures or extrapolated sign. Near k=0, \(p=k+q_0\) comparable to k on actual nonzero periodic modes, the Wilson polar divided differences remain uniformly regular even on the intermediate AP/soft momentum, and the only hard spin pole is \(D_p^{-1}\). With total exterior derivative order \(d+e=3-d_F\), actual root curvature derivative count plus hard spin derivative count is \(2-d_F\). The integrand and its contributing Taylor terms are bounded by \(C|k|^{-3}\), integrable in 4D with dyadic small-ball error \(O(\delta)\) uniformly down to the AP mesh. Hence this bare improper integral structurally exists as q0→0,N→∞; its sign/value remains unproved. Nothing here bounds the genuinely retained selected history's higher curvature or the actual source response.

The important result is that the irreducible microscopic polar source is not identically zero, unlike the continuum ordinary linear Dirac operator's \(D''=0\). Its contribution is paired with the sequential source, moving external amplitude, exact second gradient Ward and real proper subtractions. On an actual high marked physical read one must keep all of those, plus the source-specific physical current and complete original normalized Gram/read history. Neither this partial directed block nor the full bare exploratory fixture measures selected physical qP, an intrinsic two-loop difference or Q2. No fitted counterterm and no score.
