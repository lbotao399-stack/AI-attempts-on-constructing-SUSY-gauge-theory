# Native C14 weighted axial trace is nonzero on a cap-admitted two-wave chart

Use the literal real adjoint AP half-overlap \(D=(1+X(X^\dagger X)^{-1/2})/2\) at Wilson mass \(-1\), and the actual spin-scalar terminal projection \(P_U=Q_b(U)^\dagger Q_b(U)\), including genuine nested internal gauge paths. Work on a periodic \(n^4\) torus, \(b\mid n\), with AP time, an actual nonwrapping cell tiling of side \(b=3\), and flat identity link background. Set \(\Gamma=\gamma_0\gamma_1\gamma_2\gamma_3\). Perturb actual underlying fundamental links (adjoint angles printed; fundamental exponents use half the angle) by
\[
 U_1(x)=\exp_{\rm adj}(\eta J\sin[k(x_0-(b-1)/2)]),\quad
 U_2(x)=\exp_{\rm adj}(\zeta J\sin[k(x_3-(b-1)/2)]),\quad
 k=2\pi/b,\quad Jv=e_1\times v,
\]
with \(U_0=U_3=I\). These are periodic and strictly admitted for small \(|\eta|+|\zeta|\) by their local plaquette bounds. They stay topologically trivial along the scaling path from identity as the Wilson donor retains its gap. We do NOT freeze \(P_U\), whose physical paths in general vary on this chart. Either single wave alone has an exact spectator reflection of its unchanged transverse coordinate (direction 3 for the first, direction 1 for the second), respecting the literal terminal. Thus the whole trace vanishes on the two coordinate axes.

## Why the genuine \(P_U\) derivatives drop only at this order

Let \(A=X^\dagger X\), \(R_t=(A_0+t)^{-1}\), \(A_i=\partial_i A|_0\). The flat \(R_t\) is diagonal and spin-scalar in exact AP Fourier space. Every Taylor coefficient of \(X\) has Clifford degree at most one, and every coefficient of \(A\) at most two. Hence \(\operatorname{Tr}_{\rm spin}(\Gamma D_0)(x,y)\) and \(\operatorname{Tr}_{\rm spin}(\Gamma D_i)(x,y)\) vanish at every site/color block. This kills every actual terminal derivative term in the mixed trace, since all of them are spin-scalars. In the mixed derivative of the square-root resolvent, terms \(X_{12}\), \(X_i R_t A_jR_t\) and \(X_0R_t A_{12}R_t\) have degree at most three and vanish as well. Directly from \(A^{-1/2}=\pi^{-1}\int_0^\infty t^{-1/2}(A+t)^{-1}dt\), the only surviving term in \([\eta\zeta]\operatorname{Tr}(\Gamma D P_U)\) is
\[
 \frac1{2\pi}\int_0^\infty t^{-1/2}
 \operatorname{Tr}\Big(P_0\Gamma X_0R_t
        \big(A_1R_tA_2+A_2R_tA_1\big)R_t\Big)\,dt .
\]
No commuting assumption on \(P_U,D\) or \(P_0,R_t\) is made. This is an exact finite-cutoff coefficient, not a large-distance loop truncation.

## Exact momentum sum and sign

For \(p\) on the genuine fine Fourier grid let \(s_i=\sin p_i,\ c_i=\cos p_i,\ W_p=\sum_i(1-c_i)-1,\ X_0(p)=W_p+i\sum_i s_i\gamma_i\), and
\[
 x(p)=\left[1+2\sum_{i<j}(1-c_i)(1-c_j)\right]^{1/2}.
\]
The temporal component is \(2\pi(j+1/2)/n\); spatial components are \(2\pi j/n\). Write \(w_b(p)=\prod_i b^{-1}\sum_{\ell=0}^{b-1}e^{i\ell p_i}\). The true flat terminal gives \(P_0(r,p)=\overline{w_b(r)}w_b(p)\) whenever \(br=bp\bmod2\pi\), and zero otherwise, from exact normalized coarse Bloch cells. Both paths below obey that condition. For \(u,v\in\{-1,1\}\), take \(q=p-uk e_0,\ q'=p-vk e_3,\ r=p-uk e_0-vk e_3\). Put \(d_0=\sin r_0-s_0,\ d_3=\sin r_3-s_3,\ l_0=\cos r_0-c_0,\ l_3=\cos r_3-c_3\). The dimensionless Clifford grade-four coefficient of the two ordered products is the same scalar \(Z\) in the ordered blade \(\gamma_1\gamma_0\gamma_2\gamma_3\):
\[
 Z=-W_p c_1c_2 d_0d_3+
    c_2d_3(s_1^2 d_0-s_0c_1 l_0)+c_1d_0(s_2^2 d_3-s_3c_2 l_3).
\]
To verify it, the first Wilson derivative for a transverse Fourier wave in direction \(\mu\) is \(J(-i\sin p_\mu+\gamma_\mu\cos p_\mu)\) times the wave coefficient. Strip that \(J\) and wave scalar; the grade-one part of \(A_1(p,q)\) is \(c_1 l_0\gamma_1+s_1d_0\gamma_0\), its grade-two part is \(-i c_1d_0\gamma_1\gamma_0\). These follow by writing \(\partial X^\dagger=\Gamma\partial X\Gamma\) and multiplying \(X_0(p)^\dagger\partial X+\partial X^\dagger X_0(q)\). The second analog has plane \((2,3)\), with \(1,0\) replaced by \(2,3\). Since the two step directions are different from both link directions and each other's plane, all scalar data in these two parts are unchanged by swapping their order. Their Clifford wedge and the degree-one \(X_0\) times mixed wedges give precisely \(Z\); any lower-grade multiplication cannot contribute to the trace. The plane order permutation is even. Color supplies \(\operatorname{Tr}J^2=-2\), the blade trace is \(\operatorname{Tr}_{\rm spin}\Gamma\gamma_1\gamma_0\gamma_2\gamma_3=-4\), and the overlap contributes \(1/2\). Hence the total fixed prefactor is \(4\).

The product of the two actual real sine Fourier coefficients equals \((-uv/4)e^{-ik(b-1)(u+v)/2}\). Let
\[
 j(a,b,c)=\frac{a+b+c}{abc(a+b)(a+c)(b+c)}.
\]
It equals the elementary \(\pi^{-1}\) Stieltjes integral of \(t^{-1/2}\prod_{d=a,b,c}(d^2+t)^{-1}\), by partial fractions, extending continuously to repeated points. The finite scalar summed by the companion checker is
\[
 S=\sum_{p,u,v} Z
 \operatorname{Re}\left[-\frac{uv}{4}e^{-ik(b-1)(u+v)/2}
                           w_b(p)\overline{w_b(r)}\right]
 \big[j(x(p),x(q),x(r))+j(x(p),x(q'),x(r))\big].
\]
Therefore the exact literal weighted axial trace is \(4S\eta\zeta+O_n((|\eta|+|\zeta|)^3)\). No replacement of the discrete AP momenta, Grassmann contacts or terminal form factors enters.

At \(n=6,b=3\) the fully directed integer arithmetic replay encloses the 5,184 summands by
\[
     0.098405300664008706\ \le S \le\ 0.098405300664018822 .
\]
An independent larger native AP case \(n=18,b=3\) encloses 419,904 terms in \(4.847726502406751865\le S\le4.847726502407400709\). The interval checker encloses \(\pi\) by Machin's identity and alternating rational remainders, every trig by a directed Taylor remainder and every positive square root by integer square roots. The strictly nonzero mixed coefficient implies nonzero \(\operatorname{Tr}\Gamma D P_U\) for sufficiently small \(\eta=\zeta\ne0\) along the admitted real chart. Changing the chirality convention flips the reported trace sign, not nonvanishing. In the claimed index-zero field, the actual cubic diagnostic gives \(\operatorname{Tr}[\Gamma(D_m+\tau P_U)]^3=3(1-m)\tau(1+m+\tau)\operatorname{Tr}(\Gamma D P_U)\). For the genuine nonzero physical \(\tau\) and \(m\ll1\), exact signed \(+\lambda/-\lambda\) pairing is thus not an all-field identity. This does not exclude other same-sign degeneracies, does not itself isolate a single Kramers doublet near the physical soft scale, and does not prove a same-ensemble lower or score.
