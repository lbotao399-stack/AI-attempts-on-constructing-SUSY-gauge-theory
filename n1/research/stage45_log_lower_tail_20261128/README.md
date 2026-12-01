# Downward thermal Schur fluctuations at logarithmic momentum width

Use the centered transverse Gaussian field of [PR 184][upper], the original thermal Wilson–Dirac matrix, all spin and adjoint-color coordinates, and the antiperiodic time seam. Let \(\rho=c_\rho/\sqrt{\log N}\), \(P=\mathbf1_{\{|p|\le\rho\}}\) on the free thermal momentum grid, and \(Q=I-P\). Put \(G_Q^0=(Q D_0Q)^{-1}\). Write \(D_j(A)\) for the coefficient of \(g^j\) in the original Wilson operator with \(\exp(g\,\operatorname{ad}A)\) links. For the complete low Hermitian coefficient
\[
 K_N(A)=\operatorname{Re}\big(PD_2(A)P-PD_1(A)QG_Q^0QD_1(A)P\big)
\]
there is \(b>0\) such that
\[
 {\mathbb P}\{\lambda_{\min}(K_N-\mathbb E K_N)<-b\}\longrightarrow1.
\tag{1}
\]
The minimum is on the retained space. Together with the upward result of PR 184, (1) prevents a uniform quadratic comparison with the scalar mean in either direction at this momentum width. It leaves the exact nonlinear operator, the physical compact gauge law and the signed normalization open.

## Negative full Schur symbol

Use spatial axes 1 and 2 and time axis 4. Choose the spatial grid components \(p_{*,1}\) and \(q\) nearest to \(0.9\rho\) and \(0.5\rho\), respectively, and complete \(p_*\) with zero other spatial components and time component \(\pi/N\). The ball of radius \(\rho/100\) about \(p_*\) lies in \(P\); both translates by \(\pm q\hat2\) are disjoint and strictly in \(Q\), since their momenta have \(|r_1|\ge0.889\rho,\ |r_2|\ge0.489\rho\). Consider the transverse plane gauge field \(A_1^\circ(x)=e\cos(q(x_2-z_2))\), all other components zero. Use a unit packet of fixed spin and fixed real color \(n\perp e\), with \(e,n\) unit, supported in that momentum ball. Denote its scalar amplitude by \(\widehat v(p)\).

Write \(r_\pm=p\pm q\hat2\), \(c=\cos p_1\), \(s=\sin p_1\), \(W(r)=\sum_\mu(1-\cos r_\mu)\), and
\[
 a_r=\frac{W(r)}{W(r)^2+\sum_\mu\sin^2r_\mu},\qquad
 b_r=\frac{\sin r_1}{W(r)^2+\sum_\mu\sin^2r_\mu}.
\]
Then \(k_v(A)=\langle v,K_N(A)v\rangle\) satisfies
\[
 k_v(A^\circ)=\sum_p|\widehat v(p)|^2
 \left[\frac{c}{4}+\frac14\sum_\pm
    \left(a_{r_\pm}(c^2-s^2)-2cs\,b_{r_\pm}\right)\right].
 \tag{2}
\]
Rodrigues' expansion gives the direct \(c/4\) term, because the constant component of the squared cosine is \(1/2\) and its momenta \(\pm2q\hat2\) do not connect the packet to itself. The scalar and skew first-order vertices are \(-is L_e/2\) and \(c\gamma_1 L_e/2\) in each high channel, up to a common phase. Here \(L_e\) is the cross product by \(e\), and \(\|L_e n\|=1\). The real high inverse is \(a_r I\). In the mixed term the skew inverse is \(-i\gamma\cdot\sin r/(W(r)^2+\sum\sin^2 r_\mu)\). Only the direction-one spin contraction survives its real part, because \(\gamma_\mu\gamma_1\) is skew-Hermitian for \(\mu\ne1\). The two orthogonal high channels yield (2), without any unresolved spin contraction.

At the central momentum the bracket tends to \(1/2-0.81/1.06=-0.26415094\ldots\). Uniformly in the chosen ball it is below \(-0.18\) for large \(N\), since \(a_r=1/2+o(1)\), \(cs\,b_r=p_1^2/|r|^2+o(1)\), and \(|r_\pm|^2\le1.10\rho^2\). The negative contribution comes from the mixed Wilson–kinetic term.

## Local comparison field

For each center \(z\), use normalized packet Fourier amplitudes proportional to \(w((p-p_*)/\rho)e^{-i(p-p_*)\cdot z}\), with \(w\) a fixed nonzero smooth multiplier supported in the ball of radius \(1/100\). Periodic summation by parts after factoring out the central thermal phase gives, for each fixed \(M\),
\[
 |v_z(x)|+\rho^{-1}|\nabla_\mu v_z(x)|
 \le C_M\rho^2(1+\rho\,d_\infty(x,z))^{-M}.
 \tag{3}
\]
In fact the amplitude \(\ell^2\) normalization is of order \((N\rho)^{-2}\). Combined with the inverse unitary Fourier normalization and the \(O((N\rho)^4)\) terms in the packet, this gives the unweighted sup bound \(C\rho^2\). Each finite difference of the smooth multiplier costs \(C/(N\rho)\), and the additional multiplier \((e^{ip_\mu}-1)/\rho\) has the same scaled smooth bounds on its support. This proves (3) in a coordinate of maximal periodic distance; the thermal phase supplies the original seam. The \(\ell^2\) tails of the packet and its scaled derivatives outside radius \(K/(2\rho)\) are therefore at most \(\omega_K\to0\), uniformly in the center.

Put \(L=\lceil K/\rho\rceil\) for a large constant \(K\), and choose a smooth cutoff \(\chi\) equal to one on the unit maximum-norm box and zero outside the box of radius two. On the lifted box about \(z\), define and then periodically extend
\[
 \Phi_z(x)=\chi((x-z)/L)\frac{\sin(q(x_2-z_2+1/2))}{2\sin(q/2)},\quad
 a_{z,1}=\partial_2^-\Phi_z\,e,\quad a_{z,2}=-\partial_1^-\Phi_z\,e,
\]
with other components zero. The commuting backward differences give exact divergence zero. Both differences have mean zero. The pulse equals \(A^\circ\) on its plateau. Its sup norm is at most \(C\) and its first differences at most \(C\rho\), uniformly for \(K\) large, by the cutoff product rule and \(qL\gtrsim K\). Thus its Cameron–Martin norm \(E_N=\|\Delta^{1/2}a_z\|_2\) is at most \(C\rho L^2\). The direction-two differences of the cosine in the plateau have square of order \(q^2\) times a sine square whose average over a side comparable to \(L\) has a positive lower bound for \(qL\) large. This gives \(E_N\ge c\rho L^2\). The norm is the same at each translated center.

Choose \(M_N\asymp(N/L)^4\) centers separated by \(8L\). Their first-difference supports are disjoint, so \(\Delta^{1/2}a_z/E_N\) are orthonormal. The transverse mean-zero Gaussian precision is \(\Delta\) on its real space. Hence write \(A=U+R\) with \(U=\sum_z \xi_z a_z/E_N\), independent standard real \(\xi_z\) and independent centered residual \(R\) dominated in covariance by \(A\). Select \(z_*\) maximizing \(|\xi_z|\), take \(v=v_{z_*}\), and put \(Z=|\xi_{z_*}|/E_N\). The pure cosine comparator \(\xi_{z_*}A^\circ/E_N\) equals \(U\) on the plateau of \(z_*\), and both fields everywhere have norm at most \(CZ\).

Replacing the pulse field by the comparator costs at most \(CZ^2\omega_K\) in the direct term of \(k_v\), since its difference is supported outside the plateau and multiplies adjacent packet rows. In the skew high output \(Q A_1^{\rm kin}v\) the replacement costs \(CZ\omega_K\). In the scalar high output \(Q W_1v\) it costs \(C\rho Z\omega_K\): the exact transverse divergence cancellation leaves each scalar vertex multiplying a forward or backward difference of the packet. The unsubtracted outputs have the same bounds without \(\omega_K\). Now \(\|\operatorname{Re}G_Q^0\|\le1/2\) and \(\|G_Q^0-(G_Q^0)^\dagger\|\le C/\rho\), so the full replacement error is \(CZ^2\omega_K\). Fix \(K\) large enough that it costs less than half the negative margin in (2). Then \(k_v(U)\le-c_1 Z^2\).

## Fluctuation at the selected center

For a deterministic packet \(v_z\), \(k_{v_z}\) is a bounded real quadratic form of a Gaussian-linear map \(\mathcal L_{v_z}A\). Its components are multiplication by the adjacent packet rows for the direct Rodrigues term, the high skew output and the scaled high scalar output \(\rho^{-1}QW_1v_z\). The direct term is a real cross product of the two adjacent rows. The other form entries use the bounded real high inverse and \(\rho\) times its skew part. The packet and scaled differences have bounded \(\ell^2\) norms and sup norms at most \(C\rho^2\). Thus this image has covariance trace at most \(C\) and operator norm at most \(C\rho^2\). For the latter assertion, testing against a unit vector gives a finite sum of site-link weights \(f\) of \(\ell^1\) norm at most \(C\) and \(\ell^2\) norm at most \(C\rho^2\). The high projection on the testing vector is a contraction. Scalar inverse-Laplacian covariance domination and splitting the momentum sum at \(\rho\) give the bound
\[
 \langle f,\Delta^{-1}f\rangle
 \le C\rho^{-2}\|f\|_2^2+C\rho^2\|f\|_1^2 .
\]
The omitted zero mode contributes nothing. The trace assertion follows directly from the uniformly bounded one-link Gaussian variances.

The covariance bounds persist for \(R\), so the variance of its quadratic form is \(O(\rho^2)\), by the Gaussian variance formula \(2\operatorname{Tr}((\Sigma^{1/2}J\Sigma^{1/2})^2)\) for a bounded real symmetric form \(J\) and covariance \(\Sigma\). On every site \(\mathbb E|U_\mu(x)|^2\le C/E_N^2\); the same \(\ell^2\) packet bounds give \(|\mathbb E k_{v_z}(U)|\le C/E_N^2\), uniformly in \(z\). Thus at the selected center the residual mean differs from \(\langle v,(\mathbb E K_N)v\rangle\) by \(O(\rho^2)\), with \(K\) fixed. Conditional on the \(\xi_z\), the Gaussian cross term has variance at most \(C\rho^2Z^2\), by the covariance norm bound and \(\|\mathcal L_vU\|\le CZ\).

The independent Gaussian maximum lies between \(c\sqrt{\log M_N}\) and \(C\sqrt{\log M_N}\) with probability tending to one. Since \(\rho=c_\rho/\sqrt{\log N}\), \(K\) is fixed and \(M_N\asymp(N/L)^4\), \(Z\) is then between two fixed positive constants. Conditional Chebyshev applied to \(R\) now gives
\[
 k_{v_{z_*}}(A)-\langle v_{z_*},(\mathbb E K_N)v_{z_*}\rangle
 \le-c_1 Z^2+o_{\mathbb P}(1).
\]
The min–max principle proves (1). The unweighted Gaussian comparison uses the full Wilson quadratic coefficient. It does not transfer the lower tail to the interacting compact ensemble or control higher powers of the coupling.

## Replay and review

Run OPENBLAS_NUM_THREADS=1 python3 -I -B verify_gaussian_log_band_lower.py. The finite checks compute the symbol on the actual thermal grid and replay the second derivative by exact charged-link Schur solves. At \(N=8192\) the full center coefficient is approximately \(-0.26556360\), with continuum limit \(-0.26415094\). Independent same-model-family OpenAI Codex agents checked the mixed term, strict high-channel support, packet localization and the normalization and independence of the local Gaussian directions. The finite tests verify the displayed calculations and do not replace the analytic probability statement. Official Wilson milestone credit remains unchanged.

[upper]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17bdd6e2b113a596c493668c7cc1841801e9cc65/n1/research/stage45_thermal_gap_followup_20261128/gaussian_log_band_obstruction.md
