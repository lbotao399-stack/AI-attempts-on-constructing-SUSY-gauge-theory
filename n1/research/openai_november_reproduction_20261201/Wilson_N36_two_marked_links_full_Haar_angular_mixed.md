# Complete angular Haar: an actual signed literal two-link Wilson mixed current and residual

This upgrades the earlier oriented-axis disintegration to **both entire fundamental \(SU(2)\) Haar links**, all relative axes and all center lifts, with the actual joint Wilson–Pfaffian law, on the same two-clock conditional support. No angle cone or factorized Pf law is used in the result. \(N=36,\ \beta=4\log36,\ m=-1/344\), \(\eta=1/19\); the bare mass is held fixed for unshifted and regulated readers and is not claimed to be the Ward root. Other links are identity, two active spatial copies of the same bond in direction 1 at \(0,18\), and each genuine marked site lies one spatial step \(+\hat2\) from the corresponding bond. As in the earlier literal calculation the native \(S_2\) clover–gluino mark at each site is its single oriented literal \(F_{12}\) leaf times \(\gamma_1\), with magnitude \(\sin\theta_s/4\) in the stated unit-Pauli convention, and fixed charge-conjugate polarized source pair in the original \(\gamma_4=+1\) grading. It gives a real signed ordered current, not diagonal spectral occupation. Both original AP arcs and every spatial momentum are retained.

## Exact decomposition isolating the two leading angular mechanisms

Write the fundamental links as \(U_s=(\cos\theta_s,\sin\theta_s n_s)\), with \(n_s\) oriented unit vectors, \(s=0,1\) for the two clocks. Draw independent **reference** axes from \(S^2\) and independent radial variables from the actual positive one-link law \(d\nu_{\rm rad}\propto e^{6\beta\cos\theta}\sin^2\theta\,\Delta_0(\theta)^2\,d\theta\), as in the exact one-link measurement. We reinsert below the exact joint relative Pf factor \(p_{\rm rel}\); the original gauge action factorizes for these distant links since they share no plaquette. This reference law is merely integration coordinates for the true joint measure.

For \(z=0,\pm i\eta\) let \(k_z>0\) be the free neutral AP midpoint kernel at spatial displacement zero, and \(g_{z,A},g_{z,B}\) the corresponding scalars at \(+\hat2\) and \(\hat1-\hat2\) (real and equal for \(\pm i\eta\)). Exactly,
\[
 G_z(r,\mathbf x)=\gamma_4 g_z(\mathbf x),\qquad 
 G_z(-r,\mathbf x)=-\gamma_4 g_z(\mathbf x),\qquad r=N/2 .
\]
All even-in-temporal-frequency numerator terms (including \(z\gamma_5\)) vanish at the AP midpoint; the scalars are the positive per-momentum \(F_{z,\mathbf p}\) from the earlier midpoint formula summed with the real displacement cosine. Thus \(|g_z(\mathbf x)|\le k_z\) pointwise and \(0<k_{i\eta}<k_0\). The exact free two-bond endpoint compression has diagonal \(\mathcal K_z=h_z I+zq_z\gamma_5\) and off-diagonal \(-k_z\gamma_4,+k_z\gamma_4\) in time order \(0,1\).

Let \(P_s=I-n_s n_s^\top\), \(N_s(n)=n_s\times n\) in adjoint color, \(u_s=4\sin^2\theta_s\), \(A_z=h_z+h_z^2-z^2q_z^2\), \(\Delta_z=1+u_s A_z\). For each link, the exact dressed local hop \(D_s(z)=B_s(I+\mathcal K_z B_s)^{-1}\) is
\[
 D_s(z)=\alpha_s P_s+\beta_s N_s\gamma_1+\omega_s P_s\gamma_5,\quad
 \alpha_s=\frac{u_s(h_z+1/2)}{\Delta_z},\
 \beta_s=\frac{\sin2\theta_s}{\Delta_z},\
 \omega_s=-\frac{u_s zq_z}{\Delta_z}.
\]
This follows by inverting \(B_s^{-1}+\mathcal K_z\) on the charged plane (the neutral part is zero), using \(N_s^2=-P_s\) and \(\gamma_1\gamma_5=-\gamma_5\gamma_1\); the real endpoint cases follow by continuity. The full actual vacuum weight uses **only** \(D_s(0)\), not \(D_s(i\eta)\).

Let \(c=n_0^\top n_1\), uniform on \([-1,1]\) under the independent reference axes at fixed radii. The exact relative oriented Pf is the positive square root of the off-diagonal coupled determinant after factoring both one-link oriented Pfaffians; positivity on the entire compact family comes from the true original same-bond orientation result. With \(L\) the cross-time matrix of blocks \(-k_0\gamma_4D_1(0),+k_0\gamma_4D_0(0)\), its leading log term is
\[
 \ell_2=-\tfrac14\operatorname{Tr} L^2
   =\frac{k_0^2}{2}\operatorname{Tr}(D_0(0)\gamma_4 D_1(0)\gamma_4).
\]
True spin/color algebra gives \(\operatorname{Tr}=4[\alpha_0\alpha_1(1+c^2)+2\beta_0\beta_1 c]\): \(\gamma_4\) reverses the sign of \(\gamma_1\), while \(\operatorname{tr}N_0N_1=-2c\). The free two-mark term is \(k_z c\,\sin\theta_0\sin\theta_1/16\), so its reference angular average is exactly zero and its first nonzero contribution is the actual odd-in-\(c\) Pfaffian bias, using \(\mathbb E c^2=1/3\). Replacing the original Pf by a neutral one deletes this mechanism outright.

For the propagator, each mark carrying \(n_s\) annihilates the scattering block of its **own** link from either side (free color identity and \(B_s n_s=0\)); hence there is no one-cross correction. The exact Woodbury term can only enter the *remote* link from the left source, go once or more between the link times, and exit the other remote link to the right source. Its leading support block is \(+k_zD_0(z)\gamma_4D_1(z)\) in time channel \(0,1\), so overall this is a three-cross term. The two source-to-endpoint spin factors are \(g_{z,A}P_-+g_{z,B}P_+\) and \(g_{z,B}P_-+g_{z,A}P_+\), with outer \(\gamma_4\) removed on the fixed positive temporal polarizations. In color, any \(P_0P_1\) contribution contracts to \(-c(1-c^2)\) (odd), and mixed \(P_0N_1,N_0P_1\) vanish between \(n_1^\top,n_0\). The only surviving average is \(n_1^\top N_0N_1 n_0=1-c^2\) with expectation \(2/3\). Its \(\gamma_1\gamma_4\gamma_1=-\gamma_4\) flips the Woodbury subtraction sign. The positive spin weight on the fixed \(\gamma_4=+1\) spinor is \((g_{z,A}^2+g_{z,B}^2)/2\). This calculation keeps the \(z\gamma_5\) term exactly: its own color is \(P_s\) and those terms vanish in this leading actual spherical average, not in the fixed-field shifted propagator.

Define \(b_z=\mathbb E_{\nu_{\rm rad}}[\sin\theta\,\beta_s(z)]\) using the same unshifted radial reference law at both clocks and probes. The exact total **leading** numerator in product-law normalization is therefore
\[
 \mathcal L_z=
 \frac1{16}\left[
       \frac43 k_zk_0^2 b_0^2+
       \frac13 k_z(g_{z,A}^2+g_{z,B}^2)b_z^2
       \right].
\]
Both terms are separate positive physical mechanisms. Final normalization remains the true \(\mathbb E_{\rm prod}p_{\rm rel}\), and the exact residual uses the difference of these signed numerators under that same true normalization.

## Uniform error and actual fully averaged certified result

The full AP Fourier enclosures give \(\|\mathcal K_z\|<1/42\) for \(z=0,\pm i/19\), hence \(\|D_s(z)\|\le 2.1\); \(k_z\le k_0<10^{-4}\). For the vacuum factor the block trace of odd powers of \(L\) is zero, \(|\ell_2|\le (24/4)(2.1)^2k_0^2<27k_0^2\), and the trace log tail after degree two is bounded by \(3(2.1k_0)^4/[1-(2.1k_0)^2]<100k_0^4\). Thus
\[
    |p_{\rm rel}-1|\le28 k_0^2,\qquad
    |p_{\rm rel}-1-\ell_2|\le1000 k_0^4 .
\]
At the inverse, the next off-diagonal Woodbury support term is bounded by \(2.1(2.1k_z)^3/[1-(2.1k_z)^2] <25 k_z^3\). Multiply by the two remote source-to-endpoint kernels of norm \(\le k_z\) and the common literal mark product factor \(\le1/16\). The omitted inverse contribution is \(<2 k_z^5\), with the full joint vacuum weight changing it by at most its factor above. Combining with the vacuum remainder times the free term (\(\le1000 k_0^4 k_z/16\)) and the vacuum leading change times the leading inverse term (\(\le28k_0^2\cdot(2.1)^2k_z^3/16\)), the **entire** numerator differs from \(\mathcal L_z\) by at most \(100 k_0^5\), uniformly pointwise before the signed integrations where bounds are needed. For the final difference at fixed \(m,\beta\), the joint normalization is literally the same and both numerator errors are added.

The exact complete Haar result with its coupled Pfaffian, rounded outwards, is
\[
 \begin{array}{rl}
 J_0 &\in[5.68212,\ 5.68313]\,10^{-18},\\
 J_{1/19} &\in[3.89818,\ 3.89920]\,10^{-18},\\
 J_0-J_{1/19}&\in[1.78293,\ 1.78494]\,10^{-18}.
 \end{array}
\]
Each is positive for the stated real ordered convention. These values are tiny compared with the earlier exactly aligned conditional reading because the dominant radially averaged one-cross term cancels over all orientations; both surviving coupled mechanisms are of three-cross order. In particular aligned magnitude is not an estimate of the full angular mixed current. The complete Haar conditional integration here preserves the original true full Pfaffian and Wilson action, including center lifts; the deterministic error bounds hold for all axes and full radial supports, not an angular cap.

The independent outward verifier `check_Wilson_N36_two_marked_links_full_Haar_angular_mixed.mjs` passes 41 grouped direct checks. It uses the exact full AP Fourier sums and spatial displacement multipliers, beta-integral positive even and odd radial series (the insert \(\sin\theta\,\beta_z=u\cos\theta/(2\Delta_z)\) is odd before the actual Wilson tilt), and the above true joint determinant bounds. Small mixed values are computed directly from the signed orientation expansion, not by subtracting nearly equal floating-point full integrals. This remains a two-link conditional result with the identity original exterior; it does not establish the Ward mass root there, a nonzero mixed expectation in the unrestricted ambient measure, or a score increase.

The separate spin/color replay `check_Wilson_full_Haar_angular_mixed_dressed_color_spin.mjs` passed 64,476 exact modular assertions, zero singular skips, checking the fully oriented noncommuting axis products, complete local (z\gamma_5) dressed channel inverse, explicit vacuum odd-angle spin-color trace, and the actual remote endpoint AP polarization.
Independent review checked the actual orientation-dependent Pfaffian term, the AP three-cross spin/color sign, and the uniform fifth-order remainder. The two true compact Haar links are fully averaged, but the exterior is fixed and the mass is not Ward tuned.