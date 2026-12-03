# Certified mixed clock coefficient for the weak-magnetic two-pulse test

Use the [weak static \(23\) Cartan ripple](WARD_WEAK_MAGNETIC_MIXED_CLOCK_FRONTIER.md), \(U_3(x_2)=\exp(\eta\cos(kx_2)T_3),\ k=2\pi/N\), and spatial direction-one pulses of amplitude \(s\) with independent transverse axes, at centers \(0,t+1\). The mixed clover rows \(U_j\) of that note begin at joint order \(\eta^2s^2\) in the surviving centered response, rather than being forced to vanish until the pure-electric quartic.

One finite replay formula is as follows. At one pulse let \(u=\pm1\) with electric leaf coefficient \(e_{-1}=+1/2,\ e_{+1}=-1/2\). The two Fourier harmonics of the weak magnetic clover are \(B_q=i\operatorname{sign}(q)\sin k/2,\ q=\pm k\). Set
\[
 H_{pq}(r)=\sum_{w=0}^{N-1}G_p(r-w)\gamma_3G_q(w),
\]
where each \(G\) is the original free AP kernel at the two selected spatial momenta. The one static and one pulse valence insertion leave just the two opposite endpoint placements; the color orderings \(X^\top L_3L_XT_3\) and \(T_3^\top L_XL_3X\) survive the orientation average. In the native reader convention \(-\operatorname{Tr}(\gamma_0^j \Gamma_{\rm sink}G\Gamma_{\rm probe})\), the coefficient of the mixed row at lag \(\ell\) is
\[
 \frac2N\sum_{u,q}\frac{e_u}{2}
 \left[
 -B_q\operatorname{Tr}(\gamma_0^j\Gamma_E H_{0q}(u)\gamma_1 G_q(\ell-u)\Gamma_B)
 -B_{-q}\operatorname{Tr}(\gamma_0^j\Gamma_B G_q(\ell+u)\gamma_1 H_{q0}(-u)\Gamma_E)
 \right].
\]
The factor two counts both pulse centers; the ordered kernel includes the exact AP wrap. Lower mixed coefficients vanish by color or spatial momentum, so no vacuum Taylor factor enters this coefficient of the divided row. Transient magnetic leaves on the opposite pulse cannot contribute at these lags with an even independent orientation. The physical centered slope subtracts the two neighboring \(\ell\)'s at the shared clock.

At \(N=36\), outward-rounded 45-decimal fixed-point Clifford arithmetic gives the \(\eta^2s^2\) slope coefficients
\[
 U_1\in(5.503650685819464326545972359903171448,\ 5.503650685819464326545972359903171456)10^{-9},
\quad
 U_2\in(6.84075731684993923243446276042780258158,\ 6.84075731684993923243446276042780258166)10^{-7}.
\]
The replay uses rational \(\pi\) and trigonometric remainder bounds, integer interval square roots for the transfer pole, the exact \(G(0)\) and signed wrap, and full Clifford spin traces. Both endpoint placements add. With \(M_1>0,M_2<0,c_1^B<0,c_2^B>0\) at order \(\eta^2\), the formal leading mixed contributions to the two sign tests have the wrong signs \(U_2 M_1-U_1 M_2>0\) and \(c_1^B U_1-c_2^B U_2<0\); the known electric quartic terms are of higher order in \(s\) at fixed small \(\eta\). This rules out simply adding a weak magnetic ripple to the negative flat electric quartic as a supplier of both required signs. It says nothing decisive about the unrestricted Haar integral or other non-Abelian geometries.
