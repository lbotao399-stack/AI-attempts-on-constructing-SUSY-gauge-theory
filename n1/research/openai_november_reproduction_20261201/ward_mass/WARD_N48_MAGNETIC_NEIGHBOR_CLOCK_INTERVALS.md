# Certified neighboring clocks for the two-link magnetic coefficient

Repeat the [full angular magnetic sum](WARD_N48_TWO_LINK_ISOTROPIC_MAGNETIC_COEFFICIENT.md) at lags \(15,16,17\). At each lag \(t\) place the second marked active link in that slice and keep both magnetic bases displaced transversely, so all local color and spin contractions are the same and both AP arcs have their correct \(t,48-t\) lengths. Replace \(g_{15},g_{16},g_{17}\) in the formula by \(g_{t-1},g_t,g_{t+1}\). The same outward interval algorithm over all \(48^3\) momenta gives the following leading angular coefficients before the common curvature prefactors:
\[
\begin{array}{c|c}
t & L_t=(P_t+2C_t)/3\\ \hline
15 &(1.104007585,\ 1.104007589)\,10^{-20}\\
16 &(9.9385098,\ 9.9385101)\,10^{-22}\\
17 &(9.12546651,\ 9.12546655)\,10^{-23}
\end{array}
\]
The centered comparison is \((L_{17}-L_{15})/2\in(-5.47441062,-5.47441058)10^{-21}\) and the centered second difference \(L_{15}+L_{17}-2L_{16}\in(9.14362854,9.14362860)10^{-21}\). This family varies the location of the active link with the mark. It is not a time derivative holding a single two-link gauge field fixed, and does not provide the missing complete interacting centered Ward numerator.

A mixed electric–magnetic companion is also not the same magnetic scalar. With \(\Gamma_M=\gamma_1\gamma_2,\ \Gamma_E=\gamma_0\gamma_1\), the \(\gamma_0\) read of \(\Gamma_M G\Gamma_E^\dagger\) selects the transverse \(\gamma_2\) read of \(G\) and the source-centered electric leaf shifts the local clock and orientation. Thus the above \(\gamma_0\) coefficient cannot be reused for the actual mixed stencil; that coefficient and the exterior average remain open.

Independent floating point replay using the same exact AP kernel formula returned 1.1040075870777909e-20, 9.938509842011692e-22 and 9.125466531284043e-23, inside all three rigorous intervals.
