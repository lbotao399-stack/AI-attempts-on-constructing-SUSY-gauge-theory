# Complete local-clover spatial sums at the original N36 clock

Use the same [two-active-spatial-link \(N=36\) field](WARD_N36_LOCAL_MAGNETIC_CLOVER_OUTWARD.md), \(m=-1/2\), with one fixed source origin in time at 0 and both endpoints independently summed over their full spatial slice; use the same explicit spin projection \(P_\sigma\) and common \(N^{-3}\) normalization. Both AP images and the original configuration remain unchanged at all reader clocks \(h=11,12,13\).

At an active time the \(F_{12}\) spatial profile is \(\alpha(\delta_{x_1=0}+\delta_{x_1=1})(\delta_{x_2=1}-\delta_{x_2=-1})\delta_{x_3=0}\), \(\alpha=10/401\); \(F_{13}\) is analogous. The central electric source and central electric reader cancel. At reader times 11 and 13 the magnetic clover vanishes, but the neighboring \(F_{01}\) at \(x_1=0,1,\ x_2=x_3=0\) is \(+\alpha\) and \(-\alpha\), respectively. Thus the actual complete local-composite bilateral read is \(EB,BB,EB\) on the three clocks. Moving the magnetic clover with the clock would describe a different field.

For \(W(p)=|1+e^{ip_1}|^2(\sin^2p_2+\sin^2p_3)\), \(a=m+\sum_\mu(1-\cos p_\mu)\), \(D=a^2+\sum_\mu\sin^2p_\mu\), the \(BB\) read at \(h=12\) is
\[
 \frac{8\alpha^2}{N^7}\sum_p W(p)\,[a\cos(hp_0)+\sigma\sin p_0\sin(hp_0)]/D .
\]
The neighboring \(EB\) read is \(-4\sigma\epsilon_h\alpha^2 N^{-7}\sum_p W(p)\cos(hp_0)/D\), with \(\epsilon_{11}=+1,\epsilon_{13}=-1\). The color component is neutral and the spin trace uses the cross bivectors before the Fourier contraction. The outward interval endpoints for \(\sigma=+\) at the three lags, divided by \(10^{40}\), are:
\[
 [-2146928876990369606640113464,-2146928876990369606640113463],\quad
 [1321407275718826297725852840,1321407275718826297725852841],\quad
 [359229140517699450652189742,359229140517699450652189743].
\]
The \(\sigma=-\) neighboring entries are their respective negatives, and the central interval is \([-2253992197226514014249994602,-2253992197226514014249994601]/10^{40}\). The full centered result for \(\sigma=+\) is \([1253079008754034528646151602,1253079008754034528646151604]/10^{40}\), and its negative for \(\sigma=-\). The \(BB\)-only centered derivative is exactly zero.

This is the unchanged-origin full **local clover bilinear** in the explicit projection and volume convention, not the full original Ward \(S_0,T_0\) operator or determinant. It gives a concrete check that the electric–magnetic contribution cannot be discarded from a shifted fieldwise clock even when magnetic rows are nonzero centrally.
