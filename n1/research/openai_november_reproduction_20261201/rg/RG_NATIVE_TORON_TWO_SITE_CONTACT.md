# Native distributed spin contact on a flat AP toron

Use the genuine compact flat spatial toron, adjoint twist \(\Theta=2N\phi\), the physical AP seam in time, and precisely the Wilson–Majorana determinant used in RG_NATIVE_TORON_MASS_CONTACT_SCALING.md. The charged twist can be placed on the spatial boundary seam by a quasiperiodic frame; local scalar spin marks are unchanged. Work first with \(m>-1/2\), even \(N\), and one pair of sites at equal transverse coordinates, separated by \(N/2\) along the toron axis.

For fixed transverse momentum \(p_\perp\), set \(W_\perp=\sum_{i\ne\parallel}(1-\cos p_i)\), \(c=1+m+W_\perp\), \(s_\perp^2=\sum_{i\ne\parallel}\sin^2p_i\), \(\zeta=(c^2+1+s_\perp^2)/(2c)=\cosh\kappa\), and \(A=e^{-N\kappa}\). Use the AP half-integer time momentum and periodic spatial transverse momenta. The scalar denominator inverse along the twisted axis has the exact image formula
\[
 K_n(\Theta)=\frac1{2c\sinh\kappa}\sum_{\ell\in\mathbb Z}e^{-i\ell\Theta}e^{-\kappa |n+\ell N|}.
\]
This follows from the absolutely convergent Fourier series for \((\cosh\kappa-\cos q)^{-1}\) on native momenta \(q=(2\pi j+\Theta)/N\). At equal transverse coordinates the transverse sine terms of the Wilson inverse cancel pairwise under each momentum reflection. The scalar numerator gives \((c-\zeta)K_n\) for \(1\le n<N\); the parallel sine numerator gives \(\gamma_\parallel(K_{n-1}-K_{n+1})/2\). Thus for \(\Theta=0\) the parallel spin vector exactly cancels at \(n=N/2\), with real scalar block
\[
 u_N I,\qquad u_N=N^{-3}\sum_{p_\perp}(c-\zeta)\frac{A^{1/2}}{c\sinh\kappa(1-A)}.
\]
For \(\Theta=\pi\), the scalar block vanishes exactly by pairing image indices \(\ell\) and \(-\ell-1\). The remaining parallel vector block is \(w_N\gamma_\parallel\), with
\[
 w_N=N^{-3}\sum_{p_\perp}\frac{A^{1/2}}{c(1+A)}>0.
\]
Reversing the separation preserves the scalar and reverses the vector. At \(\Theta=\pi\) both charged colors see the same twist and the neutral block remains unchanged. We use the same frame for both off-diagonal blocks; their product is gauge invariant.

Turn on original onsite scalar mass marks \(x,y\) at the two sites. At zero strength the actual mixed log-Pfaffian contact is \(-\frac12\operatorname{tr}(G_{xy}G_{yx})\); the trace includes spin and all three adjoint colors. Its exact value is \(-6u_N^2\) at zero toron and \(4w_N^2-2u_N^2\) at \(\pi\). Their difference \(4(w_N^2+u_N^2)\) is strictly positive for every even finite \(N\): neither a premature spin/color trace nor a comparison independent of the toron axis sees it.

In the fine window \(m=\nu/N^4\) with bounded \(\nu\), \(c-\zeta=(c^2-1-s_\perp^2)/(2c)=O((1+R^4)/N^4)\) with \(R=2\pi|k|\) on the principal transverse mesh. The native AP floor has \(R\ge\pi\), \(\sinh\kappa\gtrsim R/N\), and \(A\lesssim e^{-c_0R}\). Dominated convergence over the mesh yields \(u_N=O(N^{-6})\) and
\[
 \lim N^3 w_N=\sum_{k\in(\mathbb Z+\frac12)\times\mathbb Z^2}
                   \frac{e^{-\pi|k|}}{1+e^{-2\pi|k|}}>0.
\]
The contact is therefore positive at \(\pi\) for sufficiently large even \(N\), with a strictly positive \(N^6\)-scaled limit, in contrast to the \(O(N^{-12})\) zero-toron contact. A floating illustration at \(m=0,N=36\) gives \(N^3w_N\approx0.83232823\); the analytic sign claim uses only the exact sums and limit.

For nonnegative finite scalar strengths write \(\mathcal L_\Theta(x,y)=\log\big(\mathrm{Pf}_\Theta(x,y)\mathrm{Pf}_\Theta(0,0)/[\mathrm{Pf}_\Theta(x,0)\mathrm{Pf}_\Theta(0,y)]\big)\). Use \(m\ge0\), for which the AP real Wilson form makes all these matrices invertible, or a sufficiently small strength chart around any of the oriented nonsingular backgrounds above. At \(0,\pi\) the one-site charged inverse is a real spin scalar \(g_\Theta\) since the parallel sine cancels. Schur complement of the marked two-site determinant, followed by the oriented square root, gives
\[
 \mathcal L_\pi-\mathcal L_0=
 4\log\!\left(1+\frac{xy\,w_N^2}{(1+xg_\pi)(1+yg_\pi)}\right)
 -4\log\!\left(1-\frac{xy\,u_N^2}{(1+xg_0)(1+yg_0)}\right).
\]
The neutral Schur term cancels between the two backgrounds. The right side is strictly positive for \(x,y>0\) in this strength domain. Each denominator is on its own original signed AP vacuum history. This is a true distributed marked margin for the flat compact comparator, not control of the interacting exterior law, a tuned mass, or a scored Ward gate.

[Independent axial modular replay](check_rg_native_toron_two_site_contact.mjs).
