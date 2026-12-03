# Smooth closed-curl localization on the same native tangent history

Choose real link windows \(\chi_i\) of scale \(L\) with bounded overlap and \(\sum_i\chi_i(e)^2=1\), for example by translating Lipschitz bumps with supports of size \(O(L)\) and dividing by the square root of their squared sum. In the Wilson tangent about a common transported flat frame, localize the physical potential \(a_i=\chi_i a\) and then form \(d_C a_i\), not \(\chi_i d_C a\). The former is closed in the covariant flat complex. Do not integrate the patch copies as independent fields: the map \(a\mapsto(\chi_i a)_i\) is isometric and identifies their common retained source coordinates.

For any Hermitian Hessian \(H\), the localization correction has entries
\[
 (\sum_i\chi_iH\chi_i-H)_{ef}
 =-\tfrac12 H_{ef}\sum_i(\chi_i(e)-\chi_i(f))^2 .
\]
Bounded range and degree of the Wilson curl Hessian give operator norm \(O(L^{-2})\) by the Schur test. This controls the absolute quadratic boundary error on one history, not only a hard-cell fractional loss at order \(1/L\). The same argument works for the finite-range \(D_d^\dagger D_d\) at fixed positive mass, using windows on its own lattice variables.

For the actual positive-sea log Pfaffian Hessian the mixed bond term is a trace of \(G D_e' G D_f'\); the \(D''\) term is diagonal in link labels. If at mass \(d>0\) the [weighted compression](RG_HALF_TURN_PFAFFIAN_REFLECTION_LOCALITY.md) is used with the local heat-trace bound \(\operatorname{Tr}(P_e(d+W)^{-1}P_e)\le C\), the two weighted directional squared Hilbert–Schmidt sums about a fixed end are \(O(1/d)\). Multiplying the Hessian entries by the squared distance and using \(\sup_r r^2 e^{-2cd r}=O(d^{-2})\), Cauchy–Schwarz yields the Schur bound \(O(d^{-3})\) for those weighted entries. Thus the same window identity gives \(O(d^{-3}L^{-2})\) for the Pfaffian Hessian localization on positive charts admitting this heat-trace control. Scaled by \(1/\beta\), this cost is \(O(\beta^2/L^2)\) at \(d\asymp1/\beta\); it does not disappear at a fixed mesoscopic window. No pointwise comparison of the Wilson inverse with a scalar Green kernel is used.

If the retained quadratic Hessian has a separately certified lower bound \(m_{\rm eff}^2\) on all compared directions, the Wilson error is relative \(O((m_{\rm eff}L)^{-2})\) and can transfer Gaussian covariances with the same marked coordinates. A constant harmonic potential shows why the bound cannot be relative without managing the kernel: its global curl is zero while the individual localized potentials have nonzero window-curl energy of order \(L^{-2}\|a\|^2\). This is an exact coherent quadratic localizer, not a replacement for a normalized signed blocking induction.
