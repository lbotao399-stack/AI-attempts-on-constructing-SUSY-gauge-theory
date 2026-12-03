# Fixed-clock electric–magnetic coefficient distinguishes the two temporal leaves

Keep physical source and reader separation \(16\) at \(N=48,m=-1/2\). Put the electric source base at \((1,x)\), magnetic reader at \((17,x+e_2)\), magnetic active spatial link in slice 17, and electric active spatial link in slice 2 for the upper leaf or slice 0 for the lower. All exterior links are flat. In each construction one and only one leaf of the local full clover depends on its active link. Choose the oriented planes \(E:01\) and \(M:12\); the original leaf signs are positive upper and negative lower for E, and positive for the chosen M. Restore them after the angular coefficient evaluation, not by absolute values.

With \(\Gamma_E=\gamma_0\gamma_1,\Gamma_M=\gamma_1\gamma_2\), the mixed temporal gamma projection selects the \(\gamma_2\) component of the free spin kernel. Use the [same outward finite momentum replay](WARD_N48_TWO_LINK_ISOTROPIC_MAGNETIC_COEFFICIENT.md), \(T=15\) or \(17\) the active link separation. For \(u,w,v,z,V_u,V_w\) defined there, the ordered propagator contribution is
\[
 C_{EM}=[\gamma_2]\sum_{u,w}G_T(e_2-u e_1)V_u G_{-T}((v-w)e_1)V_w G_{16}(z e_1).
\]
The mixed Pfaffian contribution is
\(P_{EM}=16[(A_1(T)-C_1(T))^2+B_0(T)^2]\,[\gamma_2]G_{16}(e_2)\).
The fixed 16 in those terminal kernels matters. Certified intervals of the unsigned-direction angular leading coefficient \((P_{EM}+2C_{EM})/3\) are \((6.93053230,6.93053233)10^{-22}\) for the upper-leaf placement and \((2.70992366,2.70992368)10^{-23}\) for the lower. Restoring the original electric signs makes the first strictly positive and the second strictly negative before common clover factors. The inputs are the complete linear local clover leaves in each frozen exterior and the full free AP spin-spatial loop at the specified heavy mass. They are two separate configurations, not the cancellation or sum of both leaves in the same unrestricted gauge field. The complete Ward sign remains unresolved.

An independent floating point Clifford replay of the full momentum sums returned 6.930532311521163e-22 and 2.7099236706471527e-23 before the leaf signs, within both certified intervals.
