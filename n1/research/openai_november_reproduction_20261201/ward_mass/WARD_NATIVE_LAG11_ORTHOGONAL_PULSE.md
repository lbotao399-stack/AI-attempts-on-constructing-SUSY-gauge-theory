# N36 native lag-11 benchmark with noncommuting color pulses

Keep the exact original Wilson–Majorana AP torus \(N=36,m=-1/2,t=12,j=11\), bilateral spatial \(N^{-3}\) sum, all-origin \(N^{-1}\) average, and clover/projector ordering from WARD_NATIVE_LAG11_TWO_PULSE_SEA. On one spatial direction-one bond use \(q_0=(399+40\mathbf i)/401\) at clock 0 and \(q_{11}=(399+40\mathbf j)/401\) at clock 11, with all other links identity. Twelve affected plaquettes give relative Boltzmann weight \(\exp[-\beta(24/401)]\), \(\beta=4\log36\). Parallel transport a spatial plaquette at one pulse along the identity temporal line to the base of the other pulse. The scalar part of the commutator of their based holonomies is exactly \(1-2(40/401)^4<1\). The field is not a gauge copy of a Cartan field.

## Shared AP selected matrix and actual source rows

Use the exact free scalar AP temporal kernel \(H_l\) and Dirac coefficients \(A_l,B_l\) from the aligned two-pulse calculation. At the four selected endpoints the free Green function is color diagonal and has only \(\mathrm{Cl}(\gamma_0,\gamma_1)\), two copies of the same real spin block. The forward/reverse updates are \(-P_{\mp}\otimes(\operatorname{Ad}q_s^{\pm1}-I_3)\) at the appropriate endpoint and clock. The selected one-irrep \(K=I_{24}+G_{SS}V\) is real. Full relative Dirac determinant is \((\det K)^2\). The heavy flat inverse has singular floor \(1/2\) in its precision, and the perturbation along the two-angle path has norm at most \(4\sin\epsilon<0.4\). Thus no zero is crossed and \(p(U)/p(\mathrm{flat})=\det K\), oriented from the flat positive vacuum.

Clover anti-Hermitian part carries the original pulse axis and coefficient \(\sin\epsilon=40/401\). The surviving electric lag-11 source/sink clock pairs are \((-1,10),(1,12)\), with equal sign products; the magnetic pair is \((0,11)\). Relative clocks retain the AP lift; clover support itself is periodic. Mixed electric–magnetic reads vanish by support at this lag only.

The electric \(\gamma_0\gamma_1\) source conjugation selects respectively the lower/upper \(\gamma_0\) component in \(EE_+/EE_-\). For the magnetic marks use the complete insertion \(L=2i\gamma_1\sum_{k=2,3}\sin(p_k)\gamma_k\). The selected endpoints have zero transverse coordinates, so odd transverse sums vanish. The original propagator numerator and Clifford relations give left \(LG=+2\gamma_1 T_l(x)\) and right \(GL=-2\gamma_1 T_l(x)\) after the transverse sum, where
\[
T_l(x)=N^{-3}\sum_p\cos(p_1x)(\sin^2p_2+\sin^2p_3)H_l(p).
\]
The free magnetic term uses \(L^2=4(\sin^2p_2+\sin^2p_3)I\) after the temporal spin projection. For either source pair the ordered mark uses \(L G R-L G_{\cdot S} V K^{-1} G_{S\cdot} R\) with the original \(1/8\) common spin/leaf factor before the explicit magnetic factor of four, the above timing and spatial weights, and the common oriented Pfaffian. Here \(L,R\) denote the corresponding full source maps including color. In the orthogonal case the free rows vanish by color. A lone pulse update also vanishes: pulse 0 annihilates the input color and pulse 11 is annihilated by the output color. The full result is two-pulse transport, not a neutral Cartan row rescaled. Setting the second axis equal to the first reproduces all four earlier end-to-end signed output intervals.

## Directed arithmetic

Using 19³ spatial nodes, alternating temporal images, a real selected LU and six right-hand sides, the replay outward encloses roots and trig sums at 48 decimals. The ratio \(p(U)/p(\mathrm{flat})\) lies in [995124139933294616800681358904363000892966342082, 995124139933294616800681358904363000892966342367] × \(10^{-48}\). The four undivided signed cofactor rows divided only by \(p(\mathrm{flat})\) are as follows in units \(10^{-48}\); multiply by the gauge factor above for the full joint integrand.

| Original row | Lower | Upper |
|---|---:|---:|
| \(A_+=EE_+\) | -15217805653552516344222 | -15217805653552516344220 |
| \(U_+=BB_+\) | 2074392386692517924733 | 2074392386692517924735 |
| \(A_-=BB_-\) | -474888812930735772772 | -474888812930735772770 |
| \(U_-=EE_-\) | 258841696235483582692 | 258841696235483582694 |

The old single-axis plane ratios fail: \(U_-/(-A_+)\approx0.01701\), \(U_+/(-A_-)\approx4.3682\). These are fixed-field signed cofactor ratios, not integrated positive-Gram ratios or even the full fixed-field Ward numerator. No integrated ensemble sign, determinant orientation, or score credit follows.
