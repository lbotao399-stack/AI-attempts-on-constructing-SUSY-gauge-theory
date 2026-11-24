# Independent check of the magnetic and singlet axial root difference

On the common physical logarithmic running window of the [magnetic–axial comparison](magnetic_axial_root_displacements.md), its three leading individual magnetic displacements and the axial-minus-magnetic coefficient $196992$ on a spatial axis follow with the stated signs.

For $J=\gamma_1\gamma_2\gamma_3$, the Euclidean spatial gamma matrices commute with $J$ and $J^2=-I$. In the vector projection with unit separation vector $u$, cyclically move the two copies of $\gamma(u)$ adjacent. The mass blade product with an intervening $\gamma_k$ then gives $-J\gamma_l\gamma_k J=\gamma_l\gamma_k$, with normalized trace $\delta_{lk}$. The scalar supercurrent product gives $J\gamma_l\gamma_i J=-\gamma_l\gamma_i$, with trace $-\delta_{li}$. The scalar mixing product contains $\gamma_jJ$ of zero trace; the other mixing product has odd total degree after cyclic reduction. These identities apply before specializing the direction. For $B_i$ the magnetic clover in the complementary spatial plane, the centered divergence multiplier after averaging its clover corners is $2i\sin(p_i/2)\prod_h\cos(p_h/2)$; the common factor leaves the midpoint curl Bianchi relation. Thus the term from differentiating the clover vanishes exactly. Each diagonal is fixed by permutations of its occupied axes and reflections of the others; the remaining three vectors in the ratio are parallel there. This yields exactly $m+(WS)_{v,1}/v_1$ with $v_1$ the occupied component.

At the free magnetic zero, the vector contribution to the axial numerator vanishes by this same equation, leaving $s[(m+W)^2H_m]/(s^2+v^2)$ on the axis. With transverse momentum $k$, $w=\sum_{i\;\mathrm{transverse\ axes}}(1-\cos k_i)$, $b=1+w+m$ and $h_i=4\sin^2(k_i/2)$, the exact Wilson pole value is
$$
 W_{\rm pole}=\frac{w^2+\tfrac14\sum_{i\;\mathrm{transverse\ axes}}h_i^2-m^2}{2b}.
$$
This follows by inserting the transfer relation $2b(\cosh E-1)=(w+m)^2+\sum_i\sin^2 k_i$ into $W_{\rm pole}=1+w-\cosh E$. For $k=t\omega/R$ and $m R^4\to\nu$, $R^4 W_{\rm pole}\to t^4(1+\sum_i\omega_i^4)/8$. Under normalized area on the transverse two-sphere the fourth, eighth and mixed fourth moments are $1/5,1/9,1/105$, the last from $(3!!)^2/9!!$. Hence the first two moments of the angular coefficient are $1/5$ and $17/420$. The massive energy exceeds $c|k|$ near zero and is bounded away from zero on the compact complement for small $m$. This dominates the rescaled integrals with every fixed polynomial used in the proof.

At $\nu=-72$, in the order $R^6\pi^2s$, $R^{10}\pi^2[(m+W)^2H_m]$, and $R^3\pi^2 v$, the three limits are
$$
 \frac{-72+120/5}{4}=-12,\qquad
 \frac{72^2-48\cdot72+362880\cdot17/420}{4}=4104,\qquad \tfrac12.
$$
Thus the axial residual at the magnetic zero times $R^{10}$ tends to $-196992$. The uniform free derivative $1+O(1/R)$ reverses its sign for the root displacement. Superpolynomial accuracy of the fixed-patch signed comparison suffices for both numerators and denominators, without a derivative of the interacting ratio. I independently ran the [pole quadrature](verify_magnetic_axial_difference.py) at its four specified radii. The final scaled value at $R=256$ was $197713.6936$; the limiting integer above follows from the analytic integrations.
