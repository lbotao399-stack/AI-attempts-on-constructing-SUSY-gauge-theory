# One-loop Ward terms with an unchanged external gluino line

Use the complete [point-split Ward test](separated_point_split_ward_mass.md) at bare mass zero and $t/N\to\tau\in(0,1/2)$. In the ordinary nonzero-mode Feynman-gauge Wilson expansion, every connected one-loop contraction that leaves the gluino joining the two measured insertions free contributes **zero** to the limiting dimensionless fitted mass coefficient. This includes nonlinear clovers, the two link-endpoint rotations, gauge and ghost self-energy on the exchanged gauge line, the Haar quadratic vertex, gauge tadpoles, and the closed gluino vacuum polarization on that line. The separate [exchange and tadpole on the connecting gluino](separated_ward_self_energy.md) instead give the positive coefficient $c_W$. Mixed diagrams attaching gauge lines to both that gluino and the current or gauge vertex still require their own analysis.

For fixed spatial $q=2\pi n/N$ in its principal cube, put $s=|2\pi n|$. From the [exact time kernels](separated_ward_refinement.md), for each of the finitely many times $t+j$ shifted by the clover and the two split endpoints, the free scalar gluino transform is $d_q F(t+j)$. Here $d_q=(w^2+\sum_i(1-\cos q_i)^2)/(2(1+w))$. It is zero at spatial momentum zero. Elsewhere, $d_q\le C s^4/N^4$ and (3) of that note gives $|F(t+j)|\le C N(1+s)^{-1}e^{-c_\tau s}$. The free vector propagator has temporal numerator $-\delta F$ or spatial numerator $\sin q_i F$, both bounded by $C(1+s)e^{-c_\tau s}$, including the zero mode. In particular, after spatial inversion the free **scalar** propagator has pointwise bound $C_\tau N^{-6}$ at this time separation. It is the Wilson scalar's contact at coincident time that allows this extra decay.

The temporal supercurrent trace against the magnetic spectator, with any gauge coefficients on their clover or transport paths, kills every vector component of the free propagator by the odd Clifford trace. The temporal mixing-current projection vanishes identically: its scalar trace contains $\gamma_0\gamma_j\Gamma_{i k}$ with $i,k$ spatial, and its vector trace again has odd grade. These trace facts involve no gauge Wick approximation.

For the one-loop sums let $L=1+\log N$ and $\Delta(p)=2\sum_i(1-\cos p_i)$. With normalized momentum sums the ordinary periodic nonzero-mode gluon and ghost propagators satisfy $\|1/\Delta\|_1\le C$, $\|1/\Delta\|_2^2\le C L$. Extend the zero mode of this vector-potential propagator by zero in convolutions. The thermal gluino satisfies $\|G\|_2^2\le C$, by four-dimensional counting. All finite Wilson action and measured-insertion vertices at the given order have bounded trigonometric factors; each *linear* clover contributes an additional factor $C\sqrt{\Delta(q)}$ at its gauge momentum. These bounds include shifted endpoints and covariant parallel transport: the endpoint rotations start at identity for a linear clover and only enter in the nonlinear rows.

After removing the vacuum partition term, the connected correlation of the two gauge coefficients on the free gluino line has Fourier bound $C L/\Delta(q)$ for $q\ne0$, with the additional value at $q=0$ at most $C L$. The full one-loop enumeration establishing it is as follows.

- With no action vertex, quadratic rows paired across give a convolution of two gauge propagators bounded by $CL$ by Cauchy–Schwarz. A cubic row and linear row give one external propagator times a bounded tadpole. Vacuum-disconnected one-point color vectors vanish by global color rotation.
- With a cubic gauge vertex and one quadratic measured row, the two internal propagators have convolution bounded by $CL$. One more propagator goes to the other, linear row. This gives the claimed bound; its linear clover also vanishes at $q=0$. A one-vertex gauge or ghost tadpole with one free color index vanishes by the same global color rotation.
- With both rows linear, the gauge, ghost and fermion polarization bubbles each have bounded vertices and an internal two-propagator sum at most $CL$. The quartic action tadpoles and the Haar two-point insertion have bounds $C$. The two external gauge denominators are compensated by one power $\Delta(q)$ from the two linear clovers. The vanishing linearized clovers exclude the zero vector-potential mode. These are all action insertions of relative order two with a free joining gluino line.

These statements concern the ordinary nonzero internal gauge modes. The true harmonic curvature in the leading projected matrix is retained. In the temporal scalar test at bare zero a constant harmonic external curvature against another constant curvature always gives zero, by the separate time contact. No expansion of interacting noncommuting torons into periodic vector potentials has been used.

For any spatial $q$ the absolute time transform of the linked gauge part is thus at most $CLN$: at spatial zero omit the time zero denominator and use the sum of the inverse squares of nonzero temporal integers; at nonzero spatial momentum use $\Delta(q)\ge c(N^{-2}+|q_0|^2)$ in principal coordinates. The single $q=0$ value of a quadratic–quadratic row contributes at most $CL/N$. Finite backward differences can be kept as separate shifted evaluations. Combining this estimate with the free *scalar* time propagator and its summable spatial exponential gives

$$
 |\delta s_\gamma|\le C_\tau L N^{-5},\qquad
 \delta t'_\gamma=0,\qquad |\delta h_\gamma|\le C_\tau L N^{-2}.
$$
The last bound uses the full free propagator. Since $h_\gamma\ge c_\tau N^{-4}$ and $b_N(0)=O_\tau(N^{-4})$, differentiating the two measured equations gives

$$
      |\delta b_N|=\left|\frac{\delta s_\gamma-b_N(0)\delta h_\gamma}{h_\gamma}\right|
                           \le C_\tau L/N\longrightarrow0 .
$$
This controls the summed ordinary bulk Wick subgraphs in the actual separated projections. The physical signed integral on logarithmically running tori has additional uniform remainder and holonomy questions.
